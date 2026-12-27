import Langlands.Endoscopy.Rigid.Global.NormTransition
import Langlands.Endoscopy.Rigid.Global.FiniteFactorization

/-! # Direct limit of the norm kernels and the global reductive cocharacter group -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData

universe u t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {Y : Type t} [AddCommGroup Y] {C : CocharacterData Gal(AlgebraicClosure F/F) Y}
  (hc : ∃ i : Index F, i.Splits C)

namespace Index

variable {i j : Index F} (hi : i.Splits C)

/-- The image of the finite-level norm kernel on the absolute orbits. -/
def normImage : Submodule ℤ (C.plus (absoluteSystem ι).chosen) :=
  (LinearMap.ker (classNorm ι hi)).map (toAbsolute ι hi)

theorem normImage_mono (hij : i ≤ j) : normImage ι hi ≤ normImage ι (hi.mono hij) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, transition_mem_ker ι hij hi hx, DFunLike.congr_fun (toAbsolute_transition ι hi hij) x⟩

end Index

/-- The directed union inside the absolute degree-zero quotient, retaining
the norm condition on a representative at some finite splitting level. -/
def globalNorm : Submodule ℤ (C.plus (absoluteSystem ι).chosen) where
  carrier := {x | ∃ (i : Index F) (hi : i.Splits C), x ∈ Index.normImage ι hi}
  zero_mem' := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, hi, (Index.normImage ι hi).zero_mem⟩
  add_mem' := by
    rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
    obtain ⟨k, hik, hjk⟩ := Index.common i j
    exact ⟨k, hi.mono hik, (Index.normImage ι (hi.mono hik)).add_mem
      (Index.normImage_mono ι hi hik hx) (Index.normImage_mono ι hj hjk hy)⟩
  smul_mem' := by
    rintro a x ⟨i, hi, hx⟩
    exact ⟨i, hi, (Index.normImage ι hi).smul_mem a hx⟩

theorem globalNorm_le_torsion (hm : ∀ y : Y, ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ C.inner) :
    globalNorm ι hc ≤ Submodule.torsion ℤ (C.plus (absoluteSystem ι).chosen) := by
  rintro _ ⟨i, hi, x, hx, rfl⟩
  exact (onTorsion (Index.toAbsolute ι hi)
    ⟨x, Index.ker_classNorm_le_torsion ι hi hm hx⟩).property

namespace Tower

variable {B : Tower F} (hs : ∀ n, (B.stage n).Splits C)

/-- The direct system obtained by restricting the divisor transitions to the norm kernels. -/
def normTransition (m n : ℕ) (hmn : m ≤ n) :
    LinearMap.ker (Index.classNorm ι (hs m)) →ₗ[ℤ] LinearMap.ker (Index.classNorm ι (hs n)) :=
  (Index.transition ι (hs m) (B.mono hmn)).restrict
    fun _ hx => Index.transition_mem_ker ι (B.mono hmn) (hs m) hx

abbrev normLimit := Module.DirectLimit
  (fun n => ↥(LinearMap.ker (Index.classNorm ι (hs n)))) (normTransition ι hs)

/-- The map on a single stage, computed by direct image of divisors. -/
def normOf (n : ℕ) : LinearMap.ker (Index.classNorm ι (hs n)) →ₗ[ℤ] globalNorm ι hc :=
  ((Index.toAbsolute ι (hs n)).comp (LinearMap.ker (Index.classNorm ι (hs n))).subtype).codRestrict
    (globalNorm ι hc) fun x => ⟨_, hs n, x.val, x.property, rfl⟩

def normLimitMap : normLimit ι hs →ₗ[ℤ] globalNorm ι hc :=
  Module.DirectLimit.lift ℤ ℕ _ (normTransition ι hs) (normOf ι hc hs) (by
    intro m n hmn x
    exact Subtype.ext (DFunLike.congr_fun (Index.toAbsolute_transition ι (hs m) (B.mono hmn)) x.val))

theorem normLimitMap_of (n : ℕ) (x : LinearMap.ker (Index.classNorm ι (hs n))) :
    normLimitMap ι hc hs (Module.DirectLimit.of ℤ ℕ _ (normTransition ι hs) n x) =
      normOf ι hc hs n x := by
  unfold normLimitMap
  rw [Module.DirectLimit.lift_of]

theorem exists_normOf (x : globalNorm ι hc) : ∃ n y, normOf ι hc hs n y = x := by
  obtain ⟨i, hi, hx⟩ := x.property
  obtain ⟨n, hn⟩ := B.covers i
  obtain ⟨y, hy, he⟩ := Index.normImage_mono ι hi hn hx
  exact ⟨n, ⟨y, hy⟩, Subtype.ext he⟩

variable {ι}

/-- The same absolute subgroup realizes the direct limit along every
admissible tower splitting the coefficient action. -/
def Admissible.normEquiv (hB : B.Admissible ι) :
    normLimit ι hs ≃ₗ[ℤ] globalNorm ι hc :=
  LinearEquiv.ofBijective (normLimitMap ι hc hs) (by
    constructor
    · intro x y h
      obtain ⟨n, u, v, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ x y
      rw [normLimitMap_of, normLimitMap_of] at h
      exact congrArg _ (Subtype.ext (Index.toAbsolute_injective
        (hB n).2.2.2.2.2.1 (hs n) (congrArg Subtype.val h)))
    · intro x
      obtain ⟨n, y, hy⟩ := exists_normOf ι hc hs x
      exact ⟨_, (normLimitMap_of ι hc hs n y).trans hy⟩)

theorem Admissible.normEquiv_of (hB : B.Admissible ι)
    (n : ℕ) (x : LinearMap.ker (Index.classNorm ι (hs n))) :
    hB.normEquiv hc hs (Module.DirectLimit.of ℤ ℕ _ (normTransition ι hs) n x) =
      normOf ι hc hs n x := normLimitMap_of ι hc hs n x

end Tower

theorem globalNorm_eq_torsion [Module.IsTorsionFree ℤ Y] {B : Tower F} (hB : B.Admissible ι)
    (hm : ∀ y : Y, ∃ m : ℤ, m ≠ 0 ∧ m • y ∈ C.inner) :
    globalNorm ι hc = Submodule.torsion ℤ (C.plus (absoluteSystem ι).chosen) := by
  refine le_antisymm (globalNorm_le_torsion ι hc hm) ?_
  intro x hx
  obtain ⟨i, hi⟩ := hc
  obtain ⟨m, hs⟩ := B.exists_splitting_tail hi
  obtain ⟨n, y, hy⟩ := (hB.fromStage m).exists_toAbsolute_torsion hs ⟨x, hx⟩
  exact ⟨_, hs n, y.val, Index.torsion_le_ker_classNorm ι (hs n) y.property,
    congrArg Subtype.val hy⟩

open GroupScheme

theorem torus_globalNorm_eq {B : Tower F} (hB : B.Admissible ι) {T : TorusObject F}
    (hT : T.IsValid (AlgebraicClosure F)) :
    globalNorm ι (exists_splitting_index T.q hT.isTorus_bar) =
      Submodule.torsion ℤ ((torusCoefficients (AlgebraicClosure F) T.q).plus
        (absoluteSystem ι).chosen) := by
  have : Module.IsTorsionFree ℤ (Ylat F (AlgebraicClosure F) T.Sbar) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice (AlgebraicClosure F)
      (IsTorus.baseChange (K := AlgebraicClosure F) hT.isTorus_bar)
  exact globalNorm_eq_torsion ι _ hB (torus_multiple_inner hT)

variable {X : ReductiveObject F} (hX : X.IsValid (AlgebraicClosure F))

/-- Kaletha's global reductive cocharacter group of §3.8. -/
abbrev ReductivePlusTor := ↥(globalNorm ι (exists_reductive_splitting_index hX))

/-- Inclusion into the ambient absolute torsion group. -/
def reductiveToTor : ReductivePlusTor ι hX →ₗ[ℤ] GlobalPlusTor ι (reductiveCoefficients hX) :=
  Submodule.inclusion (globalNorm_le_torsion ι (exists_reductive_splitting_index hX) (by
    obtain ⟨m, hm, h⟩ := reductive_common_multiple hX
    exact fun y => ⟨m, hm, h y⟩))

theorem reductiveToTor_injective : Function.Injective (reductiveToTor ι hX) := by
  intro x y he
  have hh := congrArg Subtype.val he
  exact Subtype.ext hh

end Langlands.Endoscopy.Rigid.Global
