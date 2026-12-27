import Langlands.Endoscopy.Rigid.Global.LocalizationInjective
import Langlands.Endoscopy.Rigid.Global.InfiniteResidues

/-! # Parity on the cocharacter groups of a sign lattice -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CocharacterData

open Finsupp

universe u v w t

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X] (C : CocharacterData Γ Y)

/-- An ordinary rank-one lattice with action through the two signs. -/
structure SignLattice where
  coord : Y ≃+ ℤ
  full : ∀ y, y ∈ C.inner
  sign : ∀ σ, (∀ y, C.act σ y = y) ∨ (∀ y, C.act σ y = -y)

/-- Some element of the stabilizer acts by negation. -/
def NegatesAt (a : X) : Prop := ∃ σ : Γ, σ • a = a ∧ ∀ y, C.act σ y = -y

variable {C} (s : C.SignLattice) {a : X}

namespace SignLattice

/-- Reduction of the coefficient coordinate modulo two. -/
def modTwo : Y →ₗ[ℤ] ZMod 2 :=
  ((Int.castRingHom (ZMod 2)).toAddMonoidHom.comp s.coord.toAddMonoidHom).toIntLinearMap

theorem modTwo_act (σ : Γ) (y : Y) : s.modTwo (C.act σ y) = s.modTwo y := by
  rcases s.sign σ with hp | hn
  · rw [hp]
  · rw [hn, map_neg, ZMod.neg_eq_self_mod_two]

/-- Parity on the full augmentation quotient. -/
def parity : (Y ⧸ C.fullAugmentation) →ₗ[ℤ] ZMod 2 :=
  C.fullAugmentation.liftQ s.modTwo (by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, _, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, s.modTwo_act, sub_self])

/-- Parity on each stabilizer quotient, through the global augmentation quotient. -/
def localParity (a : X) : C.LocalPlus a →ₗ[ℤ] ZMod 2 := s.parity.comp (C.toFull a)

theorem localParity_mk (a : X) (y : Y) :
    s.localParity a ((C.augmentationAt a).mkQ y) = (s.coord y : ZMod 2) := rfl

include s in
theorem fullDecomposition (ha : C.NegatesAt a) : C.FullDecomposition a := by
  intro σ
  rcases s.sign σ with hp | hn
  · exact ⟨1, one_smul _ _, by rw [map_one]; exact LinearMap.ext fun y => (hp y).symm⟩
  · obtain ⟨τ, hτ, he⟩ := ha
    exact ⟨τ, hτ, LinearMap.ext fun y => (he y).trans (hn y).symm⟩

include s in
theorem double_zero (ha : C.NegatesAt a) (x : C.LocalPlus a) : x + x = 0 := by
  obtain ⟨σ, hσ, hn⟩ := ha
  obtain ⟨y, rfl⟩ := (C.augmentationAt a).mkQ_surjective x
  have he := C.mk_act_eq hσ (s.full y)
  rw [hn, map_neg] at he
  exact neg_eq_iff_add_eq_zero.mp he

theorem localParity_injective (ha : C.NegatesAt a) : Function.Injective (s.localParity a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (C.augmentationAt a).mkQ_surjective x
  rw [localParity_mk, ZMod.intCast_eq_zero_iff_even] at hx
  obtain ⟨m, hm⟩ := hx
  have hy : y = s.coord.symm m + s.coord.symm m := s.coord.injective (by
    rw [map_add, AddEquiv.apply_symm_apply, hm])
  rw [hy, map_add, s.double_zero ha]

include s in
theorem torsion_zero [Module.IsTorsionFree ℤ Y] (ha : ¬C.NegatesAt a) (x : C.LocalTor a) :
    x = 0 := by
  rcases x with ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := (C.augmentationAt a).mkQ_surjective x
  have he : y = 0 := C.invariant_zero a LinearMap.id (fun σ hσ => by
    rcases s.sign σ with hp | hn
    · exact hp
    · exact (ha ⟨σ, hσ, hn⟩).elim) y hx
  apply Subtype.ext
  exact (congrArg (C.augmentationAt a).mkQ he).trans (map_zero _)

/-- The parity coordinate on the torsion subgroup of the stabilizer quotient. -/
def torsionParity (a : X) : C.LocalTor a →ₗ[ℤ] ZMod 2 :=
  (s.localParity a).comp (Submodule.torsion ℤ (C.LocalPlus a)).subtype

theorem torsionParity_injective [Module.IsTorsionFree ℤ Y] (a : X) :
    Function.Injective (s.torsionParity a) := by
  intro x y he
  by_cases ha : C.NegatesAt a
  · exact Subtype.ext (s.localParity_injective ha he)
  · exact (s.torsion_zero ha x).trans (s.torsion_zero ha y).symm

theorem torsionParity_surjective (ha : C.NegatesAt a) : Function.Surjective (s.torsionParity a) := by
  intro b
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective b
  let x := (C.augmentationAt a).mkQ (s.coord.symm m)
  have hx : x ∈ Submodule.torsion ℤ (C.LocalPlus a) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨(2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (2 : ℤ) • x = 0
    rw [two_smul, s.double_zero ha]
  exact ⟨⟨x, hx⟩, (s.localParity_mk a _).trans (congrArg (fun j : ℤ => (j : ZMod 2))
    (s.coord.apply_symm_apply m))⟩

variable (P : PlaceSystem Γ V X)

/-- The family of parities of the localized classes. -/
def parities (x : C.PlusTor P.chosen) (v : V) : ZMod 2 :=
  s.torsionParity (P.dot v) (P.localizations C x v)

theorem parities_injective [Module.IsTorsionFree ℤ Y] (ha : C.NegatesAt a) :
    Function.Injective (s.parities P) := by
  intro x y he
  apply (s.fullDecomposition ha).localizations_injective P s.full
  exact DirectSum.ext fun v => s.torsionParity_injective _ (congrFun he v)

theorem sum_parities (x : C.PlusTor P.chosen) (S : Finset V)
    (hs : ∀ v ∉ S, P.localizations C x v = 0) : ∑ v ∈ S, s.parities P x v = 0 := by
  have he := P.sumMap_eq C (P.localizations C x) S hs
  rw [P.sumMap_localizations] at he
  change ∑ v ∈ S, s.parity (C.toFull (P.dot v) (P.localizations C x v).val) = 0
  rw [← map_sum, ← he]
  exact map_zero _

end SignLattice

end Langlands.Endoscopy.Rigid.Global.CocharacterData
