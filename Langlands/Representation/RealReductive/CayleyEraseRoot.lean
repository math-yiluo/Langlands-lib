import Langlands.Representation.RealReductive.CayleySignRotation

/-! # Deleting a root from a relative family and preserving parity -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
open RealReductiveGroup RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {n : ℕ}
  {S : ParabolicPair R} (F : S.RelativeCorootFamily (n+1)) (i : Fin (n+1))
set_option maxHeartbeats 2400000

/-- The split kernel after deleting a root adds exactly the deleted coroot line. -/
theorem vanishesOnSplitKernel_succAbove_iff (γ : F.h →ₗ[ℝ] ℂ) :
    S.VanishesOnSplitKernel (fun j => F.α (i.succAbove j)) γ ↔
      S.VanishesOnSplitKernel F.α γ ∧ γ (F.C i).coroot = 0 := by
  have hc : (((F.C i).coroot : R.lieAlgebra) : A) ∈ S.splitPart :=
    ((F.C i).corootInSplitPart S F.hS).property
  constructor
  · intro h
    exact ⟨fun Z hZ hz => h Z hZ fun j => hz _, h _ hc fun j => by
      rw [F.root_coroot_eq_zero (i.succAbove_ne j),Complex.zero_re]⟩
  rintro ⟨h,hc'⟩ Z hZ hz
  let r := (F.α i Z).re / 2
  have hY : (((Z - r • (F.C i).coroot : F.h) : R.lieAlgebra) : A) ∈ S.splitPart :=
    S.splitPart.sub_mem hZ (S.splitPart.smul_mem r hc)
  have hker (k : Fin (n+1)) : (F.α k (Z - r • (F.C i).coroot)).re = 0 := by
    rw [map_sub, map_smul, Complex.sub_re]
    by_cases he : k = i
    · subst k
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        (F.C i).coroot_value]
      unfold r
      ring
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
      rw [F.root_coroot_eq_zero (i.succAbove_ne j),smul_zero,Complex.zero_re,sub_zero]
      exact hz j
  have he := h _ hY hker
  rw [map_sub,map_smul,hc',smul_zero,sub_zero] at he
  exact he

/-- Remove one selected root, retaining the original Cartan and series vector. -/
def eraseRoot : S.RelativeCorootFamily n where
  h := F.h
  hh := F.hh
  hS := F.hS
  α j := F.α (i.succAbove j)
  C j := F.C (i.succAbove j)
  hr j := F.hr (i.succAbove j)
  ho := fun _ _ h => F.ho (fun he => h (Fin.succAbove_right_injective he))
  X := F.X
  hx := F.hx
  hcov := by
    intro γ hγ hz hv
    obtain ⟨hk,hc⟩ := (F.vanishesOnSplitKernel_succAbove_iff i γ).mp hv
    obtain ⟨k,he⟩ := F.hcov γ hγ hz hk
    have hki : k ≠ i := by
      rintro rfl
      have h := congrArg Complex.re hc
      rcases he with rfl|rfl <;> simp [(F.C k).coroot_value] at h
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hki
    exact ⟨j,he⟩

variable (P : ParabolicPair R) (hp : S.IsCorootCoarsening F.hS F.α P)
local notation "D" => F.innerFamily P hp
local notation "T" => P.partialLeviCartan F.h
local notation "ι" => P.partialLeviCartanInclusion F.h
local notation "p" => P.partialLeviProjection F.hh (le_trans (And.left hp) (Eq.le F.hS))

/-- The surviving negative roots are counted in the inner family by
restricting to the roots that vanish on the deleted coroot. -/
theorem ncard_negative_eraseRoot (j : Fin n) :
    {γ ∈ ((F.eraseRoot i).C j).negativeCorootRoots |
      S.VanishesOnSplitKernel (F.eraseRoot i).α γ}.ncard =
    {γ ∈ ((D).C (i.succAbove j)).negativeCorootRoots | γ ((D).C i).coroot = 0}.ncard := by
  let k := i.succAbove j
  have he (γ : T →ₗ[ℝ] ℂ) (a : Fin (n+1)) : (γ.comp p) (F.C a).coroot = γ ((D).C a).coroot := by
    change γ (p (ι ((D).C a).coroot)) = _
    rw [partialLeviProjection_inclusion]
  symm
  apply Set.BijOn.ncard_eq (f := fun γ : T →ₗ[ℝ] ℂ => γ.comp p)
  refine ⟨fun γ hg => ⟨⟨P.isCartanRoot_partialLeviExtension F.hh (hp.1.trans F.hS.le) hg.1.1,
    ?_⟩,?_⟩,?_,?_⟩
  · change Complex.exp ((Real.pi * Complex.I) * (γ.comp p) (F.C k).coroot) = -1
    rw [he]
    exact hg.1.2
  · apply (F.vanishesOnSplitKernel_succAbove_iff i _).mpr
    refine ⟨(F.vanishes_iff P hp _).mpr fun Z hZ => ?_, (he γ i).trans hg.2⟩
    rw [LinearMap.comp_apply, P.partialLeviProjection_split F.hh (hp.1.trans F.hS.le) Z hZ, map_zero]
  · exact (show Function.LeftInverse (fun γ : F.h →ₗ[ℝ] ℂ => γ.comp ι)
      (fun γ : T →ₗ[ℝ] ℂ => γ.comp p) from
        P.restriction_partialLeviExtension F.hh (hp.1.trans F.hS.le)).injective.injOn
  · rintro γ ⟨⟨hr,hs⟩,hv⟩
    obtain ⟨hk,hc⟩ := (F.vanishesOnSplitKernel_succAbove_iff i γ).mp hv
    have hγ := (F.vanishes_iff P hp γ).mp hk
    exact ⟨γ.comp ι,⟨⟨(P.isCartanRoot_partialLevi_iff F.hh (hp.1.trans F.hS.le) hγ).mpr hr,
      hs⟩,hc⟩,P.partialLeviExtension_restriction F.hh (hp.1.trans F.hS.le) hγ⟩

/-- Deleting one root has no effect on the parity required at any other root. -/
theorem relativeParitySign_eraseRoot (j : Fin n) :
    (F.eraseRoot i).relativeParitySign j = F.relativeParitySign (i.succAbove j) := by
  obtain ⟨Q,hq⟩ := S.exists_corootCoarsening F.hS F.α F.C
  let E := F.innerFamily Q hq
  let k := i.succAbove j
  let B := E.C i
  let C := E.C k
  let U := {γ ∈ C.negativeCorootRoots | γ B.coroot = 0}
  let V := {γ ∈ C.negativeCorootRoots | γ B.coroot ≠ 0}
  have hf : C.negativeCorootRoots.Finite := (finite_cartanRoots E.hh.1).subset fun _ hg => hg.1
  have hd : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv => hv.2 hu.2
  have hu : U ∪ V = C.negativeCorootRoots := by
    refine Set.Subset.antisymm (fun _ h => h.elim And.left And.left) fun γ hg => ?_
    by_cases hn : γ B.coroot = 0
    · exact .inl ⟨hg,hn⟩
    · exact .inr ⟨hg,hn⟩
  have hki : k ≠ i := i.succAbove_ne j
  have h8 : 8 ∣ V.ncard := C.eight_dvd_negativeCorootRoots_off_line E.hh B
    (congrArg Complex.re (E.root_coroot_eq_zero hki))
    (congrArg Complex.re (E.root_coroot_eq_zero hki.symm)) E.X E.hx
    (E.nonzero_of_mixed hki) (E.hr k).1 (E.hr i).1
  obtain ⟨a,ha⟩ := h8
  have he : C.negativeCorootRoots.ncard = U.ncard + 8*a :=
    (congrArg Set.ncard hu).symm.trans ((Set.ncard_union_eq hd (hf.sep _) (hf.sep _)).trans
      (congrArg (U.ncard + ·) ha))
  have he' : C.negativeCorootRoots.ncard / 4 = U.ncard / 4 + 2*a := by omega
  rw [← F.innerFamily_corootParitySign Q hq, relativeParitySign, F.ncard_negative_eraseRoot i Q hq j]
  change -((-1 : ℂ) ^ (U.ncard / 4)) = C.corootParitySign
  rw [corootParitySign, he', pow_add, pow_mul]
  norm_num

theorem hasRelativeParity_eraseRoot {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup}
    (h : F.HasRelativeParity ρ) : (F.eraseRoot i).HasRelativeParity ρ := by
  intro j
  rw [F.relativeParitySign_eraseRoot i]
  exact h (i.succAbove j)

end Langlands.RealReductive.ParabolicPair.RelativeCorootFamily
