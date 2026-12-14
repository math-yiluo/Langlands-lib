import Langlands.Representation.RealReductive.CompactCartanLowestVermaWeights
import Langlands.Representation.RealReductive.ZuckermanCochainWeights

/-! # A root basis of the compact Lie algebra modulo its Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Algebra.HarishChandra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {X : H}
  (B : SortedWeightBasis H X) (hab : IsLieAbelian H)

/-- The nonzero-weight members of a sorted basis project to a basis modulo the
abelian subalgebra. -/
def quotientRootBasis (hab : IsLieAbelian H) :
    Basis {i // B.w i ≠ 0} ℂ (L ⧸ H.toSubmodule) := by
  classical
  let v (i : {i // B.w i ≠ 0}) := H.toSubmodule.mkQ (B.b i.val)
  refine Basis.mk (v := v) ?_ ?_
  · refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have hm : (∑ i : {i // B.w i ≠ 0}, c i • B.b i.val) ∈ H := by
      apply (Submodule.Quotient.mk_eq_zero H.toSubmodule).mp
      change H.toSubmodule.mkQ _ = 0
      rw [map_sum]
      simp only [map_smul]
      exact hc
    have he := B.repr_eq_zero_of_mem hab hm j.val j.property
    rw [← Basis.coord_apply, map_sum, Finset.sum_eq_single j] at he
    · simpa [Basis.coord_apply] using he
    · intro i _ hij
      simp [Basis.coord_apply, show i.val ≠ j.val from fun h => hij (Subtype.ext h)]
    · simp
  · intro y _
    obtain ⟨z, rfl⟩ := H.toSubmodule.mkQ_surjective y
    rw [← B.b.sum_repr z, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases h : B.w i = 0
    · have hmem := (B.zero i ((B.realWeight_eq_zero_iff i).mpr h)).1
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero H.toSubmodule).mpr hmem]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩

theorem quotientRootBasis_apply (i : {i // B.w i ≠ 0}) :
    quotientRootBasis B hab i = H.toSubmodule.mkQ (B.b i.val) := by
  rw [quotientRootBasis, Basis.mk_apply]

theorem quotientRootBasis_lie (i : {i // B.w i ≠ 0}) (Y : H) :
    quotientAd H Y (quotientRootBasis B hab i) = B.w i.val Y • quotientRootBasis B hab i := by
  rw [quotientRootBasis_apply, quotientAd_mkQ, B.lie_eq, map_smul]

end Langlands.RealReductive.Zuckerman

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.RealReductive.Zuckerman Module LieModule

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "K" => R.kAlgebra
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

set_option maxHeartbeats 600000 in
/-- The quotient of the compact Lie algebra by the complex Cartan has a weight
basis indexed without repetition by all compact roots. -/
theorem exists_compactQuotientRootBasis (h𝔱 : R.IsCompactCartan 𝔱)
    (X₀ : 𝔱) (hX₀ : R.IsRegularElement 𝔱 X₀) :
    let t := R.complexCartanInK h𝔱
    ∃ (n : ℕ) (a : Basis (Fin n) ℂ (K ⧸ t.toSubmodule)) (α : Fin n → W),
      Function.Injective α ∧ Set.range α = {β | R.IsCompactRoot 𝔱 β} ∧
      ∀ i (Y : t), quotientAd t Y (a i) = R.compactWeightEquiv h𝔱 (α i) Y • a i := by
  classical
  let e := R.complexCartanInKEquiv h𝔱
  let t := R.complexCartanInK h𝔱
  have hab : IsLieAbelian t :=
    (lie_abelian_iff_equiv_lie_abelian e).mp (R.isLieAbelian_complexCartan h𝔱.1)
  obtain ⟨B, β, hw, hb, -, -⟩ := R.exists_sortedWeightBasis_kAlgebra h𝔱 X₀ hX₀ rfl
  have he (i : Fin B.n) : B.w i = R.compactWeightEquiv h𝔱 (β i) := by
    funext Y
    obtain ⟨Z, rfl⟩ := e.surjective Y
    exact (hw i Z).trans (R.compactWeightEquiv_apply h𝔱 (β i) Z).symm
  let I := {i // B.w i ≠ 0}
  let σ : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨_, (quotientRootBasis B hab).reindex σ, fun i => β (σ.symm i).val, ?_, ?_, ?_⟩
  · intro i j hij
    apply σ.symm.injective
    apply Subtype.ext
    change β (σ.symm i).val = β (σ.symm j).val at hij
    exact B.line _ _ (σ.symm i).property (by rw [he, he, hij])
  · ext γ
    constructor
    · rintro ⟨j, rfl⟩
      let i := σ.symm j
      have hn : β i.val ≠ 0 := by
        intro h
        apply i.property
        rw [he, h, map_zero]
        rfl
      have hv : ((B.b i.val : K) : R.complexLieAlgebra) ≠ 0 :=
        fun h => B.b.ne_zero i.val (Subtype.ext h)
      exact (R.isCompactRoot_iff_mem_kAlgebra_of_rootVector h𝔱 hn (hb i.val) hv).mpr
        (B.b i.val).property
    · intro hγ
      obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hγ.1.2
      let z : K := ⟨v, hγ.2 hv⟩
      have hz : z ≠ 0 := fun h => hne (congrArg Subtype.val h)
      have hwt : z ∈ LieModule.weightSpace (R := ℂ) (↥K) (⇑(R.compactWeightEquiv h𝔱 γ)) := by
        rw [LieModule.mem_weightSpace]
        intro Y
        obtain ⟨Z, rfl⟩ := e.surjective Y
        exact (R.lie_kAlgebra_eq_complexCartanForm h𝔱 (Y := z) hv Z).trans
          (congrArg (fun c : ℂ => c • z) (R.compactWeightEquiv_apply h𝔱 γ Z).symm)
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (show B.b.repr z ≠ 0 by simpa using hz)
      have hwi := weight_eq_of_basis_repr_ne_zero B.b B.w B.mem hwt (Finsupp.mem_support_iff.mp hi)
      have hiγ : β i = γ := (R.compactWeightEquiv h𝔱).injective
        (LinearMap.ext fun Y => congrFun ((he i).symm.trans hwi) Y)
      have hi₀ : B.w i ≠ 0 := by
        intro h
        apply hγ.1.1
        apply (R.compactWeightEquiv h𝔱).injective
        rw [map_zero]
        exact LinearMap.ext fun Y => congrFun (hwi.symm.trans h) Y
      exact ⟨σ ⟨i, hi₀⟩, by simpa only [σ.symm_apply_apply] using hiγ⟩
  · intro i Y
    rw [Basis.reindex_apply, quotientRootBasis_lie, he]

end Langlands.RealReductive.RealReductiveGroup
