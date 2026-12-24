import Langlands.GroupScheme.Rational.TorusGaloisHilbert90Statement
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof

/-! # Hilbert's Theorem 90 for tori over small open subgroups of the Galois group -/

noncomputable section

namespace Langlands.GroupScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry GaloisPointComparison GaloisPoint
open scoped _root_.CategoryTheory.MonObj

universe u

namespace TorusGaloisHilbert90

/-- A torus over `F` splits over a finite intermediate field of a separable closure of `F`. -/
theorem exists_split_intermediate (F K : Type u) [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] (T : GroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ IsSplitTorus (baseChanged F E T) := by
  obtain ⟨L, hL, hA, hfin, hgal, hs⟩ := torusFiniteGaloisSplitting F T hT
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Algebra.IsSeparable F L := IsGalois.to_isSeparable
  let f : L →ₐ[F] K := IsSepClosed.lift
  let : Algebra L K := f.toRingHom.toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let E := IntermediateField.normalClosure F L K
  exact ⟨E, inferInstance, hs.baseChange_fieldTower F L E T⟩

end TorusGaloisHilbert90

open TorusGaloisHilbert90 in
/-- Hilbert's Theorem 90 for a torus over the open subgroups of `Gal(K/F)` fixing a splitting
field. -/
theorem torusGaloisHilbert90 : TorusGaloisHilbert90Statement.{u} := by
  intro F K _ _ _ _ T hT
  have : IsGalois F K := IsSepClosure.isGalois
  have : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T hT
  obtain ⟨E, hEfin, hEs⟩ := exists_split_intermediate F K T hT
  refine ⟨E.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen E,
    fun Δ hΔ hΔE a ha hcoc => ?_⟩
  let L' : IntermediateField F K := IntermediateField.fixedField Δ
  have hfix : L'.fixingSubgroup = Δ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Δ, Subgroup.isClosed_of_isOpen Δ hΔ⟩
  have hL'fin : FiniteDimensional F L' :=
    (InfiniteGalois.isOpen_iff_finite L').mp (by rw [hfix]; exact hΔ)
  have hEL' : E ≤ L' := (IntermediateField.le_iff_le Δ E).mpr hΔE
  let : Algebra E L' := (IntermediateField.inclusion hEL').toRingHom.toAlgebra
  have : IsScalarTower F E L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hS : IsSplitTorus (baseChanged F L' T) := hEs.baseChange_fieldTower F E L' T
  let S := baseChanged F L' T
  have : IsAffine S.X.left := by
    change IsAffine (Limits.pullback T.X.hom (baseMap F L'))
    infer_instance
  let e := coefficientBaseChangeEquiv F L' K T
  have he (σ : K ≃ₐ[L'] K) (x : S.affinePoints (CommAlgCat.of L' K)) :
      e (conjugate L' K S σ x) = conjugate F K T (σ.restrictScalars F) (e x) :=
    coefficientBaseChangeEquiv_conjugate F L' K T σ x
  have hmem (σ : K ≃ₐ[L'] K) : σ.restrictScalars F ∈ Δ := by
    rw [← hfix]
    intro x
    exact σ.commutes x
  let d (σ : K ≃ₐ[L'] K) := e.symm (a (σ.restrictScalars F))
  have hd (σ τ : K ≃ₐ[L'] K) : d (σ * τ) = d σ * conjugate L' K S σ (d τ) := by
    apply e.injective
    rw [map_mul, he]
    simp only [d, MulEquiv.apply_symm_apply]
    exact hcoc _ (hmem σ) _ (hmem τ)
  have ha1 : a 1 = 1 := by
    have h := hcoc 1 Δ.one_mem 1 Δ.one_mem
    rw [one_smul, mul_one] at h
    exact mul_eq_left.mp h.symm
  obtain ⟨M₀, hM₀, hsub⟩ := (krullTopology_mem_nhds_one_iff F K _).mp
    ((ha.isOpen_fiber (a 1)).mem_nhds rfl)
  obtain ⟨M, hM, hm⟩ := TorusH1.restrict_finite L' M₀
  have htriv (σ : K ≃ₐ[L'] K) (hσ : σ ∈ M.fixingSubgroup) : d σ = 1 := by
    have h : a (σ.restrictScalars F) = a 1 := hsub (hm σ hσ)
    simp only [d, h, ha1, map_one]
  obtain ⟨b, hb⟩ := TorusH1.split_coboundary_of_finite S hS d hd ⟨M, hM, htriv⟩
  refine ⟨e b, fun δ hδ => ?_⟩
  let τ : K ≃ₐ[L'] K := L'.fixingSubgroupEquiv ⟨δ, by rw [hfix]; exact hδ⟩
  have h := congrArg e (hb τ)
  simp only [d, map_mul, map_inv, he, MulEquiv.apply_symm_apply] at h
  exact h

end Langlands.GroupScheme
