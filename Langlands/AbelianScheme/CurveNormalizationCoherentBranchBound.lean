import Langlands.AbelianScheme.CurveCoherentBranchSections
import Langlands.AbelianScheme.ReducedCurvePicardTorsionFormula
import Langlands.AlgebraicGeometry.Modules.FiniteSupportSectionsDecomposition
import WeilConjectures.AlgebraicGeometry.Curve.HighDegreeVanishing

/-! # The sum of branch contributions and the coherent normalization quotient -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open scoped BigOperators

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (ν : Y ⟶ X)

private def geometricFiberEquiv_compIso {K : Type u} [Field K]
    (y : Spec (.of k) ⟶ X) (e : Spec (.of K) ≅ Spec (.of k)) :
    ν.GeometricFiber (e.hom ≫ y) ≃ ν.GeometricFiber y where
  toFun b := ⟨e.inv ≫ b.val, by rw [Category.assoc, b.property, Iso.inv_hom_id_assoc]⟩
  invFun b := ⟨e.hom ≫ b.val, by rw [Category.assoc, b.property]⟩
  left_inv b := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)

private theorem card_geometricFiber_algClosurePoint_eq_rational [IsFinite ν]
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (z : Z) (hz : IsClosed ({i z} : Set X)) :
    Nat.card (ν.GeometricFiber (Z.algClosurePoint z ≫ i)) =
      Nat.card (ν.GeometricFiber (pointOfClosedPoint p (i z) hz)) := by
  have hz' : IsClosed ({z} : Set Z) := by
    have hpre : ({z} : Set Z) = i ⁻¹' ({i z} : Set X) := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ by rw [h], fun h ↦ i.isEmbedding.injective h⟩
    rw [hpre]
    exact hz.preimage i.continuous
  let E := residueFieldIsoBase (i ≫ p) z hz'
  let t := Spec.algebraMap (Z.residueField z) (AlgebraicClosure (Z.residueField z))
  haveI : IsAlgClosed (Z.residueField z) := Scheme.isAlgClosed_residueField_of_isClosed (i ≫ p) z hz'
  haveI : IsIso (CommRingCat.ofHom (algebraMap (Z.residueField z) (AlgebraicClosure (Z.residueField z)))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  haveI : IsIso t := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom
    (algebraMap (Z.residueField z) (AlgebraicClosure (Z.residueField z))))))
  let e := asIso (t ≫ Spec.map E.inv)
  have hy : pointOfClosedPoint (i ≫ p) z hz' ≫ i = pointOfClosedPoint p (i z) hz :=
    ext_of_apply_closedPoint_eq p (by simp) (by simp)
      ((congrArg i (pointOfClosedPoint_apply (i ≫ p) z hz' _)).trans
        (pointOfClosedPoint_apply p (i z) hz _).symm)
  have he : e.hom ≫ pointOfClosedPoint p (i z) hz = Z.algClosurePoint z ≫ i := by
    rw [← hy, pointOfClosedPoint]
    change (t ≫ Spec.map E.inv) ≫ (Spec.map E.hom ≫ Z.fromSpecResidueField z) ≫ i =
      (t ≫ Z.fromSpecResidueField z) ≫ i
    simp only [Category.assoc]
    rw [← Spec.map_comp_assoc E.hom E.inv, E.hom_inv_id, Spec.map_id, Category.id_comp]
  rw [← he]
  exact Nat.card_congr (geometricFiberEquiv_compIso ν _ e)

variable [IsCurve p] [IsProper p] [IsFinite ν] [Surjective ν] [IsSchemeTheoreticallyDominant ν]

/-- The coherent quotient dominates the branch count. Equality can be tested on any
family of affine charts isolating the points of the closed complement. -/
theorem coherentNormalization_finrank_ge_branchSum_on_charts (V : X.Opens)
    (hV : Dense (V : Set X)) (hν : ∀ U : X.Opens, U ≤ V → IsIso (ν.app U))
    (S : Finset X) (hS : (S : Set X) = (V : Set X)ᶜ)
    (U : X → X.Opens) (hU : ∀ x ∈ S, IsAffineOpen (U x))
    (hmem : ∀ x ∈ S, x ∈ U x) (hsep : ∀ x ∈ S, ∀ y ∈ S, y ∈ U x → y = x) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    let hclosed := (IsCurve.dense_open_finite_complement p V hV).2.1
    let δ := (coherentNormalizationQuotient ν).finrankH k 0
    normalizationBranchSum ν V ≤ δ ∧
      (δ = normalizationBranchSum ν V ↔ ∀ (x : X) (hx : x ∈ S),
        affineBranchDiagonal p ν x (hclosed x (show x ∈ (V : Set X)ᶜ from hS ▸ hx))
          (hU x hx) (hmem x hx)) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  let Q := coherentNormalizationQuotient ν
  let hclosed := (IsCurve.dense_open_finite_complement p V hV).2.1
  have hxcl (x : X) (hx : x ∈ S) : IsClosed ({x} : Set X) :=
    hclosed x (show x ∈ (V : Set X)ᶜ from hS ▸ hx)
  let P (x : S) := (relativeGlobalSections ((U x).ι ≫ p)).obj (Q.restrict (U x).ι)
  let h0 : Q.H 0 ≃ₗ[k] (relativeGlobalSections p).obj Q :=
    { (Scheme.Modules.H.zeroLinearEquiv Q).toAddEquiv with
      map_smul' := fun c ↦ (Scheme.Modules.H.zeroLinearEquiv Q).map_smul (structureRingHom p c) }
  have hsupp : stalkSupport Q ⊆ S := hS ▸ coherentNormalizationQuotient_stalkSupport_subset ν V hν
  let e : Q.H 0 ≃ₗ[k] (∀ x : S, P x) := h0.trans (LinearEquiv.ofBijective
    (sectionsRestrictPi p Q S U) (sectionsRestrictPi_bijective p Q S hxcl hsupp U hmem hsep))
  haveI : Module.Finite k (Q.H 0) := coherentNormalizationQuotient_finite_H_zero p ν
  haveI (x : S) : Module.Finite k (P x) :=
    Module.Finite.of_surjective ((LinearMap.proj (R := k) (φ := fun x : S ↦ P x) x).comp
      e.toLinearMap) ((LinearMap.proj_surjective (R := k) (φ := fun x : S ↦ P x) x).comp e.surjective)
  have hδ : Q.finrankH k 0 = ∑ x : S, Module.finrank k (P x) :=
    e.finrank_eq.trans (Module.finrank_pi_fintype k)
  let y (x : S) := pointOfClosedPoint p x.val (hxcl x.val x.property)
  have hy (x : S) : y x default ∈ U x := by simpa [y] using hmem x.val x.property
  let r (x : S) := Nat.card (ν.GeometricFiber (y x)) - 1
  have hlocal (x : S) : r x ≤ Module.finrank k (P x) ∧
      (Module.finrank k (P x) = r x ↔
        affineBranchDiagonal p ν x.val (hxcl x.val x.property)
          (hU x.val x.property) (hmem x.val x.property)) := by
    letI := openSectionAlgebra p (U x)
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U x)
    obtain ⟨c⟩ := nonempty_affineNormalizationQuotient_linearEquiv_sections p ν (hU x.val x.property)
    have hfin := Module.Finite.of_surjective c.symm.toLinearMap c.symm.surjective
    have hb := affineBranchResidue_codimension p ν (hU x.val x.property) (hy x)
      (pointOfClosedPoint_comp p x.val (hxcl x.val x.property)) hfin
    have hcf : Module.finrank k (affineNormalizationQuotient p ν (hU x.val x.property)) =
        Module.finrank k (P x) := c.finrank_eq
    dsimp only at hb
    rw [← hcf]
    exact hb
  let I := reducedClosedComplement V
  let Z := I.subscheme
  let i := I.subschemeι
  have hi : Set.range i = (S : Set X) := V.range_closedComplement.trans hS.symm
  let E : Z ≃ S := Equiv.ofBijective (fun z ↦ ⟨i z, Finset.mem_coe.mp (hi ▸ Set.mem_range_self z)⟩)
    ⟨fun z w h ↦ by
      have h' := Subtype.ext_iff.mp h
      exact i.isEmbedding.injective h',
      fun x ↦ by
        obtain ⟨z, hz⟩ : x.val ∈ Set.range i := hi.symm ▸ Finset.mem_coe.mpr x.property
        exact ⟨z, Subtype.ext hz⟩⟩
  letI : Fintype Z := Fintype.ofEquiv S E.symm
  have hr : normalizationBranchSum ν V = ∑ x : S, r x := by
    change ∑ᶠ z : Z, (Nat.card (ν.GeometricFiber (Z.algClosurePoint z ≫ i)) - 1) = _
    rw [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ z : Z, r (E z) := Finset.sum_congr rfl fun z _ ↦
        congrArg (· - 1) (card_geometricFiber_algClosurePoint_eq_rational p ν i z
          (hxcl (E z).val (E z).property))
      _ = ∑ x : S, r x := E.sum_comp r
  rw [hδ, hr]
  refine ⟨Finset.sum_le_sum (fun x _ ↦ (hlocal x).1), ?_⟩
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le (fun x _ ↦ (hlocal x).1)]
  exact ⟨fun h x hx ↦ (hlocal ⟨x, hx⟩).2.mp (h ⟨x, hx⟩ (Finset.mem_univ _)).symm,
    fun h x _ ↦ ((hlocal x).2.mpr (h x.val x.property)).symm⟩

/-- A finite set of closed points admits affine neighbourhoods isolating each point
from the others. -/
theorem exists_affine_charts_isolating {X : Scheme.{u}} (S : Finset X)
    (hS : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ U : X → X.Opens, (∀ x ∈ S, IsAffineOpen (U x)) ∧ (∀ x ∈ S, x ∈ U x) ∧
      ∀ x ∈ S, ∀ y ∈ S, y ∈ U x → y = x := by
  classical
  have hchart (x : X) (hx : x ∈ S) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∀ y ∈ S, y ∈ U → y = x := by
    let W : X.Opens := ⟨((S.erase x : Finset X) : Set X)ᶜ, (isClosed_finset_of_isClosed_singleton _
      fun y hy ↦ hS y (Finset.mem_of_mem_erase hy)).isOpen_compl⟩
    obtain ⟨U, hU, hmem, hle⟩ := exists_isAffineOpen_mem_and_subset (U := W) (x := x)
      (by change x ∉ S.erase x; simp)
    exact ⟨U, hU, hmem, fun y hy hyU ↦ by
      by_contra hne
      exact (hle hyU : y ∉ S.erase x) (Finset.mem_erase.mpr ⟨hne, hy⟩)⟩
  let U (x : X) := if hx : x ∈ S then (hchart x hx).choose else ⊥
  exact ⟨U, fun x hx ↦ by simpa only [U, dif_pos hx] using (hchart x hx).choose_spec.1,
    fun x hx ↦ by simpa only [U, dif_pos hx] using (hchart x hx).choose_spec.2.1,
    fun x hx y hy hyU ↦ (hchart x hx).choose_spec.2.2 y hy (by simpa only [U, dif_pos hx] using hyU)⟩

end Langlands.AbelianScheme
