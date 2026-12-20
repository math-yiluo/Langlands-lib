import Langlands.GroupScheme.Lie.OpenTorusLieSlice
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedTransport

/-! # Local openness with control of the Lie slice parameter

The point calculations and restriction to the smooth locus follow
`Langlands.GroupScheme.Lie.OpenTorusLieSlice`. The open subset of the
source here also controls the second component of the product.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.TangentSmoothness
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Weighted.OpenLieSlice

open GroupScheme GroupScheme.Lie GroupScheme.MatrixRepresentation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [NontriviallyNormedField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} {d e : ℕ}

private theorem ΓSpecIso_hom_scalarMap_identity (a : k) :
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) a) = a := by
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) = a
  exact Iso.inv_hom_id_apply _ _

private theorem coefficientCoordinates_rationalPointEquiv
    (p : RationalPoint k (coefficientSpace (Fin d) (CommRingCat.of k))) :
    coefficientCoordinates (rationalPointEquiv k _ p) = coefficientCoordinates p := by
  funext i
  change ((rationalPointEquiv k _ p).left.appTop) _ = p.left.appTop _
  rw [rationalPointEquiv_left]
  rfl

/-- Coordinate vector of a rational point of a coefficient space. -/
def parameters (p : RingPoint k (coefficientSpace (Fin d) (CommRingCat.of k)) k) : Fin d → k :=
  fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates p i)

theorem continuous_parameters :
    let Y := coefficientSpace (Fin d) (CommRingCat.of k)
    Continuous[schemePointTopology k Y k, inferInstance] (parameters (k := k) (d := d)) := by
  let Y := coefficientSpace (Fin d) (CommRingCat.of k)
  dsimp only
  rw [schemePointTopology_eq_affine]
  apply continuous_pi
  intro i
  let a : AffineCoordinateRing k Y := AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)
  apply ((AlgPoint.continuous_eval a).comp (affineSchemePointHomeomorph k Y k).continuous).congr
  intro p
  obtain ⟨x, rfl⟩ := (rationalPointEquiv k Y).surjective p
  change rationalPointAlgebraHom k Y x a = parameters (rationalPointEquiv k Y x) i
  rw [rationalPointAlgebraHom_apply_appTop]
  unfold parameters
  rw [coefficientCoordinates_rationalPointEquiv]
  rfl

private theorem continuous_constantCoefficientPoint :
    let Y := coefficientSpace (Fin d) (CommRingCat.of k)
    letI : TopologicalSpace (RingPoint k Y k) := schemePointTopology k Y k
    Continuous (fun v : Fin d → k => rationalPointEquiv k Y (constantCoefficientPoint v)) := by
  let Y := coefficientSpace (Fin d) (CommRingCat.of k)
  let A := MvPolynomial (Fin d) k
  let : TopologicalSpace (RingPoint k Y k) := schemePointTopology k Y k
  let f : ringTest k A ⟶ Y := coefficientPoint _ fun i =>
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv (MvPolynomial.X i)
  let ψ := (spectrumAlgebraPointHomeomorph k k A).trans
    (AlgPoint.polynomialPointHomeomorph (R := k) (S := k) (Fin d))
  have hf : Continuous[inferInstance, schemePointTopology k Y k]
      (fun p : RingPoint k (ringTest k A) k => (p ≫ f : RingPoint k Y k)) := by
    have h := schemePointContinuity_proof k k (ringTest k A) Y f
    rwa [schemePointTopology_eq_affine k (ringTest k A) k] at h
  have hψp (v : Fin d → k) : ψ.symm v = ringTestMap k (MvPolynomial.aeval v) := by
    let φ : A →ₐ[k] k := MvPolynomial.aeval v
    have hφ : affineRingPointEquiv k A k (ringTestMap k φ) = φ := by
      apply AlgHom.toRingHom_injective
      change (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom = φ.toRingHom
      rw [Spec.preimage_map]
      rfl
    change ψ.symm v = ringTestMap k φ
    apply ψ.injective
    rw [Homeomorph.apply_symm_apply]
    funext i
    simp only [ψ, Homeomorph.trans_apply, spectrumAlgebraPointHomeomorph_apply]
    change v i = affineRingPointEquiv k A k (ringTestMap k φ) (MvPolynomial.X i)
    rw [hφ]
    exact (MvPolynomial.aeval_X v i).symm
  have heq (v : Fin d → k) : rationalPointEquiv k Y (constantCoefficientPoint v) = ψ.symm v ≫ f := by
    apply coefficientCoordinates_injective
    have hcoords : coefficientCoordinates f = fun i =>
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv (MvPolynomial.X i) :=
      coefficientCoordinates_coefficientPoint _ _
    rw [coefficientCoordinates_rationalPointEquiv, hψp, coefficientCoordinates_comp, hcoords,
      constantCoefficientPoint, coefficientCoordinates_coefficientPoint]
    funext i
    let φ : CommRingCat.of A ⟶ CommRingCat.of k :=
      CommRingCat.ofHom (MvPolynomial.aeval v).toRingHom
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) (MvPolynomial.X i)
    have hi : φ (MvPolynomial.X i) = v i := MvPolynomial.aeval_X v i
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv (φ (MvPolynomial.X i)) =
      (Spec.map φ).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (MvPolynomial.X i)) at h
    rw [hi] at h
    exact h
  simpa only [Function.comp_def, ← heq] using hf.comp ψ.symm.continuous

private theorem rationalPointEquiv_eq_constantCoefficientPoint_of_coordinates
    (v : Fin d → k) (p : RingPoint k (coefficientSpace (Fin d) (CommRingCat.of k)) k)
    (hp : (fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (coefficientCoordinates p i)) = v) :
    p = rationalPointEquiv k _ (constantCoefficientPoint v) := by
  apply coefficientCoordinates_injective
  rw [coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
    coefficientCoordinates_coefficientPoint]
  funext i
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).injective
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates p i) =
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (v i))
  rw [Iso.inv_hom_id_apply]
  exact congrFun hp i

variable [CompleteSpace k]

/-- If the infinitesimal action together with the slice directions
spans the coefficient space, restricting parameters to any open set
containing the given parameter still covers a neighborhood. -/
theorem exists_open_slice [IsAffineHom G.X.hom]
    [Smooth G.X.hom] (ρ : MatrixRepresentation G (Fin d))
    (B : Matrix (Fin d) (Fin e) k) (t₀ : Fin e → k)
    (h : ∀ v : Fin d → k, ∃ (ξ : lieKernel G k) (t' : Fin e → k),
      ρ.tangentMatrix k ξ *ᵥ (B *ᵥ t₀) + B *ᵥ t' = v)
    (W : Set (Fin e → k)) (hW : IsOpen W) (ht : t₀ ∈ W) :
    ∃ U : Set (Fin d → k), IsOpen U ∧ B *ᵥ t₀ ∈ U ∧ ∀ v ∈ U,
      ∃ (g : G.affinePoints (.of (CommRingCat.of k) k)) (t : Fin e → k),
        t ∈ W ∧ ρ.affineAction (.of (CommRingCat.of k) k) g (B *ᵥ t) = v := by
  let X := G.X ⊗ coefficientSpace (Fin e) (CommRingCat.of k)
  let Y := coefficientSpace (Fin d) (CommRingCat.of k)
  let f : X ⟶ Y := sliceMap ρ B
  let p : RationalPoint k X := slicePoint t₀
  have : Smooth X.hom := smooth_tensor _ _ inferInstance
    (inferInstanceAs (Smooth (𝔸(ULift.{u} (Fin e); Spec (CommRingCat.of k)) ↘ _)))
  have : LocallyOfFiniteType Y.hom := inferInstanceAs
    (LocallyOfFiniteType (𝔸(ULift.{u} (Fin d); Spec (CommRingCat.of k)) ↘ _))
  have := locallyOfFinitePresentation_of_comp_eq f.left (Over.w f)
  let V := f.left.smoothLocus
  have hp : p.left (IsLocalRing.closedPoint k) ∈ V :=
    mem_smoothLocus_of_isTangentSurjectiveAt f.left (Over.w f)
      (Over.w p) (isTangentSurjectiveAt_sliceMap ρ B t₀ h)
  let fV := openOverι k X V ≫ f
  have : Smooth fV.left := by
    change Smooth (V.ι ≫ f.left)
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Opens.ι_preimage_self]
  let : TopologicalSpace (RingPoint k Y k) := schemePointTopology k Y k
  let : TopologicalSpace (RingPoint k (openOver k X V) k) :=
    schemePointTopology k (openOver k X V) k
  let s : RingPoint k (openOver k X V) k → RingPoint k Y k := fun q => q ≫ fV
  let a : (Fin d → k) → RingPoint k Y k :=
    fun v => rationalPointEquiv k Y (constantCoefficientPoint v)
  let q := rationalPointEquiv k X p
  have hq : Set.range q.left ⊆ V := by
    apply (range_subset_open_iff_closedPoint k X k V q).2
    change (rationalPointEquiv k X p).left (IsLocalRing.closedPoint k) ∈ V
    rw [rationalPointEquiv_left]
    exact hp
  have hB : B.map (algebraMap k k) = B := by
    ext i j
    simp
  have hscalar {r : ℕ} (t : Fin r → k) :
      (fun j => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
        (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (t j))) = t :=
    funext fun j => ΓSpecIso_hom_scalarMap_identity (t j)
  have hqp : q ≫ f = a (B *ᵥ t₀) := by
    apply rationalPointEquiv_eq_constantCoefficientPoint_of_coordinates
    have h₁ : q = lift 1 (rationalPointEquiv k _ (constantCoefficientPoint t₀)) := by
      change (ringTestSelfIso k).hom ≫
          lift (1 : RationalPoint k G.X) (constantCoefficientPoint t₀) ≫
            𝟙 (G.X ⊗ coefficientSpace (Fin e) (CommRingCat.of k)) =
        lift 1 ((ringTestSelfIso k).hom ≫ constantCoefficientPoint t₀ ≫ 𝟙 _)
      rw [Category.comp_id, Category.comp_id, comp_lift, MonObj.comp_one]
    change (fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (coefficientCoordinates (q ≫ sliceMap ρ B) i)) = _
    rw [h₁, affineCoordinates_sliceMap ρ B (.of (CommRingCat.of k) k)]
    rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec,
      coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
      coefficientCoordinates_coefficientPoint]
    change B.map (algebraMap k k) *ᵥ _ = _
    rw [hB, hscalar]
  have hLift : (openPointLift k X k V q hq ≫ openOverι k X V) = q :=
    openPointMap_lift k X k V q hq
  let u := openOverι k X V ≫ snd G.X (coefficientSpace (Fin e) (CommRingCat.of k))
  let tV : RingPoint k (openOver k X V) k → Fin e → k := fun z => parameters (z ≫ u)
  have htV : Continuous tV := by
    let Z := coefficientSpace (Fin e) (CommRingCat.of k)
    let : TopologicalSpace (RingPoint k Z k) := schemePointTopology k Z k
    exact continuous_parameters.comp (schemePointContinuity_proof k k _ _ u)
  have htq : tV (openPointLift k X k V q hq) = t₀ := by
    dsimp only [tV, u]
    rw [← Category.assoc, hLift]
    have hh : q ≫ snd G.X (coefficientSpace (Fin e) (CommRingCat.of k)) =
        rationalPointEquiv k _ (constantCoefficientPoint t₀) := by
      change ((ringTestSelfIso k).hom ≫
          lift (1 : RationalPoint k G.X) (constantCoefficientPoint t₀) ≫
            𝟙 (G.X ⊗ coefficientSpace (Fin e) (CommRingCat.of k))) ≫ _ =
        (ringTestSelfIso k).hom ≫ constantCoefficientPoint t₀ ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id, Category.assoc, lift_snd]
    rw [hh]
    unfold parameters
    rw [coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
      coefficientCoordinates_coefficientPoint]
    exact hscalar _
  refine ⟨a ⁻¹' (s '' (tV ⁻¹' W)), ((isOpenMap_smoothSchemePointMap k fV) _
    (hW.preimage htV)).preimage continuous_constantCoefficientPoint, ?_, ?_⟩
  · refine ⟨openPointLift k X k V q hq, ?_, ?_⟩
    · exact Set.mem_preimage.mpr (htq.symm ▸ ht)
    · dsimp only [s, fV]
      rw [← Category.assoc, hLift, hqp]
  · rintro v ⟨qV, ht', hqV⟩
    let r := qV ≫ openOverι k X V
    let g := r ≫ fst G.X (coefficientSpace (Fin e) (CommRingCat.of k))
    let x := r ≫ snd G.X (coefficientSpace (Fin e) (CommRingCat.of k))
    let t : Fin e → k := fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates x i)
    have hr : lift g x = r := by
      dsimp only [g, x]
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have hrf : r ≫ f = a v := Category.assoc _ _ _ |>.trans hqV
    have hc := affineCoordinates_sliceMap ρ B (.of (CommRingCat.of k) k) g x
    rw [hr, hrf, coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
      coefficientCoordinates_coefficientPoint] at hc
    change (fun j => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (v j))) =
      (ρ.affineMatrix (.of (CommRingCat.of k) k) g : Matrix (Fin d) (Fin d) k) *ᵥ
        (B.map (algebraMap k k) *ᵥ t) at hc
    rw [hscalar, hB] at hc
    refine ⟨g, t, ?_, hc.symm⟩
    change parameters ((qV ≫ openOverι k X V) ≫ snd G.X _) ∈ W
    rw [Category.assoc]
    exact ht'

end Langlands.Endoscopy.Weighted.OpenLieSlice
