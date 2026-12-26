import Langlands.GroupScheme.Lie.LocalizedSliceImage
import Langlands.AlgebraicGeometry.PointTopology.CompleteFieldSmoothOpenProof
import Langlands.AlgebraicGeometry.PointTopology.AffineSchemeTopologyFamily
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Open image of a Lie slice under translates near the identity

Over a complete nontrivially normed field, the translates `ρ(g) (B t)` of a transversal linear
slice, with the slice parameter `t` restricted to any neighbourhood of `t₀` and the rational point
`g` restricted to any open set of rational points containing the identity, fill an open
neighbourhood of `B t₀`. -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.PointTopology Langlands.AlgebraicGeometry.TangentSmoothness
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Lie

open MatrixRepresentation

variable {k : Type u} [NontriviallyNormedField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} {d e : ℕ}

/-- Global sections of the base, identified with `k`, on a scalar section. -/
private theorem sliceOne_ΓSpecIso_hom_scalarMap (a : k) :
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) a) = a := by
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) = a
  exact Iso.inv_hom_id_apply _ _

/-- Transport of a rational point to the identity test keeps its coordinates. -/
private theorem sliceOne_coefficientCoordinates_rationalPointEquiv
    (p : RationalPoint k (coefficientSpace (Fin d) (CommRingCat.of k))) :
    coefficientCoordinates (rationalPointEquiv k _ p) = coefficientCoordinates p := by
  funext i
  change ((rationalPointEquiv k _ p).left.appTop) _ = p.left.appTop _
  rw [rationalPointEquiv_left]
  rfl

/-- The `k`-point of affine space with given coordinates depends continuously on them. -/
private theorem sliceOne_continuous_constantCoefficientPoint :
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
  have heq (v : Fin d → k) :
      rationalPointEquiv k Y (constantCoefficientPoint v) = ψ.symm v ≫ f := by
    apply coefficientCoordinates_injective
    have hcoords : coefficientCoordinates f = fun i =>
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv (MvPolynomial.X i) :=
      coefficientCoordinates_coefficientPoint _ _
    rw [sliceOne_coefficientCoordinates_rationalPointEquiv, hψp, coefficientCoordinates_comp,
      hcoords, constantCoefficientPoint, coefficientCoordinates_coefficientPoint]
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

/-- A `k`-point of affine space is the constant point of its coordinate vector. -/
private theorem sliceOne_eq_constantCoefficientPoint_of_coordinates
    (v : Fin d → k) (p : RingPoint k (coefficientSpace (Fin d) (CommRingCat.of k)) k)
    (hp : (fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (coefficientCoordinates p i)) = v) :
    p = rationalPointEquiv k _ (constantCoefficientPoint v) := by
  apply coefficientCoordinates_injective
  rw [sliceOne_coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
    coefficientCoordinates_coefficientPoint]
  funext i
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).injective
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates p i) =
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (v i))
  rw [Iso.inv_hom_id_apply]
  exact congrFun hp i

/-- The value of the global-section comparison of an affine point is the pullback of the
section along the point. -/
private theorem sliceOne_affineSchemePointEquiv_apply (X : Over (Spec (CommRingCat.of k)))
    [IsAffine X.left] (p : RingPoint k X k) (a : AffineCoordinateRing k X) :
    affineSchemePointEquiv k X k p a =
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom (p.left.appTop a) := by
  dsimp only [RingPoint] at p
  have h : CommRingCat.ofHom (affineSchemePointEquiv k X k p).toAlgHom.toRingHom =
      p.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom := by
    apply Spec.map_injective
    rw [affineSchemePointEquiv_spec k k p, Spec.map_comp, ← Scheme.isoSpec_Spec_hom,
      ← Scheme.isoSpec_hom_naturality]
    rfl
  exact congrArg (fun f => f.hom a) h

/-- The coordinates of the `k`-points of affine space depend continuously on the point. -/
private theorem sliceOne_continuous_coordinates :
    Continuous (fun p : RingPoint k (coefficientSpace (Fin d) (CommRingCat.of k)) k =>
        fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates p i)) := by
  refine continuous_pi fun i => ?_
  have hev : (fun p : RingPoint k (coefficientSpace (Fin d) (CommRingCat.of k)) k =>
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates p i)) =
      fun p => affineSchemePointEquiv k (coefficientSpace (Fin d) (CommRingCat.of k)) k p
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) := by
    funext p
    exact (sliceOne_affineSchemePointEquiv_apply _ p _).symm
  rw [hev]
  exact (AlgPoint.continuous_eval _).comp
    (affineSchemePointHomeomorph k (coefficientSpace (Fin d) (CommRingCat.of k)) k).continuous

variable [CompleteSpace k]

set_option maxHeartbeats 800000 in
/-- **Openness of a slice image under translates near the identity.** Over a complete
nontrivially normed field, let a matrix representation `ρ` of a smooth affine group and a matrix
`B` satisfy the transversality condition that every vector is `ρ(ξ) (B t₀) + B t'` for a Lie
element `ξ` and a vector `t'`. Then for every neighbourhood `N` of `t₀` and every set `P` of
rational points that is open for the scheme-point topology and contains the identity, the
vectors `ρ(g) (B t)` with `g ∈ P` and `t ∈ N` fill an open neighbourhood of `B t₀`. -/
theorem exists_open_sliceImage_nhds_of_one_mem [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (ρ : MatrixRepresentation G (Fin d)) (B : Matrix (Fin d) (Fin e) k) (t₀ : Fin e → k)
    (h : ∀ v : Fin d → k, ∃ (ξ : lieKernel G k) (t' : Fin e → k),
      ρ.tangentMatrix k ξ *ᵥ (B *ᵥ t₀) + B *ᵥ t' = v)
    {N : Set (Fin e → k)} (hN : N ∈ 𝓝 t₀)
    {P : Set (RingPoint k G.X k)} (hP : IsOpen[schemePointTopology k G.X k] P)
    (h1 : (1 : ringTest k k ⟶ G.X) ∈ P) :
    ∃ U : Set (Fin d → k), IsOpen U ∧ B *ᵥ t₀ ∈ U ∧ ∀ v ∈ U,
      ∃ (g : G.affinePoints (.of (CommRingCat.of k) k)) (t : Fin e → k),
        (g : RingPoint k G.X k) ∈ P ∧ t ∈ N ∧
        ρ.affineAction (.of (CommRingCat.of k) k) g (B *ᵥ t) = v := by
  obtain ⟨N', hN'N, hN'o, ht₀N'⟩ := mem_nhds_iff.mp hN
  let X := G.X ⊗ coefficientSpace (Fin e) (CommRingCat.of k)
  let Y := coefficientSpace (Fin d) (CommRingCat.of k)
  let Z := coefficientSpace (Fin e) (CommRingCat.of k)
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
  -- The slice coordinate of a point of the smooth locus.
  let τ : RingPoint k (openOver k X V) k → (Fin e → k) := fun qV i =>
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (coefficientCoordinates (qV ≫ (openOverι k X V ≫ snd G.X Z)) i)
  have hτ : Continuous τ := by
    have h₁ := schemePointContinuity_proof k k (openOver k X V) Z (openOverι k X V ≫ snd G.X Z)
    rw [schemePointTopology_eq_affine k Z k] at h₁
    exact (sliceOne_continuous_coordinates (k := k) (d := e)).comp h₁
  -- The group coordinate of a point of the smooth locus.
  let gpt : RingPoint k (openOver k X V) k → RingPoint k G.X k := fun qV =>
    qV ≫ (openOverι k X V ≫ fst G.X Z)
  let : TopologicalSpace (RingPoint k G.X k) := schemePointTopology k G.X k
  have hgpt : Continuous gpt :=
    schemePointContinuity_proof k k (openOver k X V) G.X (openOverι k X V ≫ fst G.X Z)
  let O : Set (RingPoint k (openOver k X V) k) := τ ⁻¹' N' ∩ gpt ⁻¹' P
  have hO : IsOpen O := (hN'o.preimage hτ).inter (hP.preimage hgpt)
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
    funext fun j => sliceOne_ΓSpecIso_hom_scalarMap (t j)
  have h₁ : q = lift 1 (rationalPointEquiv k _ (constantCoefficientPoint t₀)) := by
    change (ringTestSelfIso k).hom ≫
        lift (1 : RationalPoint k G.X) (constantCoefficientPoint t₀) ≫
          𝟙 (G.X ⊗ coefficientSpace (Fin e) (CommRingCat.of k)) =
      lift 1 ((ringTestSelfIso k).hom ≫ constantCoefficientPoint t₀ ≫ 𝟙 _)
    rw [Category.comp_id, Category.comp_id, comp_lift, MonObj.comp_one]
  have hqp : q ≫ f = a (B *ᵥ t₀) := by
    apply sliceOne_eq_constantCoefficientPoint_of_coordinates
    change (fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (coefficientCoordinates (q ≫ sliceMap ρ B) i)) = _
    rw [h₁, affineCoordinates_sliceMap ρ B (.of (CommRingCat.of k) k)]
    rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec,
      sliceOne_coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
      coefficientCoordinates_coefficientPoint]
    change B.map (algebraMap k k) *ᵥ _ = _
    rw [hB, hscalar]
  have hLift : (openPointLift k X k V q hq ≫ openOverι k X V) = q :=
    openPointMap_lift k X k V q hq
  have hτq : τ (openPointLift k X k V q hq) = t₀ := by
    change (fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (coefficientCoordinates (openPointLift k X k V q hq ≫ (openOverι k X V ≫
        snd G.X Z)) i)) = t₀
    rw [← Category.assoc, hLift, h₁, lift_snd, sliceOne_coefficientCoordinates_rationalPointEquiv,
      constantCoefficientPoint, coefficientCoordinates_coefficientPoint]
    exact hscalar t₀
  refine ⟨a ⁻¹' (s '' O), ((isOpenMap_smoothSchemePointMap k fV) O hO).preimage
    sliceOne_continuous_constantCoefficientPoint, ?_, ?_⟩
  · refine ⟨openPointLift k X k V q hq, ⟨?_, ?_⟩, ?_⟩
    · change τ (openPointLift k X k V q hq) ∈ N'
      rw [hτq]
      exact ht₀N'
    · change (openPointLift k X k V q hq ≫ (openOverι k X V ≫ fst G.X Z)) ∈ P
      rw [← Category.assoc, hLift, h₁, lift_fst]
      exact h1
    · dsimp only [s, fV]
      rw [← Category.assoc, hLift, hqp]
  · rintro v ⟨qV, hqVO, hqV⟩
    let r := qV ≫ openOverι k X V
    let g := r ≫ fst G.X Z
    let x := r ≫ snd G.X Z
    let t : Fin e → k := fun i =>
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom (coefficientCoordinates x i)
    have hτt : τ qV = t := by
      change (fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
        (coefficientCoordinates (qV ≫ (openOverι k X V ≫ snd G.X Z)) i)) =
        fun i => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
          (coefficientCoordinates ((qV ≫ openOverι k X V) ≫ snd G.X Z) i)
      rw [Category.assoc]
    have ht : t ∈ N := hN'N (hτt ▸ hqVO.1)
    have hg : g ∈ P := by
      have h2 : gpt qV ∈ P := hqVO.2
      change (qV ≫ (openOverι k X V ≫ fst G.X Z)) ∈ P at h2
      rw [← Category.assoc] at h2
      exact h2
    have hr : lift g x = r := by
      dsimp only [g, x]
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have hrf : r ≫ f = a v := Category.assoc _ _ _ |>.trans hqV
    have hc := affineCoordinates_sliceMap ρ B (.of (CommRingCat.of k) k) g x
    rw [hr, hrf, sliceOne_coefficientCoordinates_rationalPointEquiv, constantCoefficientPoint,
      coefficientCoordinates_coefficientPoint] at hc
    change (fun j => (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (scalarMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (v j))) =
      (ρ.affineMatrix (.of (CommRingCat.of k) k) g : Matrix (Fin d) (Fin d) k) *ᵥ
        (B.map (algebraMap k k) *ᵥ t) at hc
    rw [hscalar, hB] at hc
    exact ⟨g, t, hg, ht, hc.symm⟩

end Langlands.GroupScheme.Lie
