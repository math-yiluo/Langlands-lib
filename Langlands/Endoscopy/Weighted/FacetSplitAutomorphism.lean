import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.GroupScheme.Reductive.BasedRootDatumProjection
import Langlands.Ngo.CameralWeylValues
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # Root-datum automorphisms of a split chart from a transport weight -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard

universe i x y r

section RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]

/-- An automorphism of a root pairing over `ℤ` from a lattice automorphism
moving roots by a permutation of the indices and compatible with the pairing
against the coroots. Following Mathlib's contravariant convention for root pairing
morphisms, the stored coweight map is the transpose `fᵗ` (`f.dualMap` read in the coweights),
which sends the coroot of `e i` to the coroot of `i`; the forward action on coroots, sending
the coroot of `i` to that of `e i`, is its inverse `(f⁻¹)ᵗ`. -/
def autOfWeight (P : RootPairing ι ℤ M N) (f : M ≃ₗ[ℤ] M) (e : ι ≃ ι)
    (hroot : ∀ i, f (P.root i) = P.root (e i))
    (hcoroot : ∀ i x, P.toLinearMap (f x) (P.coroot (e i)) = P.toLinearMap x (P.coroot i)) :
    P.Aut where
  weightMap := f
  coweightMap := P.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm)
  indexEquiv := e
  weight_coweight_transpose := by ext; simp
  root_weightMap := by ext i; simp [hroot]
  coroot_coweightMap := by
    ext j
    simp only [LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_eq]
    ext x
    have h := hcoroot (e.symm j) x
    rw [Equiv.apply_symm_apply] at h
    simpa using h
  bijective_weightMap := f.bijective
  bijective_coweightMap := LinearEquiv.bijective _

theorem autOfWeight_weightEquiv (P : RootPairing ι ℤ M N) (f : M ≃ₗ[ℤ] M) (e : ι ≃ ι)
    (hroot : ∀ i, f (P.root i) = P.root (e i))
    (hcoroot : ∀ i x, P.toLinearMap (f x) (P.coroot (e i)) = P.toLinearMap x (P.coroot i)) :
    (autOfWeight P f e hroot hcoroot).weightEquiv = f := by
  ext x
  rfl

theorem autOfWeight_indexEquiv (P : RootPairing ι ℤ M N) (f : M ≃ₗ[ℤ] M) (e : ι ≃ ι)
    (hroot : ∀ i, f (P.root i) = P.root (e i))
    (hcoroot : ∀ i x, P.toLinearMap (f x) (P.coroot (e i)) = P.toLinearMap x (P.coroot i)) :
    (autOfWeight P f e hroot hcoroot).indexEquiv = e :=
  rfl

end RootPairing

section Pinning

universe v

open scoped CategoryTheory.MonObj

variable {K : Type v} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (p : SplitPinning G)

/-- The based projection differs from an automorphism by a Weyl element on the right. -/
theorem inv_basedRootDatumProjection_mul_mem (δ : p.rootDatum.Aut) :
    (p.basedRootDatumProjection δ).val⁻¹ * δ ∈ p.rootDatum.weylGroup := by
  have h := p.conjugate_mem_rootDatum_weylGroup δ⁻¹ _
    (inv_mem (p.basedRootDatumProjection_correction δ))
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using h

/-- Every element of the Weyl group of the root datum is the character action of a point
normalizing the torus. -/
theorem exists_isNormalizingPoint (u : p.rootDatum.Aut) (hu : u ∈ p.rootDatum.weylGroup) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) (σ : p.torus ≅ p.torus),
      IsNormalizingPoint p.inclusion n σ ∧ characterAut σ = u.weightEquiv := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨n, hn⟩ := p.isRootDatum.abstractWeylImage_le ⟨u, hu, rfl⟩
  exact ⟨n.val, normalizingAut p.inclusion n, isNormalizingPoint_normalizingAut p.inclusion n, hn⟩

theorem groupHom_hom_inv_hom {T : CommGroupScheme (Spec (CommRingCat.of K))} (σ : T ≅ T) :
    (CommGroupScheme.groupHom σ.hom).hom.hom ≫ (CommGroupScheme.groupHom σ.inv).hom.hom =
      𝟙 _ := by
  rw [← Grp.comp_hom_hom]
  exact (congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom) σ.hom_inv_id).trans
    (Grp.id_hom_hom _)

theorem groupHom_inv_hom_hom {T : CommGroupScheme (Spec (CommRingCat.of K))} (σ : T ≅ T) :
    (CommGroupScheme.groupHom σ.inv).hom.hom ≫ (CommGroupScheme.groupHom σ.hom).hom.hom =
      𝟙 _ := by
  rw [← Grp.comp_hom_hom]
  exact (congrArg (fun f => (CommGroupScheme.groupHom f).hom.hom) σ.inv_hom_id).trans
    (Grp.id_hom_hom _)

/-- Conjugating a torus point by a normalizing point and then applying the lift of a based
automorphism moves it by the two torus automorphisms. -/
theorem lift_conj_point (ϑ : p.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) (T : Over (Spec (CommRingCat.of K)))
    (h : T ⟶ p.torus.toGrp.X) :
    (G.constantPoint n T * (h ≫ p.inclusion.hom.hom) * (G.constantPoint n T)⁻¹) ≫
        (p.basedRootDatumAutLift ϑ).asIso.hom.hom.hom =
      (h ≫ (CommGroupScheme.groupHom σ.hom).hom.hom ≫
        (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom).hom.hom) ≫
          p.inclusion.hom.hom := by
  rw [← G.comp_innerIso_hom]
  have e1 : p.inclusion.hom.hom ≫ (G.innerIso n).hom.hom.hom =
      (CommGroupScheme.groupHom σ.hom).hom.hom ≫ p.inclusion.hom.hom :=
    congrArg (fun f => f.hom.hom) hn
  have e2 : p.inclusion.hom.hom ≫ (p.basedRootDatumAutLift ϑ).asIso.hom.hom.hom =
      (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom).hom.hom ≫
        p.inclusion.hom.hom :=
    congrArg (fun f => f.hom.hom) (p.basedRootDatumAutLift_square ϑ)
  simp only [Category.assoc]
  rw [reassoc_of% e1, e2]

/-- The character values at the moved torus point. -/
theorem characterValue_lift_conj (ϑ : p.basedRootDatumAut) (σ : p.torus ≅ p.torus)
    {A : Type v} [CommRing A] [Algebra K A] (h : Lie.AffinePoints p.torus.toGrp A)
    (χ : characterLattice p.torus) :
    Lie.characterValue (ϑ.val.weightEquiv (characterAut σ χ))
        (h ≫ (CommGroupScheme.groupHom σ.hom).hom.hom ≫
          (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom).hom.hom) =
      Lie.characterValue χ h := by
  rw [← p.basedRootDatumAutTorusLift_character ϑ]
  change Lie.characterValue ((p.basedRootDatumAutTorusLift ϑ).asIso.inv ≫ σ.inv ≫ χ) _ = _
  rw [Lie.characterValue_comp, Lie.characterValue_comp]
  congr 1
  simp only [Category.assoc]
  rw [reassoc_of% (groupHom_hom_inv_hom (p.basedRootDatumAutTorusLift ϑ).asIso),
    groupHom_hom_inv_hom, Category.comp_id]

/-- Reparametrizing the torus by an automorphism moves the weight spaces. -/
theorem weightSpace_groupHom_comp_le {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (τ : T ≅ T) (i : T.toGrp ⟶ G) (χ : characterLattice T) :
    weightSpace (CommGroupScheme.groupHom τ.hom ≫ i) χ ≤ weightSpace i (τ.inv ≫ χ) := by
  intro X hX A _ _ t
  have h := hX A (t ≫ (CommGroupScheme.groupHom τ.inv).hom.hom)
  have h2 : (t ≫ (CommGroupScheme.groupHom τ.inv).hom.hom) ≫
      (CommGroupScheme.groupHom τ.hom ≫ i).hom.hom = t ≫ i.hom.hom := by
    simp only [Grp.comp_hom_hom, Category.assoc]
    rw [reassoc_of% (groupHom_inv_hom_hom τ)]
  rw [h2, ← Lie.characterValue_comp] at h
  exact h

/-- The lift of a based automorphism carries the weight space of `χ` into that of `ϑ χ`. -/
theorem lift_mem_weightSpace (ϑ : p.basedRootDatumAut) {χ : characterLattice p.torus}
    {X : Additive (lieKernel G (CommRingCat.of K))} (hX : X ∈ weightSpace p.inclusion χ) :
    Lie.targetMapLinear (p.basedRootDatumAutLift ϑ).asIso.hom _ X ∈
      weightSpace p.inclusion (ϑ.val.weightEquiv χ) := by
  have h := lieKernelHomLinear_mem_weightSpace (p.basedRootDatumAutLift ϑ).asIso.hom
    p.inclusion χ hX
  rw [p.basedRootDatumAutLift_square ϑ] at h
  have h' := weightSpace_groupHom_comp_le (p.basedRootDatumAutTorusLift ϑ).asIso p.inclusion χ h
  rw [← p.basedRootDatumAutTorusLift_character ϑ]
  exact h'

theorem targetMap_comp' {H H' H'' : GroupScheme (Spec (CommRingCat.of K))}
    (f : H ⟶ H') (g : H' ⟶ H'') (A : Type v) [CommRing A] [Algebra K A]
    (t : lieKernel H A) :
    Lie.targetMap (f ≫ g) A t = Lie.targetMap g A (Lie.targetMap f A t) :=
  Subtype.ext (Category.assoc _ _ _).symm

/-- The lift of a based automorphism transports toral vectors by its torus automorphism. -/
theorem lift_toralVector (ϑ : p.basedRootDatumAut) {A : Type v} [CommRing A] [Algebra K A]
    (ξ : lieKernel p.torus.toGrp A) :
    Lie.targetMapLinear (p.basedRootDatumAutLift ϑ).asIso.hom A (toralVector p ξ) =
      toralVector p (Lie.targetMap
        (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom) A ξ) := by
  apply Additive.toMul.injective
  change Lie.targetMap (p.basedRootDatumAutLift ϑ).asIso.hom A
      (Lie.targetMap p.inclusion A ξ) = Lie.targetMap p.inclusion A _
  rw [← targetMap_comp', p.basedRootDatumAutLift_square ϑ, targetMap_comp']

/-- A tangent vector of the split torus is determined by its coordinates. -/
theorem isToralTangent_injective {ξ₁ ξ₂ : lieKernel p.torus.toGrp K}
    {x : toralAlgebra K (characterLattice p.torus) →ₐ[K] K}
    (h₁ : IsToralTangent ξ₁ x) (h₂ : IsToralTangent ξ₂ x) : ξ₁ = ξ₂ := by
  obtain ⟨e, he, -⟩ := toralTangent K p.torus p.isSplitTorus
  apply (e K).injective
  rw [(he K ξ₁).unique h₁, (he K ξ₂).unique h₂]

/-- The automorphism `lift ϑ ∘ Ad(n s)`, for a point `n` normalizing the torus through `σ`
and a torus point `s`, moves toral vectors by the two torus automorphisms. -/
theorem lift_adjoint_toralVector (ϑ : p.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) (s : Lie.AffinePoints p.torus.toGrp K)
    (ξ : lieKernel p.torus.toGrp K) :
    Lie.targetMapLinear (p.basedRootDatumAutLift ϑ).asIso.hom K
        (adjoint G K (CameralValues.basePointAt n K * (s ≫ p.inclusion.hom.hom))
          (toralVector p ξ)) =
      toralVector p (Lie.targetMap
        (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom) K
        (Lie.targetMap (CommGroupScheme.groupHom σ.hom) K ξ)) := by
  rw [map_mul, Module.End.mul_apply, toralVector_fixed, ← CameralValues.toralVector_targetMap hn,
    lift_toralVector]

/-- Coordinates of a toral tangent vector moved by the two torus automorphisms: they are
the old coordinates read through the composite action `E` on characters. -/
theorem isToralTangent_lift_conj (ϑ : p.basedRootDatumAut) (σ : p.torus ≅ p.torus)
    (E : characterLattice p.torus ≃ₗ[ℤ] characterLattice p.torus)
    (hE : ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = E χ)
    {ξ : lieKernel p.torus.toGrp K} {x y : toralAlgebra K (characterLattice p.torus) →ₐ[K] K}
    (hx : IsToralTangent ξ x) (hy : ∀ χ, y (toralLinear K (E χ)) = x (toralLinear K χ)) :
    IsToralTangent (Lie.targetMap
        (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom) K
        (Lie.targetMap (CommGroupScheme.groupHom σ.hom) K ξ)) y := by
  intro χ
  obtain ⟨χ, rfl⟩ := E.surjective χ
  have hv : (Lie.targetMap
      (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom) K
      (Lie.targetMap (CommGroupScheme.groupHom σ.hom) K ξ)).val =
      ξ.val ≫ (CommGroupScheme.groupHom σ.hom).hom.hom ≫
        (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom).hom.hom :=
    Category.assoc _ _ _
  rw [hy, hx χ, ← hE χ, hv, characterValue_lift_conj]

theorem lieKernelMapLinear_ofId_self' (X : Additive (lieKernel G (CommRingCat.of K))) :
    lieKernelMapLinear G (Algebra.ofId (CommRingCat.of K) K) X = X := by
  apply Additive.toMul.injective
  rw [lieKernelMapLinear_toMul]
  have h : Algebra.ofId (CommRingCat.of K) K = AlgHom.id (CommRingCat.of K) (CommRingCat.of K) := by
    ext
  rw [h, lieKernelMap_id]

/-- The torus acts on a weight space through the character. -/
theorem adjoint_torusPoint_of_mem_weightSpace {χ : characterLattice p.torus}
    {X : Additive (lieKernel G (CommRingCat.of K))} (hX : X ∈ weightSpace p.inclusion χ)
    (s : Lie.AffinePoints p.torus.toGrp K) :
    adjoint G K (s ≫ p.inclusion.hom.hom) X = (Lie.characterValue χ s : K) • X := by
  have h := hX K s
  rwa [lieKernelMapLinear_ofId_self'] at h

/-- On a weight space, `lift ϑ ∘ Ad(n s)` is `lift ϑ ∘ Ad n` scaled by the character value
at `s`. -/
theorem lift_adjoint_of_mem_weightSpace (ϑ : p.basedRootDatumAut)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) (s : Lie.AffinePoints p.torus.toGrp K)
    {χ : characterLattice p.torus} {X : Additive (lieKernel G (CommRingCat.of K))}
    (hX : X ∈ weightSpace p.inclusion χ) :
    Lie.targetMapLinear (p.basedRootDatumAutLift ϑ).asIso.hom K
        (adjoint G K (CameralValues.basePointAt n K * (s ≫ p.inclusion.hom.hom)) X) =
      (Lie.characterValue χ s : K) •
        Lie.targetMapLinear (p.basedRootDatumAutLift ϑ).asIso.hom K (basePointAdjoint n X) := by
  rw [map_mul, Module.End.mul_apply, adjoint_torusPoint_of_mem_weightSpace p hX s, map_smul,
    map_smul]

/-- `lift ϑ ∘ Ad n` carries the weight space of `χ` into that of `ϑ (σ⁻¹ ≫ χ)`. -/
theorem lift_basePointAdjoint_mem_weightSpace (ϑ : p.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) {χ : characterLattice p.torus}
    {X : Additive (lieKernel G (CommRingCat.of K))} (hX : X ∈ weightSpace p.inclusion χ) :
    Lie.targetMapLinear (p.basedRootDatumAutLift ϑ).asIso.hom _ (basePointAdjoint n X) ∈
      weightSpace p.inclusion (ϑ.val.weightEquiv (characterAut σ χ)) :=
  lift_mem_weightSpace p ϑ (hn.adjoint_mem_weightSpace hX)

/-- In a root line every vector is a multiple of a nonzero one. -/
theorem exists_smul_eq_of_mem_rootWeightSpace (j : p.rootIndex)
    {X Y : Additive (lieKernel G (CommRingCat.of K))}
    (hX : X ∈ weightSpace p.inclusion (p.rootDatum.root j)) (hX0 : X ≠ 0)
    (hY : Y ∈ weightSpace p.inclusion (p.rootDatum.root j)) : ∃ c : K, Y = c • X := by
  have hx0 : (⟨X, hX⟩ : weightSpace p.inclusion (p.rootDatum.root j)) ≠ 0 := by
    intro h
    exact hX0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hx0).1
    (finrank_pinnedRootWeightSpace p j) ⟨Y, hY⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Conjugating a torus point by another torus point does nothing. -/
theorem conj_torusPoint {T : Over (Spec (CommRingCat.of K))} (s h : T ⟶ p.torus.toGrp.X) :
    (s ≫ p.inclusion.hom.hom) * (h ≫ p.inclusion.hom.hom) * (s ≫ p.inclusion.hom.hom)⁻¹ =
      h ≫ p.inclusion.hom.hom := by
  rw [← MonObj.mul_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp, mul_inv_cancel_comm]

/-- Conjugating a torus point by `n s` and applying the lift of `ϑ` moves it by the two
torus automorphisms. -/
theorem lift_conj_mul_point (ϑ : p.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) (T : Over (Spec (CommRingCat.of K)))
    (s h : T ⟶ p.torus.toGrp.X) :
    ((G.constantPoint n T * (s ≫ p.inclusion.hom.hom)) * (h ≫ p.inclusion.hom.hom) *
        (G.constantPoint n T * (s ≫ p.inclusion.hom.hom))⁻¹) ≫
        (p.basedRootDatumAutLift ϑ).asIso.hom.hom.hom =
      (h ≫ (CommGroupScheme.groupHom σ.hom).hom.hom ≫
        (CommGroupScheme.groupHom (p.basedRootDatumAutTorusLift ϑ).asIso.hom).hom.hom) ≫
          p.inclusion.hom.hom := by
  have e : (G.constantPoint n T * (s ≫ p.inclusion.hom.hom)) * (h ≫ p.inclusion.hom.hom) *
      (G.constantPoint n T * (s ≫ p.inclusion.hom.hom))⁻¹ =
      G.constantPoint n T * ((s ≫ p.inclusion.hom.hom) * (h ≫ p.inclusion.hom.hom) *
        (s ≫ p.inclusion.hom.hom)⁻¹) * (G.constantPoint n T)⁻¹ := by
    group
  rw [e, conj_torusPoint, lift_conj_point p ϑ hn]

end Pinning

end Langlands.Endoscopy.Weighted.Facet

namespace Langlands.Endoscopy.Weighted.LeviCoordinates

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Facet

universe i x y

variable {K : Type*} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
  {D : BasedDatum.{i,x,y}} {R : Set D.I} {p : SplitPinning M}

/-- The automorphism of the root datum of a split pinning which is, in the
Levi coordinates, the lattice automorphism `w` permuting the roots of `R` by
`ι` compatibly with the coroots. -/
def transportAut (L : LeviCoordinates p D R) (w : D.X ≃ₗ[ℤ] D.X) (ι : R ≃ R)
    (hroot : ∀ a : R, w (D.datum.root a) = D.datum.root (ι a))
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (ι a)) =
      D.datum.toLinearMap χ (D.datum.coroot a)) : p.rootDatum.Aut :=
  autOfWeight p.rootDatum (L.conjugate w) (L.index.trans (ι.trans L.index.symm))
    (fun i => by
      rw [← L.root i, L.conjugate_apply, hroot, ← L.root]
      simp)
    (fun i x => by
      obtain ⟨χ, rfl⟩ := L.weight.surjective x
      rw [L.conjugate_apply, L.pairing, L.pairing]
      simpa using hcoroot (L.index i) χ)

theorem transportAut_weightEquiv (L : LeviCoordinates p D R)
    (w : D.X ≃ₗ[ℤ] D.X) (ι : R ≃ R)
    (hroot : ∀ a : R, w (D.datum.root a) = D.datum.root (ι a))
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (ι a)) =
      D.datum.toLinearMap χ (D.datum.coroot a)) :
    (L.transportAut w ι hroot hcoroot).weightEquiv = L.conjugate w :=
  autOfWeight_weightEquiv _ _ _ _ _

theorem index_transportAut (L : LeviCoordinates p D R)
    (w : D.X ≃ₗ[ℤ] D.X) (ι : R ≃ R)
    (hroot : ∀ a : R, w (D.datum.root a) = D.datum.root (ι a))
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (ι a)) =
      D.datum.toLinearMap χ (D.datum.coroot a)) (j : p.rootIndex) :
    L.index ((L.transportAut w ι hroot hcoroot).indexEquiv j) = ι (L.index j) := by
  change L.index (L.index.symm (ι (L.index j))) = _
  exact L.index.apply_symm_apply _

theorem transportAut_isOfFinOrder (L : LeviCoordinates p D R)
    {w : D.X ≃ₗ[ℤ] D.X} (ι : R ≃ R)
    (hroot : ∀ a : R, w (D.datum.root a) = D.datum.root (ι a))
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (ι a)) =
      D.datum.toLinearMap χ (D.datum.coroot a)) (hw : IsOfFinOrder w) :
    IsOfFinOrder (L.transportAut w ι hroot hcoroot) := by
  obtain ⟨n, hn, hwn⟩ := hw.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  apply RootPairing.Equiv.weightHom_injective p.rootDatum
  rw [map_pow, map_one]
  change (L.transportAut w ι hroot hcoroot).weightEquiv ^ n = 1
  rw [transportAut_weightEquiv, ← map_pow, hwn, map_one]

/-- A frame for a lattice automorphism `w` moving the roots of `R` by `ι` compatibly with
the coroots and of finite order: a based automorphism `ϑ` of finite order and a point `n`
normalizing the torus through `σ` such that `ϑ ∘ σ` acts on characters by `w`. -/
theorem exists_frame (L : LeviCoordinates p D R) {w : D.X ≃ₗ[ℤ] D.X} (ι : R ≃ R)
    (hroot : ∀ a : R, w (D.datum.root a) = D.datum.root (ι a))
    (hcoroot : ∀ (a : R) (χ : D.X), D.datum.toLinearMap (w χ) (D.datum.coroot (ι a)) =
      D.datum.toLinearMap χ (D.datum.coroot a)) (hw : IsOfFinOrder w) :
    ∃ (ϑ : p.basedRootDatumAut) (_ : IsOfFinOrder ϑ)
      (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ M.X) (σ : p.torus ≅ p.torus),
      IsNormalizingPoint p.inclusion n σ ∧
        ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = L.conjugate w χ := by
  set e := L.transportAut w ι hroot hcoroot
  refine ⟨p.basedRootDatumProjection e,
    p.basedRootDatumProjection.isOfFinOrder (L.transportAut_isOfFinOrder ι hroot hcoroot hw), ?_⟩
  obtain ⟨n, σ, hn, hσ⟩ := exists_isNormalizingPoint p _
    (inv_basedRootDatumProjection_mul_mem p e)
  refine ⟨n, σ, hn, fun χ => ?_⟩
  rw [hσ, ← L.transportAut_weightEquiv w ι hroot hcoroot]
  change (p.basedRootDatumProjection e).val.weightEquiv
      (((p.basedRootDatumProjection e).val⁻¹ * e).weightEquiv χ) = e.weightEquiv χ
  rw [← RootPairing.Equiv.weightHom_apply, ← RootPairing.Equiv.weightHom_apply,
    ← RootPairing.Equiv.weightHom_apply, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]

end Langlands.Endoscopy.Weighted.LeviCoordinates

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance splitAutomorphismAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance splitAutomorphismRootsFinite : Fintype R := Fintype.ofFinite R

namespace SplitChart

variable (S : SplitChart R k)

/-- The action of an automorphism on the geometric Lie algebra after the adjoint action of
a point, computed on the base change. -/
theorem autLie_adjoint (α : CategoryTheory.Aut (extG S.G))
    (g : Lie.AffinePoints (extG S.G) kbar) (Y : Additive (lieKernel S.G kbar)) :
    S.autLie α (adjoint S.G kbar (Lie.affineBaseChangeEquiv k kbar S.G kbar g) Y) =
      Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar
        (Lie.targetMapLinear α.asIso.hom kbar (adjoint (extG S.G) kbar g
          ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm Y))) := by
  rw [← (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).apply_symm_apply Y,
    ← Lie.kernelBaseChangeLinearEquiv_adjoint]
  simp only [SplitChart.autLie, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]

/-- The torus clause of a realization for the point `n s`, when `ϑ ∘ σ` acts on characters
by the weight of the transport. -/
theorem realizes_torus_of_frame (t : Transport R k) (τ : TameOperator k)
    (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of kbar))) ⟶ (extG S.G).X}
    {σ : S.p.toSplitPinning.torus ≅ S.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint S.p.toSplitPinning.inclusion n σ)
    (hE : ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = S.L.conjugate (t.weight τ) χ)
    (s h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift ϑ)
          (Lie.affineBaseChangeEquiv k kbar S.G kbar
              (CameralValues.basePointAt n kbar * (s ≫ S.p.toSplitPinning.inclusion.hom.hom)) *
            S.point h *
            (Lie.affineBaseChangeEquiv k kbar S.G kbar
              (CameralValues.basePointAt n kbar * (s ≫ S.p.toSplitPinning.inclusion.hom.hom)))⁻¹) =
        S.point h' ∧
      ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
        Lie.characterValue (S.L.weight (t.weight τ χ)) h' := by
  refine ⟨h ≫ (CommGroupScheme.groupHom σ.hom).hom.hom ≫
    (CommGroupScheme.groupHom
      (S.p.toSplitPinning.basedRootDatumAutTorusLift ϑ).asIso.hom).hom.hom, ?_, fun χ => ?_⟩
  · simp only [SplitChart.autPoints, SplitChart.point, ← map_mul, ← map_inv,
      MulEquiv.symm_apply_apply]
    rw [lift_conj_mul_point S.p.toSplitPinning ϑ hn]
  · rw [← S.L.conjugate_apply, ← hE, characterValue_lift_conj]

set_option maxHeartbeats 1000000 in
/-- The Lie clause of a realization for the point `n s`: it suffices that the toral part
is moved through `ϑ ∘ σ` by the weight of the transport and that each root vector is
carried to the transported root vector times the residue and the inertia multiplier. -/
theorem realizes_lie_of_frame (t : Transport R k) (v : ToralPoint D ℚ) (τ : TameOperator k)
    (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of kbar))) ⟶ (extG S.G).X}
    {σ : S.p.toSplitPinning.torus ≅ S.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint S.p.toSplitPinning.inclusion n σ)
    (hE : ∀ χ, ϑ.val.weightEquiv (characterAut σ χ) = S.L.conjugate (t.weight τ) χ)
    (s : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar)
    (hroots : ∀ a : R,
      Lie.targetMapLinear (S.p.toSplitPinning.basedRootDatumAutLift ϑ).asIso.hom kbar
        (adjoint (extG S.G) kbar
          (CameralValues.basePointAt n kbar * (s ≫ S.p.toSplitPinning.inclusion.hom.hom))
          (S.raw a)) =
        ((t.residue τ a : kbar) * τ.multiplier (-v (D.datum.root a))) • S.raw (t.index τ a))
    (z : Residues R k) :
    S.autLie (S.p.toSplitPinning.basedRootDatumAutLift ϑ)
        (adjoint S.G kbar (Lie.affineBaseChangeEquiv k kbar S.G kbar
          (CameralValues.basePointAt n kbar * (s ≫ S.p.toSplitPinning.inclusion.hom.hom)))
          (S.expand z)) =
      S.expand (t.act v τ z) := by
  obtain ⟨X, z₂⟩ := z
  obtain ⟨ξ, hξ, hX⟩ := S.toral X
  obtain ⟨ξ', hξ', hX'⟩ := S.toral (X.comp (t.weight τ).symm.toLinearMap)
  have hsplit (Y : ToralPoint D kbar) (y : R → kbar) :
      S.expand (Y, y) = S.expand (Y, 0) + S.expand (0, y) := by
    rw [← map_add]
    simp
  have hy : ∀ χ, S.L.coordinates (X.comp (t.weight τ).symm.toLinearMap)
      (toralLinear kbar (S.L.conjugate (t.weight τ) χ)) =
        S.L.coordinates X (toralLinear kbar χ) := by
    intro χ
    obtain ⟨ψ, rfl⟩ := S.L.weight.surjective χ
    rw [S.L.conjugate_apply, LeviCoordinates.coordinates_apply,
      LeviCoordinates.coordinates_apply]
    simp
  have hξξ' := isToralTangent_injective S.p.toSplitPinning
    (isToralTangent_lift_conj S.p.toSplitPinning ϑ σ _ hE hξ hy) hξ'
  have h1 : (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (X, z₂)) =
      toralVector S.p.toSplitPinning ξ + ∑ a, z₂ a • S.raw a := by
    rw [hsplit, hX, S.roots]
    simp only [map_add, map_sum, map_smul, LinearEquiv.symm_apply_apply]
  have h2 : S.expand (t.act v τ (X, z₂)) =
      Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar (toralVector S.p.toSplitPinning ξ' +
      ∑ a, (z₂ a * ((t.residue τ a : kbar) * τ.multiplier (-v (D.datum.root a)))) •
        S.raw (t.index τ a)) := by
    change S.expand (X.comp (t.weight τ).symm.toLinearMap, _) = _
    rw [hsplit, hX', S.roots]
    simp only [map_add, map_sum]
    congr 1
    refine (Fintype.sum_equiv (t.index τ) _ _ fun a => ?_).symm
    simp only [Equiv.symm_apply_apply, map_smul]
    congr 1
    ring
  rw [autLie_adjoint, h1, h2]
  simp only [map_add, map_sum]
  rw [lift_adjoint_toralVector S.p.toSplitPinning ϑ hn s ξ, hξξ']
  congr 2
  funext a
  rw [map_smul, map_smul, hroots a, smul_smul]

end SplitChart

end Langlands.Endoscopy.Weighted.Facet
