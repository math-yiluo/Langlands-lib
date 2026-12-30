import Langlands.Geometry.Building.UnramifiedDepth.Finite.LieGalois
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LieCoefficientIso
import Langlands.Geometry.Building.UnramifiedDepth.Finite.ScalarExtensionMaps
import Langlands.Geometry.Building.TameDescent.UpperGroupComparison
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # The semilinear group and Lie maps on a tower of scalar extensions -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 2400

namespace Langlands.Endoscopy.Weighted.Facet.GaloisTransport

attribute [local instance high] GenericLie.baseChange_isAffineHom

open private relativeLieExtend_projection genericLieCoefficientAction_projection from
  Langlands.Geometry.Building.UnramifiedDepth.Finite.LieGalois

section Self

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  (A : Type u) [CommRing A] [Algebra A K]

local notation "V" => baseChanged F K G

/-- Projection through the untwisted scalar extension to the original Lie kernel. -/
private abbrev project := Lie.kernelBaseChangeLinearEquiv F K G K

variable [a : Algebra K K] [t : @IsScalarTower F K K inferInstance a.toSMul inferInstance]
  (e : K ≃ₐ[F] K) (he : ∀ x, algebraMap K K x = e x)

include he in
private theorem self_lie (X : GenericLie A V) :
    relativeLieExtend F K K G A A X = genericLieCoefficientAction G e X := by
  apply (GenericLie.equiv A V).injective
  apply (project G).injective
  refine (relativeLieExtend_projection F K K G A A X).trans ?_
  rw [genericLieCoefficientAction_projection]
  refine congrArg (fun f : K →ₐ[F] K => lieKernelMapLinear G f
    (project G (GenericLie.equiv A V X))) ?_
  exact AlgHom.ext he

include he in
omit [IsAffineHom G.X.hom] in
private theorem self_point (p : rationalPoints V) :
    relativeRationalExtend F K K G p = rationalConjugate F K G e p := by
  have h : baseMap K K = galoisBaseMap F K e :=
    congrArg (fun f : K →+* K => Spec.map (CommRingCat.ofHom f)) (RingHom.ext he)
  apply (baseChangeCoeffEquiv F K G).injective
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, baseChangeCoeffEquiv_left, relativeRationalExtend_fst,
    rationalConjugate_fst, h]

end Self

section Square

variable {K : Type u} [Field K] [Algebra K K]
  {M N : GroupScheme (Spec (CommRingCat.of K))}
  (f : M ⟶ N) (g : baseChanged K K M ⟶ M) (h : baseChanged K K N ⟶ N)
  (hs : g ≫ f = (GroupScheme.baseChange (baseMap K K)).map f ≫ h)

omit [Algebra K K] in
private theorem map_injective (i : M ≅ N) : Function.Injective (rationalPoints.map i.hom) :=
  (isoPointsEquiv i (Over.mk (𝟙 (Spec (CommRingCat.of K))))).injective

include hs in
private theorem point_square (z : rationalPoints M) :
    rationalPoints.map f (rationalPoints.map g (rationalExtend K K M z)) =
      rationalPoints.map h (rationalExtend K K N (rationalPoints.map f z)) := by
  rw [← rationalPoints.map_comp_apply, hs, rationalPoints.map_comp_apply, rationalExtend_map K K f]

include hs in
private theorem lie_square [IsAffineHom M.X.hom] [IsAffineHom N.X.hom]
    (A : Type u) [CommRing A] [Algebra A K] (Z : GenericLie A M) :
    GenericLie.map A f (GenericLie.map A g (GenericLie.baseChangeMap A A K M Z)) =
      GenericLie.map A h (GenericLie.baseChangeMap A A K N (GenericLie.map A f Z)) := by
  rw [← GenericLie.map_comp, hs, GenericLie.map_comp, GenericLie.baseChangeMap_target A A f]

private theorem exists_square [IsAffineHom N.X.hom]
    [IsAffineHom M.X.hom] (A : Type u) [CommRing A] [Algebra A K]
    (i : M ≅ N) (j : baseChanged K K N ≅ N)
    (p : rationalPoints N → rationalPoints N) (d : GenericLie A N → GenericLie A N)
    (hp : ∀ z, rationalPoints.map j.hom (rationalExtend K K N z) = p z)
    (hd : ∀ Z, GenericLie.map A j.hom (GenericLie.baseChangeMap A A K N Z) = d Z) :
    ∃ g : baseChanged K K M ≅ M,
      (∀ z, rationalPoints.map i.hom (scalarExtensionPointMap g z) =
        p (rationalPoints.map i.hom z)) ∧
      ∀ Z : GenericLie A M,
        GenericLie.map A i.hom (scalarExtensionLieMap g A A Z) =
          d (GenericLie.map A i.hom Z) := by
  let g := (GroupScheme.baseChange (baseMap K K)).mapIso i ≪≫ j ≪≫ i.symm
  have hg : g.hom ≫ i.hom = (GroupScheme.baseChange (baseMap K K)).map i.hom ≫
      j.hom := by
    simp only [g, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  refine ⟨g, fun z => ?_, fun Z => ?_⟩
  · unfold scalarExtensionPointMap
    rw [MonoidHom.comp_apply]
    exact (point_square i.hom g.hom j.hom hg z).trans (hp _)
  · rw [scalarExtensionLieMap_apply]
    exact (lie_square i.hom g.hom j.hom hg A Z).trans (hd _)

end Square

section Change

variable {F l K : Type u} [Field F] [Field l] [Field K]
  [Algebra F l] [Algebra l K] [Algebra F K] [IsScalarTower F l K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  (R A : Type u) [CommRing R] [Algebra R l] [CommRing A] [Algebra A K]

local notation "H" => baseChanged F l G
local notation "U" => baseChanged l K (baseChanged F l G)
local notation "V" => baseChanged F K G
local notation "T" => towerBaseChangeIso F l K G

/-- Conjugation by an automorphism over `F` extending an automorphism of `l`
normalizes the subgroup of automorphisms over `l`. -/
private theorem normalizes (σ : l ≃ₐ[F] l) (e : K ≃ₐ[F] K)
    (he : ∀ x, algebraMap l K (σ x) = e (algebraMap l K x)) (δ : K ≃ₐ[l] K) :
    ∃ δ' : K ≃ₐ[l] K, e * δ.restrictScalars F = δ'.restrictScalars F * e := by
  let f := e * δ.restrictScalars F * e⁻¹
  have hf (x : l) : f (algebraMap l K x) = algebraMap l K x := by
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [he]
    change e (δ (e.symm (e (algebraMap l K y)))) = _
    rw [e.symm_apply_apply, δ.commutes]
  refine ⟨{ f.toRingEquiv with commutes' := hf }, ?_⟩
  change e * δ.restrictScalars F = f * e
  exact (inv_mul_cancel_right _ _).symm


omit [CommRing R] [Algebra R l] in
private theorem lie_restriction (σ : l ≃ₐ[F] l) (e : K ≃ₐ[F] K)
    (hσ : ∀ x, algebraMap l K (σ x) = e (algebraMap l K x))
    (D : GenericLie A U → GenericLie A U)
    (hD : ∀ Z, GenericLie.map A (T).hom (D Z) =
      genericLieCoefficientAction G e (GenericLie.map A (T).hom Z)) (X : GenericLie R H) :
    D (GenericLie.baseChangeMap R A K H X) =
      GenericLie.baseChangeMap R A K H (genericLieCoefficientAction G σ X) := by
  exact (GenericLie.map_bijective_of_iso (A := A) T).injective <|
    (hD _).trans <| (congrArg (genericLieCoefficientAction G e)
      (relativeLieExtend_apply F l K G R A X).symm).trans <|
    (relativeLieExtend_coefficientAction F l K G R A σ e hσ X).symm.trans
      (relativeLieExtend_apply F l K G R A _)

omit [IsAffineHom G.X.hom] in
private theorem point_restriction (σ : l ≃ₐ[F] l) (e : K ≃ₐ[F] K)
    (hσ : ∀ x, algebraMap l K (σ x) = e (algebraMap l K x))
    (θ : rationalPoints U →* rationalPoints U)
    (hθ : ∀ z, rationalPoints.map (T).hom (θ z) =
      rationalConjugate F K G e (rationalPoints.map (T).hom z)) :
    ∃ τ : (K ≃ₐ[l] K) → (K ≃ₐ[l] K),
      (∀ δ z, θ (rationalConjugate l K H δ z) = rationalConjugate l K H (τ δ) (θ z)) ∧
      (∀ q, θ (rationalExtend l K H q) = rationalExtend l K H (rationalConjugate F l G σ q)) := by
  have hinj : Function.Injective (rationalPoints.map (T).hom) :=
    map_injective T
  choose τ hτ using normalizes σ e hσ
  refine ⟨τ, ?_, ?_⟩
  · intro δ z
    apply hinj
    rw [hθ, towerBaseChangeIso_conjugate, towerBaseChangeIso_conjugate,
      hθ, ← rationalConjugate_mul, ← rationalConjugate_mul, hτ]
  · intro q
    apply hinj
    rw [hθ, towerBaseChangeIso_map_extend, towerBaseChangeIso_map_extend,
      relativeRationalExtend_conjugate_of_commutes F l K G σ e hσ]

variable [a : Algebra K K] [t : @IsScalarTower F K K inferInstance a.toSMul inferInstance]

private theorem exists_transport {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] (i : M ≅ V) (e : K ≃ₐ[F] K) (he : ∀ x, algebraMap K K x = e x) :
    ∃ g : baseChanged K K M ≅ M,
      (∀ z, rationalPoints.map i.hom (scalarExtensionPointMap g z) =
        rationalConjugate F K G e (rationalPoints.map i.hom z)) ∧
      ∀ Z : GenericLie A M,
        GenericLie.map A i.hom (scalarExtensionLieMap g A A Z) =
          genericLieCoefficientAction G e (GenericLie.map A i.hom Z) := by
  exact exists_square A i (towerBaseChangeIso F K K G) (rationalConjugate F K G e)
    (genericLieCoefficientAction G e)
    (fun z => (towerBaseChangeIso_map_extend F K K G z).trans (self_point G e he _))
    (fun Z => (relativeLieExtend_apply F K K G A A Z).symm.trans (self_lie G A e he _))

omit [CommRing R] [Algebra R l] in
/-- Extend through the coefficient automorphism, using the direct presentation
`G_K` for the descent isomorphism, then return to `(G_l)_K`. -/
theorem exists_upper_iso (σ : l ≃ₐ[F] l) (e : K ≃ₐ[F] K)
    (hσ : ∀ x, algebraMap l K (σ x) = e (algebraMap l K x))
    (he : ∀ x, algebraMap K K x = e x) :
    ∃ (g : baseChanged K K U ≅ U) (τ : (K ≃ₐ[l] K) → (K ≃ₐ[l] K)),
      let θ := scalarExtensionPointMap g
      (∀ δ z, θ (rationalConjugate l K H δ z) = rationalConjugate l K H (τ δ) (θ z)) ∧
      (∀ q, θ (rationalExtend l K H q) = rationalExtend l K H (rationalConjugate F l G σ q)) ∧
      ∀ X : GenericLie R H, scalarExtensionLieMap g A A (GenericLie.baseChangeMap R A K H X) =
        GenericLie.baseChangeMap R A K H (genericLieCoefficientAction G σ X) := by
  obtain ⟨g, hθ, hD⟩ := exists_transport G A T e he
  obtain ⟨τ, ht, hp⟩ := point_restriction G σ e hσ (scalarExtensionPointMap g) hθ
  exact ⟨g, τ, ht, hp, lie_restriction G R A σ e hσ (scalarExtensionLieMap g A A) hD⟩

end Change

end Langlands.Endoscopy.Weighted.Facet.GaloisTransport
