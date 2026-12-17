import Langlands.GroupScheme.Loop.PositiveInterpolation
import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.GroupScheme.RelativeIdentityComponent.OpenGeometry
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting
import Langlands.CommutativeAlgebra.DiscInterpolationProof

/-! # Connecting positive loops through the closed fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

namespace Interpolation

variable {R : Type u} [CommRing R] (G : GroupScheme (Spec (CommRingCat.of R)))
    [IsAffine G.X.left]

def coordinates (x : rationalPoints G) : AffineCoordinateRing R G.X →ₐ[R] R :=
  (affineSchemePointEquiv R G.X R (Over.homMk x.left (by
    exact x.w.trans (Spec.map_id _).symm))).toAlgHom

theorem coordinates_spec (x : rationalPoints G) :
    Spec.map (CommRingCat.ofHom (coordinates G x).toRingHom) = x.left ≫ G.X.left.isoSpec.hom :=
  affineSchemePointEquiv_spec R R (X := G.X) _

variable (K : Type u) [Field K] [Algebra R K]

abbrev fibre := (baseChange (Spec.algebraMap R K)).obj G

variable [IsAffine (fibre G K).X.left]

def restriction : AffineCoordinateRing R G.X →+* AffineCoordinateRing K (fibre G K).X :=
  (Spec.preimage ((fibre G K).X.left.isoSpec.inv ≫ pullback.fst G.X.hom (Spec.algebraMap R K) ≫
    G.X.left.isoSpec.hom)).hom

lemma restriction_scalar (r : R) :
    restriction G K (algebraMap R (AffineCoordinateRing R G.X) r) =
      algebraMap K (AffineCoordinateRing K (fibre G K).X) (algebraMap R K r) := by
  have e : CommRingCat.ofHom (algebraMap R (AffineCoordinateRing R G.X)) ≫
      CommRingCat.ofHom (restriction G K) =
      CommRingCat.ofHom (algebraMap R K) ≫ CommRingCat.ofHom (algebraMap K (AffineCoordinateRing K (fibre G K).X)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    change Spec.map (Spec.preimage _) ≫ Spec.algebraMap R (AffineCoordinateRing R G.X) =
      Spec.algebraMap K (AffineCoordinateRing K (fibre G K).X) ≫ Spec.algebraMap R K
    erw [Spec.map_preimage, affineCoordinateSpecMap, affineCoordinateSpecMap, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, pullback.condition, Category.assoc]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) r

lemma restriction_point (x : rationalPoints G) (s : AffineCoordinateRing R G.X) :
    coordinates (fibre G K) (baseChangeSectionHom (Spec.algebraMap R K) G x) (restriction G K s) =
      algebraMap R K (coordinates G x s) := by
  have e : CommRingCat.ofHom (restriction G K) ≫
      CommRingCat.ofHom (coordinates (fibre G K) (baseChangeSectionHom (Spec.algebraMap R K) G x)).toRingHom =
      CommRingCat.ofHom (coordinates G x).toRingHom ≫ CommRingCat.ofHom (algebraMap R K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, coordinates_spec, coordinates_spec]
    change _ ≫ Spec.map (Spec.preimage _) = Spec.algebraMap R K ≫ _
    erw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.X.left.isoSpec.hom)
      (baseChangeSectionHom_fst (Spec.algebraMap R K) G x)).trans (Category.assoc _ _ _))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

section Positive

variable {k : Type u} [Field k]
  (H : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) [IsAffine H.X.left]

local notation "A₀" => CommAlgCat.of (CommRingCat.of k) k

def positivePoint {B : Type u} [CommRing B] [Algebra k B]
    (f : AffineCoordinateRing (PowerSeries k) H.X →ₐ[PowerSeries k] PowerSeries B) :
    (positive (k := CommRingCat.of k) H).obj (CommAlgCat.of k B) :=
  (affineSchemePointEquiv (PowerSeries k) H.X (PowerSeries B)).symm
    (AlgPoint.algHomEquiv.symm f)

lemma positivePoint_map {B : Type u} [CommRing B] [Algebra k B]
    (f : AffineCoordinateRing (PowerSeries k) H.X →ₐ[PowerSeries k] PowerSeries B)
    (p : B →ₐ[k] k) (x : rationalPoints H)
    (h : ∀ s, PowerSeries.map p.toRingHom (f s) = coordinates H x s) :
    (positive (k := CommRingCat.of k) H).map (CommAlgCat.ofHom p) (positivePoint H f) =
      sectionPositive H x := by
  have e : CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom (PowerSeries.map p.toRingHom) =
      CommRingCat.ofHom (coordinates H x).toRingHom := by
    apply CommRingCat.hom_ext
    exact RingHom.ext h
  let z := (affineSchemePointEquiv (PowerSeries k) H.X (PowerSeries B)).symm
    (AlgPoint.algHomEquiv.symm f)
  have ez : Spec.map (CommRingCat.ofHom f.toRingHom) = z.left ≫ H.X.left.isoSpec.hom := by
    have ht := affineSchemePointEquiv_spec (PowerSeries k) (PowerSeries B) (X := H.X) z
    rw [show affineSchemePointEquiv (PowerSeries k) H.X (PowerSeries B) z =
      AlgPoint.algHomEquiv.symm f from Equiv.apply_symm_apply _ _] at ht
    exact ht
  have hs := congrArg Spec.map e
  rw [Spec.map_comp, ez, coordinates_spec] at hs
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (PowerSeries.map p.toRingHom)) ≫ z.left = 𝟙 _ ≫ x.left
  erw [Category.id_comp]
  exact (cancel_mono H.X.left.isoSpec.hom).mp ((Category.assoc _ _ _).trans hs)

end Positive

end Interpolation

open Interpolation

set_option maxHeartbeats 900000 in
theorem positiveInterpolation : PositiveInterpolationStatement.{u} := by
  intro K _ G _ _
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  intro hc
  dsimp only
  intro x y
  obtain ⟨a, rfl⟩ := (sectionPositive G).surjective x
  obtain ⟨d, rfl⟩ := (sectionPositive G).surjective y
  let Y := fibre G K
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom Y.X.hom := by
    change IsAffineHom (pullback.snd G.X.hom (Spec.algebraMap (PowerSeries K) K))
    infer_instance
  have : IsAffine Y.X.left := isAffine_of_isAffineHom Y.X.hom
  have : Smooth Y.X.hom := by
    change Smooth (pullback.snd G.X.hom (Spec.algebraMap (PowerSeries K) K))
    infer_instance
  have : IsIntegral Y.X.left :=
    P2MW.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral.S17A0.isIntegral_of_smooth_of_connectedSpace Y.X.hom
  let T := AffineCoordinateRing K Y.X
  have : IsDomain T := inferInstanceAs (IsDomain Γ(Y.X.left, ⊤))
  have : Algebra.Smooth K T := smooth_affineCoordinateRing K Y.X
  have : Algebra.Smooth (PowerSeries K) (AffineCoordinateRing (PowerSeries K) G.X) :=
    smooth_affineCoordinateRing (PowerSeries K) G.X
  let B := Polynomial T
  have hft : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let v := fun g => coordinates Y (baseChangeSectionHom (Spec.algebraMap (PowerSeries K) K) G g)
  let p : B →ₐ[K] K := Polynomial.aevalTower (v a) 0
  let q : B →ₐ[K] K := Polynomial.aevalTower (v d) 1
  let z : AffineCoordinateRing (PowerSeries K) G.X →+* B := Polynomial.C.comp (restriction G K)
  have hz : ∀ r, z (algebraMap (PowerSeries K) _ r) =
      algebraMap K B (PowerSeries.constantCoeff r) := by
    intro r
    unfold z
    rw [RingHom.comp_apply, restriction_scalar]
    rfl
  have hp : ∀ s, p (z s) = PowerSeries.constantCoeff (coordinates G a s) := by
    intro s
    exact (Polynomial.aevalTower_C _ _ _).trans (restriction_point G K a s)
  have hq : ∀ s, q (z s) = PowerSeries.constantCoeff (coordinates G d s) := by
    intro s
    exact (Polynomial.aevalTower_C _ _ _).trans (restriction_point G K d s)
  obtain ⟨f, _, ha, hd⟩ := CommutativeAlgebra.discInterpolation.2 p q Polynomial.X
    (Polynomial.aevalTower_X _ _) (Polynomial.aevalTower_X _ _)
    (coordinates G a) (coordinates G d) z hz hp hq
  exact ⟨CommAlgCat.of K B, hft, inferInstanceAs (IsDomain B),
    CommAlgCat.ofHom p, CommAlgCat.ofHom q, positivePoint G f,
    positivePoint_map G f p a ha, positivePoint_map G f q d hd⟩

end Langlands.GroupScheme.Loop
