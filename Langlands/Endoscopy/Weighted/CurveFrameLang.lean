import Langlands.Endoscopy.Weighted.CurveFrameLoops
import Langlands.Endoscopy.Weighted.CurveCentralizerQuotient
import Langlands.Endoscopy.Weighted.DiscIntegralLang

/-! # Integral Lang and the Picard quotient on a curve with connected model -/

noncomputable section
universe u t
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Endoscopy.Weighted
namespace CyclicDisc

theorem tensor_lang (k K : Type u) [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
    (G : GroupScheme (Spec (.of (PowerSeries (CommRingCat.of K)))))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    (a : (Loop.loop G).obj (tensor k K (AlgebraicClosure k)))
    (ha : a ∈ Loop.integral G (tensor k K (AlgebraicClosure k))) :
    ∃ b ∈ Loop.integral G (tensor k K (AlgebraicClosure k)),
      a * (Loop.loop G).map (tensorFrob k K (AlgebraicClosure k)) b = b := by
  let j : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let : Algebra K (AlgebraicClosure k) := j.toRingHom.toAlgebra
  let : IsScalarTower k K (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq fun x =>
    (j.commutes x).symm
  have : Algebra.IsAlgebraic K (AlgebraicClosure k) := Algebra.IsAlgebraic.tower_top (K := k) K
  have : ConnectedSpace (origin K G).X.left := DynamicBaseSmoothConnected.connectedSpace_baseChange
    (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))))
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := k) (M := K)).ne'
  exact integral_lang k K (AlgebraicClosure k) hn G (residue_lang K (AlgebraicClosure k) G) a ha

end CyclicDisc
namespace CurveFrame
open FrameDiagram LangSubgroup LangSubgroup.OrbitFamily

variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (δ : ∀ x : Places X, Coordinate X x.val)

/-- The geometric integral image on a puncture of the family curve. -/
abbrev discImage (H : GroupScheme X.left) (x : Places X) :=
  ((frames X δ).restrictAt (familyGroup X H (GeometricPicard.test k)) x).range

theorem scalar_lang (H : GroupScheme X.left) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [GeometricallyConnected H.X.hom] (x : Places X)
    (a : (frames X δ).puncture x ⟶ (familyGroup X H (FamilyDisc.test (coeffs k))).X)
    (ha : a ∈ discImage X δ H x) :
    ∃ b ∈ discImage X δ H x, a * Change.scalar H ((frobChange X δ).puncture x) b = b := by
  let := scalars X x.val
  have := place_finite X x
  have : Finite (X.left.residueField x.val) := Module.finite_of_finite k
  have : Smooth (discGroup X δ x H).X.hom :=
    DynamicBaseSmoothConnected.smooth_baseChange (coordMap X δ x)
  have : IsAffineHom (discGroup X δ x H).X.hom :=
    DynamicBaseSmoothConnected.isAffineHom_baseChange (coordMap X δ x)
  have : GeometricallyConnected (discGroup X δ x H).X.hom :=
    MorphismProperty.pullback_snd (P := @GeometricallyConnected) H.X.hom (coordMap X δ x) ‹_›
  obtain ⟨y,hy,he⟩ := CyclicDisc.tensor_lang k (X.left.residueField x.val) (discGroup X δ x H)
    (loops X δ x H a) ((loops_integral X δ x H a).mpr ha)
  refine ⟨(loops X δ x H).symm y,?_,?_⟩
  · apply (loops_integral X δ x H _).mp
    rw [MulEquiv.apply_symm_apply]
    exact hy
  · apply (loops X δ x H).injective
    rw [map_mul]
    unfold frobChange
    rw [loops_change,MulEquiv.apply_symm_apply]
    exact he

variable {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {R : OrbitFamily S J I} {H : CommGroupScheme X.left}
  [Smooth H.X.hom] [IsAffineHom H.X.hom] [GeometricallyConnected H.X.hom]
  (E : R.FrameCoordinates (frames X δ) (familyGroup X H.toGrp (GeometricPicard.test k)))

theorem level_lang (x : Places X) (a : J x) (ha : a ∈ E.level x) :
    ∃ b ∈ E.level x, a * E.localAction (frobChange X δ) x b = b := by
  obtain ⟨b,hb,he⟩ := scalar_lang X δ H.toGrp x (E.localEquiv x a) ha
  refine ⟨(E.localEquiv x).symm b,?_,?_⟩
  · change E.localEquiv x ((E.localEquiv x).symm b) ∈ discImage X δ H.toGrp x
    rw [MulEquiv.apply_symm_apply]
    exact hb
  · apply (E.localEquiv x).injective
    rw [map_mul,MulEquiv.apply_symm_apply]
    change E.localEquiv x a * E.localEquiv x ((E.localEquiv x).symm
      (Change.scalar H.toGrp ((frobChange X δ).puncture x)
        (E.localEquiv x ((E.localEquiv x).symm b)))) = b
    rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    exact he

private local instance geomSmooth : Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom :=
  DynamicBaseSmoothConnected.smooth_baseChange (family X (GeometricPicard.test k)).hom

private local instance geomAffine : IsAffineHom (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom :=
  DynamicBaseSmoothConnected.isAffineHom_baseChange (family X (GeometricPicard.test k)).hom

attribute [local instance] UnframedPicardRepresentation.smooth

/-- A geometric Picard quotient from a smooth affine model with geometrically connected fibres. -/
def connectedQuotient (Z : Subgroup R.center) (hz : principal X δ E ≤ Z)
    (hf : Z ⊔ (MonoidHom.id R.center / E.action (frobChange X δ)).ker = ⊤)
    (Q : UnframedPicardRepresentation X H)
    (ht : IsTorus ((baseChange (generic X).hom).obj
      (familyGroup X H.toGrp (GeometricPicard.test k)))) :
    GeometricQuotient (localFrobenius X δ E Z hz hf (level_lang X δ E)) k Q.group :=
  quotient X δ E Z hz hf (level_lang X δ E) Q ht

end CurveFrame
end Langlands.Endoscopy.Weighted
