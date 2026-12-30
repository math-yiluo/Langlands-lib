import Langlands.Stabilization.Singular.ZLiftFibre
import Langlands.Stabilization.Singular.ZCharacterAverage

/-! # Contribution of a rational fibre of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open scoped CategoryTheory.MonObj CompactlySupported
namespace Langlands.Stabilization.Singular
open Global GroupScheme Elliptic Geometric.Descent
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
universe u

/-- A system of representatives over the *point* `y` and in the given
geometric class upstairs, indexed by the distinct rational classes. -/
def ExactZLifts {F : Type u} [Field F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    (p : H ⟶ G) (x : rationalPoints H) (y : rationalPoints G)
    (r : ZLiftFibre p x y → rationalPoints H) : Prop :=
  ∀ c, ConjClasses.mk (r c) = c.val ∧ rationalPoints.map p (r c) = y ∧
    IsConj (TwistedElliptic.geometricPoint x) (TwistedElliptic.geometricPoint (r c))

/-- The stable component normalization on the fibre gives the rational
component normalization at any reference lift. For an average representing
a pullback, the latter integral can be computed on the lower group. -/
def ZOrbitalFibreStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (Z : CommGroupScheme (Spec (CommRingCat.of F)))
    (H G : GroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ H) (p : H ⟶ G)
    (h : IsZExtension i p),
    letI : IsAffineHom H.X.hom := h.source_reductive.isAffineHom
    letI : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    letI : IsAffineHom G.X.hom := h.target_reductive.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let π := (AdelicGroupPoints.map F H G p).toMonoidHom
    let K := π.ker
    let δ := extendSection F H (Adeles F)
    ∀ (x a : rationalPoints H), SemisimplePoint.IsSemisimple x → SemisimplePoint.IsSemisimple a →
      let y := rationalPoints.map p a
      StableConjugate h.target_reductive (rationalPoints.map p x) y →
      let L := ZLiftFibre p x y
      let A := RationalComponents h.target_reductive y
      let B := StableComponents h.target_reductive y
      let b := extendSection F G (Adeles F) y
      let I := Subgroup.centralizer ({δ a} : Set (AdelicGroupPoints F H))
      let J : Subgroup (AdelicGroupPoints F G) :=
        (affinePointsTarget _ (neutralι h.target_reductive y) (CommAlgCat.of F (Adeles F))).range
      Finite L ∧ Nonempty L ∧ (∃ r, ExactZLifts p x y r) ∧
      ∀ r, ExactZLifts p x y r →
        (∀ c, I = Subgroup.centralizer ({δ (r c)} : Set (AdelicGroupPoints F H))) ∧
        ∀ (hr : ∀ c, I ≤ Subgroup.centralizer ({δ (r c)} : Set (AdelicGroupPoints F H)))
          [MeasurableSpace (AdelicGroupPoints F H)] [BorelSpace (AdelicGroupPoints F H)]
          [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
          (dz : Measure K) [dz.IsHaarMeasure] [dz.IsMulRightInvariant]
          (νH : Measure (LeftQuotient I)),
          let S := fun f : AdelicGroupPoints F H → ℂ =>
            ∑ᶠ c : L, (Nat.card B : ℂ)⁻¹ * ∫ t, Local.conjugationOrbit (δ (r c)) (hr c) f t ∂νH
          (∀ χ : K →* Circle, Continuous χ → (∀ w : K, w.val ∈ Set.range δ → χ w = 1) →
            ∀ f : C_c(AdelicGroupPoints F H, ℂ),
              let g := CentralLift.project dz χ⁻¹ f
              S g = (Nat.card A : ℂ)⁻¹ *
                ∫ t, Local.conjugationOrbit (δ a) (H := I) le_rfl g t ∂νH) ∧
          ∃ (hJ : J ≤ Subgroup.centralizer ({b} : Set (AdelicGroupPoints F G)))
            (q : OpenProjection I J), q.hom = π ∧
            ∀ [MeasurableSpace (AdelicGroupPoints F G)] [BorelSpace (AdelicGroupPoints F G)]
              [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
              (dh : Measure (AdelicGroupPoints F H)) [dh.IsHaarMeasure]
              (di : Measure I) [di.IsHaarMeasure] [di.IsMulRightInvariant]
              (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure]
              (dj : Measure J) [dj.IsHaarMeasure] [dj.IsMulRightInvariant]
              (ν : Measure (LeftQuotient J)),
              q.SameKernel dh di dg dj → IsCompatible I dh di νH → IsCompatible J dg dj ν →
              ∀ g : C_c(AdelicGroupPoints F G, ℂ),
                (∃ f : C_c(AdelicGroupPoints F H, ℂ), CentralLift.project dz 1 f = g ∘ π) ∧
                ∀ f : C_c(AdelicGroupPoints F H, ℂ), CentralLift.project dz 1 f = g ∘ π →
                  S (CentralLift.project dz 1 f) = (Nat.card A : ℂ)⁻¹ *
                    ∫ t, Local.conjugationOrbit b hJ g t ∂ν

end Langlands.Stabilization.Singular
