import Langlands.Stabilization.Singular.LocalSignedSum
import Langlands.Stabilization.Singular.RelativeVanishing

/-! # Spherical vanishing at the local parameter class -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality
open Endoscopy.StableOrbit Geometric.Descent TwistedElliptic
open Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- Match a parameter on the common torus up to restriction of a fixed
central character of the ambient dual group. -/
def RepresentsTorusParameter {F : Type} [Field F] [CharZero F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (hI : IsConnectedReductive I) (c : I ⟶ G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hi : IsMaximalTorus i) (a : T.toGrp ⟶ I)
    (s : fixedDual (torusAction F (AlgebraicClosure F) T))
    (r : LocalParameterQuotient F (AlgebraicClosure F) hI hG c) : Prop :=
  let L := AlgebraicClosure F
  ∃ κ, localParameterClass F L hI hG c κ = r ∧
    ∃ z, fixedCentreRestriction F L T hi.1 I hI a κ = s * fixedCentreRestriction F L T hi.1 G hG i z

/-- For the specified ramified match, the torus character modulo ambient
fixed central characters determines a unique parameter class. Its signed
orbital sum vanishes for spherical functions with transported measures. -/
def RamifiedSignedSumStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    HasSimplyConnectedDerivedGroup G →
    ∀ N : IntegralModel ↥𝒪[F] F G, IsReductive N.group →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
      (hi : IsMaximalTorus i) (t : rationalPoints T.toGrp)
      (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsQuasiSplit H)
      (j : T.toGrp ⟶ H) (s : fixedDual (torusAction F (AlgebraicClosure F) T)),
      IsEndoscopicEmbedding hG hH.isConnectedReductive i s j →
      IsGeometricallyRelativelyRegular hG hH.isConnectedReductive i j t →
      ¬ Conventions.groupUnramified H →
      let x := rationalPoints.map i t
      let I := fullCentralizer hG x
      let C := RationalClasses (Geom G) (conjugationBase x)
      letI : IsAffineHom G.X.hom := hG.isAffineHom
      letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
      letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
      letI : Smooth G.X.hom := hG.smooth
      letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
      Finite C ∧ (∃ y, RepresentsLocalClasses x y) ∧
      ∃ (hx : IsConnectedReductive I.group) (a : T.toGrp ⟶ I.group),
        a ≫ I.hom = i ∧ IsMaximalTorus a ∧
        ∃ r, RepresentsTorusParameter hG hx I.hom i hi a s r ∧
          (∀ r', RepresentsTorusParameter hG hx I.hom i hi a s r' → r' = r) ∧
          ∃ u : G ≅ G,
            (∃ b : Geom G, ∀ z, geomMap u.hom z = b * z * b⁻¹) ∧
            (∀ z, rationalPoints.map u.hom z ∈ N.integralPoints ↔ z ∈ N.integralPoints) ∧
            ∀ f : rationalPoints G → ℂ, (∀ k ∈ N.integralPoints, ∀ l ∈ N.integralPoints,
              ∀ z, f (k * z * l) = f z) → ∀ y : C → rationalPoints G, RepresentsLocalClasses x y →
              ∀ [MeasurableSpace (rationalPoints G)] [BorelSpace (rationalPoints G)]
                (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] [dg.Regular] [dg.IsMulRightInvariant]
                (m : ∀ c, ConjugacyMeasures dg (y c)),
                let α := rationalPoints.map u.hom
                (∀ c d g, y d = g * α (y c) * g⁻¹ →
                  ∀ v : Subgroup.centralizer ({y c} : Set (rationalPoints G)) ≃ₜ*
                    Subgroup.centralizer ({y d} : Set (rationalPoints G)),
                    (∀ b, (v b).val = g * α b.val * g⁻¹) → (m c).di.map v = (m d).di) →
                localSignedSum hG x hx y m f r = 0

end Langlands.Stabilization.Singular
