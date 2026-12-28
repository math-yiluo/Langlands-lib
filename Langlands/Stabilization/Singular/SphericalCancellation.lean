import Langlands.Stabilization.Singular.LocalConjugacy
import Langlands.Stabilization.Singular.SingularAdjoint
import Langlands.Stabilization.Singular.SphericalTransport

/-! # Cancellation of signed spherical orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open TwistedElliptic (Geom Gal geometricPoint)
open Geometric.Descent Langlands.AlgebraicGeometry.PointTopology
open GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality Endoscopy.StableOrbit
open Endoscopy.Weighted.LieOrbitFactor
set_option autoImplicit false

section Quotients
variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [MeasurableSpace P] [BorelSpace P]

/-- Centralizer and quotient measures at a rational representative. -/
structure ConjugacyMeasures (dg : Measure P) (x : P) where
  di : Measure (Subgroup.centralizer ({x} : Set P))
  haar : di.IsHaarMeasure
  regular : di.Regular
  right : di.IsMulRightInvariant
  quotient : @Measure (LeftQuotient (Subgroup.centralizer ({x} : Set P)))
    (borel (LeftQuotient (Subgroup.centralizer ({x} : Set P))))
  compatible : let I := Subgroup.centralizer ({x} : Set P)
               letI := borel (LeftQuotient I)
               letI := right
               IsCompatible I dg di quotient

/-- The unsigned integral for the indicated quotient measure. -/
def ConjugacyMeasures.integral {dg : Measure P} {x : P} (m : ConjugacyMeasures dg x)
    (f : P → ℂ) : ℂ :=
  let I := Subgroup.centralizer ({x} : Set P)
  letI := borel (LeftQuotient I)
  ∫ q, Local.conjugationOrbit x (H := I) le_rfl f q ∂m.quotient

end Quotients

/-- Vanishing for any common group measure and compatible quotient measures
whose centralizer measures correspond under the indicated automorphism
followed by rational conjugation. -/
def VanishesWithTransport {P C : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (α : P →* P) (y : C → P) (ε : C → ℤˣ) (W : C → ℂˣ) (f : P → ℂ) : Prop :=
  ∀ [MeasurableSpace P] [BorelSpace P] (dg : Measure P) [dg.IsHaarMeasure]
    [dg.Regular] [dg.IsMulRightInvariant] (m : ∀ c, ConjugacyMeasures dg (y c)),
    (∀ c d r, y d = r * α (y c) * r⁻¹ →
      ∀ u : Subgroup.centralizer ({y c} : Set P) ≃ₜ* Subgroup.centralizer ({y d} : Set P),
        (∀ b, (u b).val = r * α b.val * r⁻¹) → (m c).di.map u = (m d).di) →
    ∑ᶠ c, (W c : ℂ) * (((ε c : ℤ) : ℂ) * (m c).integral f) = 0

/-- The representative indexed by a transporter is rationally conjugate
to its endpoint. -/
def RepresentsLocalClasses {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (x : rationalPoints G) (y : RationalClasses (Geom G) (conjugationBase x) → rationalPoints G) : Prop :=
  ∀ (g : Transporter (Geom G) (conjugationBase x)) (z : rationalPoints G),
    geometricPoint z = g.val * geometricPoint x * g.val⁻¹ →
    IsConj z (y (rationalClass (Geom G) (conjugationBase x) g))

/-- A detecting adjoint lift preserving the level and fixing the model
split torus forces cancellation of the signed spherical sum. -/
def SphericalCancellationStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))), IsSplitTorus S.toGrp →
    ∀ (j : S.toGrp ⟶ M.group), IsClosedSubgroup j →
    IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) →
    IsMaximalSplitTorus (M.genericTorusMap S j) →
    ∀ (x : rationalPoints G) (hx : IsConnectedReductive (fullCentralizer hG x).group)
      (a : Choice F (fullCentralizer hG x).group), IsEllipticChoice F (AlgebraicClosure F) a →
    let b := conjugationBase x
    let I := fullCentralizer hG x
    let C := RationalClasses (Geom G) b
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    Finite C ∧ (∃ y, RepresentsLocalClasses x y) ∧
    ∃ (hc : Subgroup.center (Geom G) ≤ isotropy (Geom G) b)
      (h : ∀ g : Geom G, IsLocallyConstant (fun σ : Gal F => σ • g))
      (e : isotropy (Geom G) b ≃* Geom I.group) (he : ∀ (σ : Gal F) z, e (σ • z) = σ • e z),
      (∀ z, geomMap I.hom (e z) = z.val) ∧
      ∀ κ : fixedDual (fundamentalGroupGalois F I.group (AlgebraicClosure F) hx),
      ∃ W : C → ℂˣ, (∀ g : Transporter (Geom G) b, W (rationalClass (Geom G) b g) =
        singularPairing F (AlgebraicClosure F) I.group hx κ
          (mapContinuousH1 e.toMonoidHom he (invariant (Geom G) b h g))) ∧
      ∀ (t : adjointLifts (Gal F) (Geom G)), W (rationalClass (Geom G) b (liftTransporter hc t)) ≠ 1 →
      ∀ (u : G ≅ G), (∀ z, geomMap u.hom z = t.val * z * t.val⁻¹) →
      let α := rationalPoints.map u.hom
      let K := M.integralPoints
      (∀ z, α z ∈ K ↔ z ∈ K) →
      (∀ s, α (rationalPoints.map (M.genericTorusMap S j) s) =
        rationalPoints.map (M.genericTorusMap S j) s) →
      ∀ f : rationalPoints G → ℂ, (∀ k ∈ K, ∀ l ∈ K, ∀ z, f (k * z * l) = f z) →
      ∀ y, RepresentsLocalClasses x y → VanishesWithTransport α y (centralizerSign hG ∘ y) W f

end Langlands.Stabilization.Singular
