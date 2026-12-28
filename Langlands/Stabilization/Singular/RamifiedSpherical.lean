import Langlands.Stabilization.Singular.SphericalCancellation
import Langlands.Stabilization.Singular.SingularDetection
import Langlands.Stabilization.Singular.IntegralAdjoint

/-! # Spherical vanishing for a ramified based inertia action -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme hiding geometricPoint
open TwistedElliptic (Geom Gal geometricPoint)
open Geometric.Descent Langlands.AlgebraicGeometry.PointTopology
open GroupScheme.AlgebraicFundamentalGroup GroupScheme.TorusPointsTensorGalois
open Endoscopy.LocalDuality Endoscopy.StableOrbit Endoscopy.Weighted
open Endoscopy Endoscopy.Nonstandard Endoscopy.ConnectedCentreDatum
open LieTorusTwist LieLatticePoints Langlands.Ngo Ramification.Local
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe i j

section Inertia
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [Field E] [Algebra F E] [IsGalois F E] (O : LocalField.TopologicalData F E)
  {D : BasedDatum.{i,j,j}} (A : LieTorusTwist D (E ≃ₐ[F] E))
  (hp : ∀ g : inertia O F, A.pin g.val = 1)

/-- On inertia the matching torus action itself takes values in the Weyl group. -/
def matchingWeyl : inertia O F →* D.datum.weylGroup :=
  (A.torus.comp (inertia O F).subtype).codRestrict _ fun g => by
    obtain ⟨w, hw⟩ := A.weyl g.val
    change A.torus g.val ∈ D.datum.weylGroup
    rw [hw, hp, mul_one]
    exact w.property

/-- Nontrivial action on the based endoscopic root datum of the parameter. -/
def HasRamifiedInertia (s : fixedDual A.original) : Prop :=
  let w := matchingWeyl O A hp
  let h : ∀ g, FixesDualPoint D s.val (w g) := fun g y => by
    change s.val (ofAdd ((A.torus g.val).coweightMap y)) = _
    have e := s.property g.val⁻¹ y
    change s.val (ofAdd ((A.torus g.val⁻¹⁻¹).coweightMap y)) = _ at e
    rwa [inv_inv] at e
  ∃ r : (kappaRootDatum D s.val).Base, lieBasedAction D s.val r w h ≠ 1
end Inertia

section Position
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Integral realization of a character chart by a closed split model torus
inside the base change to the integral closure. -/
def HasIntegralPosition (M : IntegralModel ↥𝒪[F] F G) {X : Type j} [AddCommGroup X]
    (l : (Multiplicative X →* (AlgebraicClosure F)ˣ) →* Geom G) : Prop :=
  let B := integralClosure ↥𝒪[F] (AlgebraicClosure F)
  ∃ h : IsFractionRing B (AlgebraicClosure F),
    letI := h
    ∃ (N : Type) (_ : Finite N) (b : Module.Basis N ℤ X)
      (i : splitTorus (Spec (CommRingCat.of B)) N ⟶ (M.baseChange B (AlgebraicClosure F)).group),
      IsClosedSubgroup i ∧ ∀ p, l p = GaloisPointComparison.baseChangeCoeffEquiv F (AlgebraicClosure F) G
        ((M.baseChange B (AlgebraicClosure F)).genericSplitTorusValue i (fun n => p (ofAdd (b n))))

/-- Weights obtained by the actual point-centralizer inclusion on transporter cocycles. -/
def IsSingularWeight [CharZero F] (hG : IsConnectedReductive G) (x : rationalPoints G)
    (hx : IsConnectedReductive (fullCentralizer hG x).group)
    (κ : fixedDual (fundamentalGroupGalois F (fullCentralizer hG x).group (AlgebraicClosure F) hx))
    (W : RationalClasses (Geom G) (conjugationBase x) → ℂˣ) : Prop :=
  let b := conjugationBase x
  let I := fullCentralizer hG x
  ∃ (h : ∀ g : Geom G, IsLocallyConstant (fun σ : Gal F => σ • g))
    (e : isotropy (Geom G) b ≃* Geom I.group) (he : ∀ (σ : Gal F) z, e (σ • z) = σ • e z),
    (∀ z, geomMap I.hom (e z) = z.val) ∧ ∀ g : Transporter (Geom G) b,
      W (rationalClass (Geom G) b g) = singularPairing F (AlgebraicClosure F) I.group hx κ
        (mapContinuousH1 e.toMonoidHom he (invariant (Geom G) b h g))
end Position

/-- The based ramification criterion implies signed spherical vanishing
in matching torus coordinates with integral position. -/
def RamifiedSphericalStatement : Prop :=
  ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    (O : LocalField.TopologicalData F E)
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
    let I := fullCentralizer hG x
    let T := a.torus
    let L := AlgebraicClosure F
    ∀ (κ : fixedDual (fundamentalGroupGalois F I.group L hx))
      (D : BasedDatum.{i,j,j}) (A : LieTorusTwist D (E ≃ₐ[F] E))
      (hE : IsSplitTorus (TorusPointsTensorGalois.baseChanged F E T).toGrp)
      (ident : D.Y ≃+ latticeRepresentation F E T)
      (ht : ∀ g y, ident (A.original g y) = (latticeRepresentation F E T).ρ g (ident y)),
      let π := galoisMap F E L
      let χ := A.chart T (lieSplitOver T hE L) (extendIdentification T hE ident L)
      let s := (A.dualEquiv T hE ident ht L).symm
        (fixedCentreRestriction F L T a.isMaximal.1 I.group hx a.inclusion κ)
      ∀ (hp : ∀ g : inertia O F, A.pin g.val = 1), HasRamifiedInertia O A hp s →
      ∀ pin : LieLatticePoints π L A.pinned.weights →* Geom G,
      (∀ (τ : Gal F) p, pin (τ • p) = τ • pin p) →
      (∀ p, (∀ q : Q D, coords π L A.pinned.weights p (ofAdd q.val) = 1) →
        pin p ∈ Subgroup.center (Geom G) ∧
        geomMap I.hom (geomMap a.inclusion (χ.symm ((coords π L A.weights).symm
          (coords π L A.pinned.weights p)))) = pin p) →
      HasIntegralPosition M (pin.comp (coords π L A.pinned.weights).symm.toMonoidHom) →
      (∀ z, geometricPoint (rationalPoints.map (M.genericTorusMap S j) z) ∈ pin.range) →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    let C := RationalClasses (Geom G) (conjugationBase x)
    Finite C ∧ (∃ y, RepresentsLocalClasses x y) ∧
      ∃ (W : C → ℂˣ) (u : G ≅ G), IsSingularWeight hG x hx κ W ∧
        (∀ W', IsSingularWeight hG x hx κ W' → W' = W) ∧
        (∃ t ∈ pin.range, ∀ z, geomMap u.hom z = t * z * t⁻¹) ∧
        (∀ z, rationalPoints.map u.hom z ∈ M.integralPoints ↔ z ∈ M.integralPoints) ∧
        ∀ f : rationalPoints G → ℂ, (∀ k ∈ M.integralPoints, ∀ l ∈ M.integralPoints,
          ∀ z, f (k * z * l) = f z) → ∀ y, RepresentsLocalClasses x y →
          VanishesWithTransport (rationalPoints.map u.hom) y (centralizerSign hG ∘ y) W f

end Langlands.Stabilization.Singular
