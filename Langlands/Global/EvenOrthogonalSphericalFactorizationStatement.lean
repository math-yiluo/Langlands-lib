import Langlands.Global.EvenOrthogonalPlaceFactorizationStatement
import Langlands.Global.EvenOrthogonalCompactExtensionStatement
import Langlands.Global.EvenOrthogonalSphericalIntegral

/-!
# Spherical evaluation of the integral at finite places away from one place

This is the spherical part of the integral factorization in Arthur,
*The endoscopic classification of representations*, §2.3, pp. 84–85.
The scalar is specified through the local integrals with the given
special maximal compacts, including at ramified places.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord points)

attribute [local instance] FinitePlaceData.hp

section Local

variable {K : Type u} [Field K] [NumberField K] {d : Kˣ} {v : FinitePlace K}
  {m : ℕ} {c : EvenOrthogonal.Cuts m} {e e' : Coord m → ℤ}
  (D : FinitePlaceData d v)
  (U : Subgroup (points m D.dv)) (z : Option {r : D.F.Carrier // r ^ 2 = D.dv.val})

/-- A common spherical eigencharacter for the restrictions of an adelic
function to the local Levi, with the source half modulus included. -/
def HasSphericalLeviSlices (t : Fin (m + 1) → ℂˣ)
    (Φ : AdelicGroupPoints K (evenSO K m d) → ℂ) : Prop :=
  IsSphericalDatum D.F D.dv z t ∧
  HasSphericalEigencharacter
    (fun g (f : localLevi D.F D.dv c → ℂ) x => f (x * g))
    (U.comap (localLevi D.F D.dv c).subtype) (leviBorel D.F D.dv c)
    (chamberSatakeCharacter D.F D.dv z (fun x => -e x) t)
    {f | ∃ y : AdelicGroupPoints K (evenSO K m d),
      atPlace K (evenSO K m d) (.inr v) y = 1 ∧
      f = fun x : localLevi D.F D.dv c =>
        Φ (y * finitePlaceEmbedding (m := m) D (x : points m D.dv))}

/-- Value of the forward spherical integral, regular at the undeformed
parameter and equal there to its absolutely convergent integral. -/
def IsRegularSphericalValue (h : IsChamberWeight K m d True c e)
    (h' : IsChamberWeight K m d True c e') (t : Fin (m + 1) → ℂˣ) (value : ℂ) : Prop :=
  HasSphericalChamberIntegral D.F h.isChamberLabel_neg h'.isChamberLabel_neg U z D.μF t value ∧
  ∃ C : ℂ → ℂ, IsSphericalChamberFactor D.F h.isChamberLabel_neg h'.isChamberLabel_neg U z D.μF t C ∧
    AnalyticAt ℂ C 0 ∧ C 0 = value

end Local

set_option maxHeartbeats 500000 in
/-- The contribution of the finite places away from `u`, for a section
with prescribed special-spherical Levi slices at all these places. -/
def EvenOrthogonalSphericalFactorizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) (e e' : Coord m → ℤ)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (A : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (groupScheme K m d True).X.hom]
    (a : A.toGrp ⟶ standardLevi K m d True c)
    (r : ParabolicRootPresentation (chamberParabolicHom K m d True e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp),
    IsConnectedReductive (groupScheme K m d True) →
    IsParabolicSubgroup (chamberParabolicHom K m d True e) →
    IsRationalLeviSubgroup (chamberLeviHom he) →
    IsIso (subgroupMultiplication (chamberLeviHom he) (chamberUnipotentHom K m d True e)) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e) →
    LeviSubgroup.IsGeometricUnipotentRadical (chamberUnipotentHom K m d True e') →
    ∀ (𝒦 : Subgroup (AdelicGroupPoints K (groupScheme K m d True)))
      (hK : IsIwasawaCompact (chamberParabolicHom K m d True e) 𝒦)
      (_hK' : IsIwasawaCompact (chamberParabolicHom K m d True e') 𝒦) {N dim : ℕ}
      (rho : MatrixRepresentation (groupScheme K m d True) (Fin N))
      (hsmooth : SmoothOfRelativeDimension dim (groupScheme K m d True).X.hom)
      (hcalc : AdelicDifferentialCommutator K (groupScheme K m d True) hsmooth)
      (φ : AdelicGroupPoints K (groupScheme K m d True) → ℂ),
      IsMaximalCompactSubgroup K (groupScheme K m d True) 𝒦 → IsClosedSubgroup rho →
      IsAutomorphicFunctionOn K (groupScheme K m d True) hsmooth hcalc
        (parabolicQuotientSubgroup K (chamberParabolicHom K m d True e) (chamberUnipotentHom K m d True e)
          (chamberLeviHom he))
        (𝒦.comap (ofInfinite K (groupScheme K m d True)).toMonoidHom) rho φ →
    ∀ (u : FinitePlace K) (b : Kˣ) (D : ∀ v : FinitePlace K, FinitePlaceData d v)
      (mu_fin : @Measure (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) (borel _))
      (U : ∀ v : FinitePlace K, Subgroup (points m (D v).dv))
      (z : ∀ v : FinitePlace K, Option {r : (D v).F.Carrier // r ^ 2 = (D v).dv.val}),
      (∀ v : FinitePlace K, v ≠ u → (D v).IsComponent b) →
      IsPinnedAwayMeasure u D he he' mu_fin →
      (∀ v : FinitePlace K, v ≠ u → ∃ H : Subgroup (points (m - c.last) (D v).dv),
        IsSpecialMaximalCompact (D v).F (m - c.last) (D v).dv H ∧
        IsSpecialCompactExtension (D v).F (D v).dv c H (U v)) →
      (∀ᶠ v : FinitePlace K in Filter.cofinite, ∀ k : points m (D v).dv,
        k ∈ U v ↔ atPlace K (evenSO K m d) (.inr v) (finitePlaceEmbedding (m := m) (D v) k) ∈
          integralSubgroup K m d v) →
      (∀ v : FinitePlace K, v ≠ u → ∀ k ∈ U v,
        finitePlaceEmbedding (m := m) (D v) k ∈ 𝒦 ∧
          ∀ x, φ (x * finitePlaceEmbedding (m := m) (D v) k) = φ x) →
      letI : MeasurableSpace (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) := borel _
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        ∀ t : FinitePlace K → Fin (m + 1) → ℂˣ,
          (∀ v : FinitePlace K, v ≠ u →
            HasSphericalLeviSlices (c := c) (e := e) (D v) (U v) (z v) (t v)
              (hK.parameterTwist φ lam)) →
          ∃ (C : FinitePlace K → ℂ) (value : ℂ),
            (∀ v : FinitePlace K, v ≠ u →
              IsRegularSphericalValue (D v) (U v) (z v) he he' (t v) (C v)) ∧
            HasProd (fun v : {v : FinitePlace K // v ≠ u} => C v.val) value ∧
            ∀ x : AdelicGroupPoints K (evenSO K m d),
              (∀ v : FinitePlace K, v ≠ u → ∃ k ∈ U v,
                atPlace K (evenSO K m d) (.inr v) x =
                  atPlace K (evenSO K m d) (.inr v) (finitePlaceEmbedding (m := m) (D v) k)) →
              weylQuotientIntegral (finiteAwaySubgroup K m d u).subtype mu_fin
                  (hK.parameterTwist φ lam) x =
                value * hK.parameterTwist φ lam x

end Langlands.Global.EvenOrthogonalGroupScheme
