import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Centralizers across a regular fibre -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

/-- An isomorphism of point centralizers induced, after every coefficient map,
by every conjugator from the diagonal element to the ordered norm. -/
def HasSimilitudeCentralizerComparison {k : Type} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {R : Type} [CommRing R] [Algebra k R]
    {X : Type} [Group X] (j : X →* H.affinePoints (CommAlgCat.of k R))
    (θ : H.affinePoints (CommAlgCat.of k R) →* H.affinePoints (CommAlgCat.of k R))
    (l : ℕ) (x : X) (y : H.affinePoints (CommAlgCat.of k R)) : Prop :=
  ∃ e : twistedCentralizer (MonoidHom.id _) x ≃* twistedCentralizer θ y,
    ∀ {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      let m := H.affinePointMap (CommAlgCat.ofHom f)
      ∀ c : H.affinePoints (CommAlgCat.of k S),
        c⁻¹ * m (j x) * c = m (similitudeOrderedNorm θ l y) →
        ∀ p : twistedCentralizer (MonoidHom.id _) x, c⁻¹ * m (j p.val) * c = m (e p).val

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "ord[" Z "]" => HasSimilitudeCentralizerComparison (k := k) («H» := G) (R := Z)
  (MonoidHom.id _) (MonoidHom.id _) 1
local notation "tw[" Z "]" => HasSimilitudeCentralizerComparison (k := k) («H» := H) (R := Z)
  ((G).affinePointsTarget j (CommAlgCat.of k Z)) ((H).affinePointsTarget (τ).asIso.hom (CommAlgCat.of k Z)) l

/-- Centralizer comparisons on full adelic points and on rational points in
both fibres over a trace representative. -/
def SimilitudeFibreCentralizerComparison : Prop :=
  ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    (∀ x : AdelicGroupPoints k G, IsSimilitudeAdelicStableClass g x →
      ord[Adeles k] (rational k G g) x) ∧
    (∀ x : RationalGroupPoints k G, IsSimilitudeAdelicStableClass g (rational k G x) →
      ord[k] g x) ∧
    (∀ y : AdelicGroupPoints k H, IsSimilitudeAdelicNormClass j τ l g y →
      tw[Adeles k] (rational k G g) y) ∧
    (∀ y : RationalGroupPoints k H, IsSimilitudeAdelicNormClass j τ l g (rational k H y) →
      tw[k] g y)

end Langlands.BaseChange.Unitary
