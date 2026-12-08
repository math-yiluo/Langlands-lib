import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma

/-! # Uniqueness and transport of associated Haar measures in the unitary charts -/

noncomputable section

open NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzLocal KottwitzUnramified TraceFormula
open Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

/-- The ordinary centralizer in the local unitary group. -/
abbrev UnitaryCentralizer (u : UnitaryPoints p D) :=
  twistedCentralizer (MonoidHom.id _) u

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The associated Haar measure is unique on each ordinary centralizer in the regular stable
class. -/
def AssociatedUnitaryHaarUnique : Prop :=
  ∀ (gamma : UnitaryPoints p D), (∀ w, ((chartUnit c gamma).val w).charpoly.Separable) →
    ∀ (V : UnitaryTangentVolume gamma) (x : UnitaryPoints p D), IsUnitaryStablyConjugate gamma x →
      ∀ (mu mu' : Measure (UnitaryCentralizer x)),
        V.AssociatedUnitaryHaar x mu → V.AssociatedUnitaryHaar x mu' → mu = mu'

/-- The associated Haar measure is unique on the twisted centralizer of a point with regular
norm. -/
def AssociatedLinearHaarUnique : Prop :=
  ∀ (gamma : UnitaryPoints p D), (∀ w, ((chartUnit c gamma).val w).charpoly.Separable) →
    ∀ (V : UnitaryTangentVolume gamma) (δ : LinearPoints K n p), IsUnitaryNormOf c gamma δ →
      ∀ (mu mu' : Measure (twistedCentralizer (chartTwist c) δ)),
        V.AssociatedLinearHaar c δ mu → V.AssociatedLinearHaar c δ mu' → mu = mu'

/-- Every chart conjugation from the regular reference point to a stably conjugate point or to
a twisted norm transports the reference centralizer and its associated Haar measure. Such
chart conjugations exist in both cases. -/
def ExistsTransportedHaarOfRegular : Prop :=
  ∀ (gamma : UnitaryPoints p D), (∀ w, ((chartUnit c gamma).val w).charpoly.Separable) →
    ∀ (V : UnitaryTangentVolume gamma), ∃ nu : Measure (UnitaryCentralizer gamma),
      V.AssociatedUnitaryHaar gamma nu ∧
      (∀ x, IsUnitaryStablyConjugate gamma x →
        (∃ h : LinearPoints K n p, h * chartUnit c gamma * h⁻¹ = chartUnit c x) ∧
        ∀ (h : LinearPoints K n p), h * chartUnit c gamma * h⁻¹ = chartUnit c x →
          ∃ e : UnitaryCentralizer gamma ≃ₜ* UnitaryCentralizer x,
            (∀ g, chartUnit c (e g).val = h * chartUnit c g.val * h⁻¹) ∧
            Topology.IsEmbedding (fun t : UnitaryCentralizer x => chartUnit c t.val) ∧
            V.AssociatedUnitaryHaar x (Measure.map e nu) ∧
            ∀ mu, V.AssociatedUnitaryHaar x mu → mu = Measure.map e nu) ∧
      (∀ δ, IsUnitaryNormOf c gamma δ →
        (∃ h : LinearPoints K n p, h * chartUnit c gamma * h⁻¹ = twistedNorm c δ) ∧
        ∀ (h : LinearPoints K n p), h * chartUnit c gamma * h⁻¹ = twistedNorm c δ →
          ∃ e : UnitaryCentralizer gamma ≃ₜ* twistedCentralizer (chartTwist c) δ,
            (∀ g, (e g).val = h * chartUnit c g.val * h⁻¹) ∧
            V.AssociatedLinearHaar c δ (Measure.map e nu) ∧
            ∀ mu, V.AssociatedLinearHaar c δ mu → mu = Measure.map e nu)

end Langlands.Shimura.UnitaryFundamentalLemma
