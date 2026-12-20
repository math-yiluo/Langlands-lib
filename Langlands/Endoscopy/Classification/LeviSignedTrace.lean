import Langlands.Endoscopy.Classification.LeviSignedAction
import Langlands.Endoscopy.CoTempered.PairedExtension
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Smooth.Factorization.TwoFactorExternalTensorProof

/-! # Determining the signed extension from product tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis MeasureTheory BaseChange
open scoped TensorProduct Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace GeneralLinear
variable (L : B.GeneralLinear) (p : B.Presentation x)

abbrev tuples := ∀ j, L.points (p.gl j)

theorem product_admissible : IsAdmissible (L.product p) :=
  FiniteTensor.isAdmissible_external _ (fun j => (L.rep (p.gl j)).property)

/-- The GL product uses the prescribed measures on the individual blocks. -/
abbrev glGroup [∀ j, SecondCountableTopology (L.points (p.gl j))] : LocalGroup.{g} where
  X := L.tuples p
  haar := Measure.pi fun j => (L.group (B.C.dim (p.gl j))).haar
  identity := ⊤

end GeneralLinear

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) (p : B.Presentation x)

/-- Countability for the product Haar measures in the actual Levi model. -/
structure LeviFactors : Prop where
  [countGL : ∀ j, SecondCountableTopology (R.linear.points (p.gl j))]
  [countRes : SecondCountableTopology (B.group p.residual).X]

theorem inducing_admissible (c : p.Class) : IsAdmissible (R.linear.inducing p c) :=
  TwoFactorExternalTensor.admissible (R.linear.product p)
    ((B.group p.residual).model c.val).representation (R.linear.product_admissible p) c.val.property

/-- The extension for the representative left multiplied by `(1,ε)`. -/
def shifted (w : p.Weyl) (s : A (B.P p.residual).I) (ε : (B.group p.residual).X) (c : p.Class) :=
  (R.linear.inducing p c (1, ε)).comp
    (R.extension p w ((B.P p.residual).family.centralRelations.mkQ s) c).toLinearMap

/-- Determinant partners on the original lifted space, including the residual shift. -/
def DetCompatible (w : p.Weyl) (s : A (B.P p.residual).I) (ε : (B.group p.residual).X) : Prop :=
  B.C.kind (B.P p.residual).group = .evenO →
    B.S.ComponentTests (B.P p.residual).group ∧
    B.S.component (B.P p.residual).group ε = (B.P p.residual).family.det s ∧
    ∃ (t : B.S.DetTwist (B.P p.residual).group) (a : t.PacketAction (B.packet p.residual)),
      ∀ j, let c := (B.packet p.residual).toSupport j
           let d := (B.packet p.residual).toSupport (a.perm j)
           ∃ e : (B.group p.residual).model c.val ≃ₗ[ℂ] (B.group p.residual).model d.val,
             (∀ y v, e (((B.group p.residual).model c.val).representation y v) =
               parityCharacter (B.S.component (B.P p.residual).group y) •
                 ((B.group p.residual).model d.val).representation y (e v)) ∧
             ∀ v, TensorProduct.map (LinearMap.id (R := ℂ) (M := R.linear.tensor p)) e.toLinearMap
               (R.shifted p w s ε c v) =
                 R.shifted p w s ε d (TensorProduct.map LinearMap.id e.toLinearMap v)

namespace LeviFactors
variable {R p} (F : R.LeviFactors p) (U : R.linear.Twists p)

/-- The weighted extension trace, with Arthur weights counted by occurrence. -/
def trace (w : p.Weyl) (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)
    (f : SchwartzBruhat (R.linear.tuples p)) (h : SchwartzBruhat (B.group p.residual).X) : ℂ :=
  letI := F.countGL
  letI := F.countRes
  (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ, B.sign p.residual j (B.P p.residual).sArthur *
      let c := (B.packet p.residual).toSupport j
      twistedDistribution ((R.linear.glGroup p).haar.prod (B.group p.residual).haar)
        (R.linear.inducing p c) (R.inducing_admissible p c) (R.shifted p w s ε c)
        (SchwartzBruhat.tensor f (Hecke.TestFunction.leftTranslate ε⁻¹ h))

/-- The GL factor of the matched value, using the signed operator on the entire GL product. -/
def glTrace (w : p.Weyl) (f : SchwartzBruhat (R.linear.tuples p)) : ℂ :=
  letI := F.countGL
  twistedDistribution (R.linear.glGroup p).haar (R.linear.product p)
    (R.linear.product_admissible p) (U.signed w).toLinearMap f

/-- Product transfer input after evaluating the GL factor. Non-singleton residual
matches require the corresponding sum identity. -/
def ProductIdentity (w : p.Weyl) (s : A (B.P p.residual).I) : Prop :=
  ∃ ε : (B.group p.residual).X,
    (ε = 1 ∨ (B.C.kind (B.P p.residual).group = .evenO ∧
      ε ∉ (B.group p.residual).identity ∧ ε ^ 2 = 1)) ∧
    R.DetCompatible p w s ε ∧
    ∀ h, B.S.Support (B.P p.residual) s h →
      ∃ (n : ℕ) (k : Fin n → (D.E p.residual s).Tests),
        ECR.Parabolic.MatchesSum (D.E p.residual s) h k ∧
        (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet p.residual) (D.E p.residual s) n) ∧
        ∀ f, F.trace w s ε f h = F.glTrace U w f * ∑ j, (D.E p.residual s).value (k j)

end LeviFactors

/-- Identify all the paired extensions at the given occurrence and multiply them. -/
def LeviSignedTraceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (U : R.linear.Twists p)
    (F : R.LeviFactors p), R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
    D.ECR2 p.residual → (∀ w s, F.ProductIdentity U w s) →
    ∀ (c : p.Class) (k : (B.packet p.residual).Occ), (B.packet p.residual).toSupport k = c →
    (∀ j, (B.packet p.residual).toSupport j = c →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) →
    (∀ w a, R.ScalarAt p U w a c ((B.packet p.residual).pairing k a)) ∧
    R.ChangeCancels p c ∧ R.ResidualFormula p U c k ∧ R.ExtensionMultiplicative p c

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
