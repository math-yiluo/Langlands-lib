import Langlands.Endoscopy.Classification.LocalAubertInput
import Langlands.Endoscopy.CoTempered.MixedPairing
import Langlands.Endoscopy.CoTempered.MixedOperators

/-! # The scalar of a factor comparison is the terminal GL sign (AGIKMS Lemma 4.4.4) -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u v w i g r o a' b d uF uV

namespace MixedFactorSign
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a'} B)
  {a b : Key K} {P Q : ECR.Parameter.{u,v,w,i} B.C} (ea : B.P a = P) (eb : B.P b = Q)

/-- The signed Aubert identity on the principal matching tests of the target key `b`:
the twisted distribution `Θ` on the coset of `b` is the transform of the packet of the
source key `a` under the duality and the signs of `F`. -/
def SignedIdentity (F : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b))
    (Θ : AubertFamily.Twisted D b) : Prop :=
  ∀ f t, (D.L b).matching (D.L b).principal f t →
    Θ f = MixedPairing.transformed (Q := Q) (ea ▸ B.packet a) F.dual F.sign (eb ▸ t)

/-- Some principal matching pair at `b` has a nonzero packet sum. -/
def Nonvanishing (b : Key K) : Prop :=
  ∃ f t, (D.L b).matching (D.L b).principal f t ∧
    B.S.connectedValue (B.P b) (B.packet b) t ≠ 0

variable {D ea eb}

/-- AGIKMS Lemma 4.4.4 (1), scalar part: if the GL transport detects `β`, the cut
distribution satisfies the signed Aubert identity for `F`, ECR1 holds at `b` and some
matching pair has nonzero packet sum, then the scalar of `F` is `β`. -/
theorem beta_eq {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLTransport.{u,v,w,i,g,r,o,a',b,d} D a b H) {β : ℂ} (hY : Y.Detects β)
    (F : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b))
    (hS : SignedIdentity D ea eb F Y.cuts) (h1 : D.ECR1 b) (hn : Nonvanishing D b) :
    F.beta = β := by
  obtain ⟨f, t, hm, hne⟩ := hn
  have h₁ := Y.signed hY f
  have h₂ := hS f t hm
  have h₃ := F.compare (eb ▸ t)
  have h₄ := h1 f t hm
  subst ea eb
  rw [h₂, h₃, h₄] at h₁
  exact mul_right_cancel₀ hne h₁

section Rows
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {E : Extension F}
  {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}

/-- The module isomorphism of a row, as an equivalence of representations of `GL_N(E)`. -/
def rowEquiv {N : ℕ} {V : MixedSign.Space.{uF, uV} F E N} {op : V ≃ₗ[ℂ] V} {x : Key K}
    (R : MixedOperators.Row σ hσ V op (D.gl x)) :
    letI := (fieldData F E).topology
    V.representation.Equiv (AubertFamily.glRep D x R.group) :=
  letI := (fieldData F E).topology
  Representation.Equiv.mk R.model fun g => LinearMap.ext fun v => R.equivariant g v

/-- The actual Aubert complex of `(rep, action)` with the pinned twist `σ`, read through
the row of `rep` at the source key `a` and the group chart of a row at the target key `c`,
as a GL transport from `a` to `c`. The degree `N` is that of `c`. -/
def transport (hc : letI := (fieldData F E).topology; Continuous σ) {a c : Key K} {N : ℕ}
    (hN : N = c.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (shape : GeneralLinear.BlockShape N)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E N} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl c)) :
    GLTransport.{u,v,w,i,g,r,o,a',uF,uV} D a c (fieldData F E) := by
  subst hN
  exact
    { X := MixedOperators.sourceComplex σ hσ hc rep finite action twists
      shape := shape
      supported := supported
      source := src.group
      target := tgt.group
      oldTwist := fun g => src.twist g
      newTwist := fun g => tgt.twist g
      input := rowEquiv src
      operator := fun z => src.extension z }

/-- The complex of the transport is the actual Aubert complex. -/
theorem transport_X (hc : letI := (fieldData F E).topology; Continuous σ) {a c : Key K}
    (rep : MixedSign.Space.{uF, max uF uV} F E c.G.degree)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) =
        rep.representation (glTwist σ c.G.degree hσ g) (action v))
    (shape : GeneralLinear.BlockShape c.G.degree)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported
      shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E c.G.degree} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl c)) :
    (transport hc rfl rep finite action twists shape supported src tgt).X = MixedOperators.sourceComplex σ hσ hc rep finite action twists := rfl

/-- The supporting shape of the transport. -/
theorem transport_shape (hc : letI := (fieldData F E).topology; Continuous σ) {a c : Key K}
    (rep : MixedSign.Space.{uF, max uF uV} F E c.G.degree)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) =
        rep.representation (glTwist σ c.G.degree hσ g) (action v))
    (shape : GeneralLinear.BlockShape c.G.degree)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported
      shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E c.G.degree} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl c)) :
    (transport hc rfl rep finite action twists shape supported src tgt).shape = shape := rfl

/-- The target chart of the transport is the group chart of the target row. -/
theorem transport_target (hc : letI := (fieldData F E).topology; Continuous σ) {a c : Key K}
    (rep : MixedSign.Space.{uF, max uF uV} F E c.G.degree)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) =
        rep.representation (glTwist σ c.G.degree hσ g) (action v))
    (shape : GeneralLinear.BlockShape c.G.degree)
    (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported
      shape)
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E c.G.degree} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl c)) :
    (transport hc rfl rep finite action twists shape supported src tgt).target = tgt.group := rfl

/-- `detects` in degree `c.G.degree`. -/
theorem detects_degree (hc : letI := (fieldData F E).topology; Continuous σ) {a c : Key K}
    (rep : MixedSign.Space.{uF, max uF uV} F E c.G.degree)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) =
        rep.representation (glTwist σ c.G.degree hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E c.G.degree} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl c)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) V op β) :
    ∃ (shape : GeneralLinear.BlockShape c.G.degree)
      (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported
        shape),
      (transport hc rfl rep finite action twists shape supported src tgt).Detects β := by
  obtain ⟨shape, t, hs, v, hv, ht⟩ := hT
  refine ⟨shape, hs, ?_⟩
  simp only [GLTransport.Detects]
  rw [transport_X, transport_shape, transport_target]
  refine ⟨(rowEquiv tgt).toIntertwiningMap.comp t, v, ?_, ?_⟩
  · exact (LinearEquiv.map_ne_zero_iff tgt.model).mpr hv
  · have h := congrArg tgt.model ht
    simp only [LinearEquiv.coe_coe, map_smul, tgt.extension] at h
    exact h

/-- A terminal sign `β` of the actual Aubert complex on `(V, op)`, read through the row of
`(V, op)` at the target key, is detected by the GL transport for some supporting shape. -/
theorem detects (hc : letI := (fieldData F E).topology; Continuous σ) {a c : Key K} {N : ℕ}
    (hN : N = c.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E N} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl c)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) V op β) :
    ∃ (shape : GeneralLinear.BlockShape N)
      (supported : (MixedOperators.sourceComplex σ hσ hc rep finite action twists).Supported
        shape),
      (transport hc hN rep finite action twists shape supported src tgt).Detects β := by
  subst hN
  exact detects_degree hc rep finite action twists src tgt hT

variable {a b : Key K} {P Q : ECR.Parameter.{u,v,w,i} B.C} (ea : B.P a = P) (eb : B.P b = Q)

/-- AGIKMS Lemma 4.4.4 (1), scalar part, for the actual Aubert complex of `(rep, action)`:
if it has the terminal sign `β` on `(V, op)`, the rows identify `(rep, action)` and
`(V, op)` with the GL rows of `a` and `b`, the cut distribution of the transport satisfies
the signed Aubert identity for `F`, ECR1 holds at `b` and some matching pair has nonzero
packet sum, then the scalar of `F` is `β`. -/
theorem beta_eq_of_terminal (hc : letI := (fieldData F E).topology; Continuous σ) {N : ℕ}
    (hN : N = b.G.degree) (rep : MixedSign.Space.{uF, max uF uV} F E N)
    (finite : letI := (fieldData F E).topology; rep.HasFiniteLength) (action : rep ≃ₗ[ℂ] rep)
    (twists : letI := (fieldData F E).topology
      ∀ g v, action (rep.representation g v) = rep.representation (glTwist σ N hσ g) (action v))
    (src : MixedOperators.Row σ hσ rep action (D.gl a))
    {V : MixedSign.Space.{uF, max uF uV} F E N} {op : V ≃ₗ[ℂ] V}
    (tgt : MixedOperators.Row σ hσ V op (D.gl b)) {β : ℂ}
    (hT : MixedOperators.TerminalSign
      (MixedOperators.sourceComplex σ hσ hc rep finite action twists) V op β)
    (F₀ : MixedPairing.Factor (S := B.S) (ea ▸ B.packet a) (eb ▸ B.packet b))
    (hS : ∀ shape supported, SignedIdentity D ea eb F₀
      (transport hc hN rep finite action twists shape supported src tgt).cuts)
    (h1 : D.ECR1 b) (hn : Nonvanishing D b) : F₀.beta = β := by
  obtain ⟨shape, supported, hD⟩ := detects hc hN rep finite action twists src tgt hT
  exact beta_eq _ hD F₀ (hS shape supported) h1 hn

end Rows
end MixedFactorSign
end Langlands.Endoscopy.CoTempered
