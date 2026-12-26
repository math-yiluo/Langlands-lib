import Langlands.Endoscopy.CoTempered.StarSupportVanishing

/-! # Whole-Levi orbits of the Jacquet support filtration -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient HaarModulus
universe t v k i g r o u

/-- An orbit representative normalizing the Levi, either the identity or an
opposite representative exchanging the two modulus characters. -/
def TableLevi.Outside {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)
    (w : (B.Y.group H).X) (c : L.M ≃ₜ* L.M) : Prop :=
  let δ := closedRestrictCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
  (∀ m : L.M, (c m : (B.Y.group H).X) = w⁻¹ * (m : (B.Y.group H).X) * w) ∧
    (w = 1 ∨ ((∀ x ∈ L.U, w⁻¹ * x * w ∈ L.P → x = 1) ∧
      ∀ m : L.M, δ m * δ (c m) = 1))

/-- The identity and opposite grades are conjugates of the inducing representation. -/
def StarSupportOutsideStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} [SigmaCompactSpace (B.Y.group H).X] {n : ℕ} (L : TableLevi B E H H' n)
    {m : ℕ} (s : Geometric.OrderedDoubleCosets L.P L.P m)
    (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') (j : Fin m)
    (c : L.M ≃ₜ* L.M), L.InductionTopology → Jacquet.Localization.IsLimitOfCompactSubgroups L.U →
    L.Outside (s.representative j) c →
    Nonempty (((L.supportSeries s Y τ).gradedRepresentation j).ρ.Equiv
      ((tensor L Y ((B.Y.group H').model τ)).comp c.toMonoidHom))

end Langlands.Endoscopy.CoTempered
