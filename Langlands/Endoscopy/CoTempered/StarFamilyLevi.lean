import Langlands.Endoscopy.CoTempered.StarFamilyHeads
import Langlands.Endoscopy.CoTempered.InitialPairRows

/-! # The four segment models from one-factor Levi comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData
open scoped Classical
universe t v k i g r o a w u

namespace StarFamilyLevi

/-- Use Levi comparisons only on existing presentations. At the full length
we need head coordinates only for removal from a packet of multiplicity two.
For a nonempty interior the split plane is kept separate. -/
def Models {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData) :
    letI := T.topology
    TableJacquetData B E.Carrier W → TableLabels B W → ℕ → TableOcc B → W → ℕ → Prop :=
  letI := T.topology
  fun D M N σ ρ d =>
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d ∧
    (∃ (c : E.Carrier ≃+* E.Carrier) (hc : Continuous c) (hc' : Continuous c.symm),
      D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc')) ∧
    ∃ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) E.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-1)) E.Carrier))
      (J : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) E.Carrier))),
    let rows := HeadRows.{t,v,k,i,g,r,o,w,u} T D ρ
    let induce := fun {n} => @bySegment.{t,v,k,i,g,max u r,o,w,u} _ _ _ _ B _ _ _ W D n
    let inside := J.elim (unchanged B) induce
    rows d d d S (induce X) (induce Y) ∧
    rows (d-1) (d-2) d X (unused B) inside ∧
    rows (d-1) d (d-2) Y inside (unused B) ∧
    J.elim (d = 2) (fun Q => d ≠ 2 ∧ rows (d-2) (d-2) (d-2) Q (unused B) (unused B)) ∧
    (∀ j, M.label σ.key j = (ρ,d) →
      let c := (B.P σ.key).block j
      InitialPairRows.Charts.{t,v,k,i,g,max u r,o,a,w,u} D O S c ∧
      ∀ x s : TableOcc B, InFamily σ s.key → InitialPairKeys.Pair c x s →
        (s.param M).count (ρ,d) = 2 → ∀ p : B.Presentation s.key,
        p.residual = x.key → p.t = 1 → (∀ i, p.gl i = c) →
          letI := T.generalLinearLocallyCompactSpace (D.rank ρ * d)
          letI := T.generalLinearNonarchimedean (D.rank ρ * d)
          ∃ H', ∃ P : TableLevi B E.Carrier s.code.1 H' (D.rank ρ),
            D.levi s.code.1 (D.rank ρ) H' = some P ∧
            ∃ X : StarLinearSegment.Head.{u,max g r} T S (D.rank ρ),
              P.HeadCoordinates (D.seg ρ d) (O.model p) (O.linear.product p) S X.Action) ∧
    J.elim True (fun Q =>
      (∀ y : Key K, InFamily σ y → y.G.Tempered y.ψ → (B.P y).bad = 0 →
        ∀ j, M.label y j = (ρ,d-2) →
        InitialPairRows.Charts.{t,v,k,i,g,max u r,o,a,w,u} D O Q ((B.P y).block j)) ∧
      ∀ x y : TableOcc B, InFamily σ x.key → y.key.G.degree ≤ N →
        x.key.G = Index.splitEven 0 → y.key.G = Index.splitEven 1 →
        y.param M = Multiset.replicate 2 (ρ,1) → D.rank ρ = 1 → d = 3 →
        StarFamilyHeads.AtPlane.{t,v,k,i,g,max u r,o,w,u} D M Q ρ x)

end StarFamilyLevi

/-- Obtain the raising and lowering presentations throughout a bounded
family from the tensor catalog and the one-factor comparisons. -/
def StarFamilyLeviStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    StarTablePairings R G → StandardRange B → BlockTraceCatalog B →
    ∀ {Y : Type u} [Group Y] [TopologicalSpace Y]
      {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)},
    B.TensorCatalog π → PacketCoordinates B → B.OrdinaryDeterminants →
    ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
      {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : TableLabels B W),
    (∀ x : Key G.extension, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key G.extension, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M basis x e)) →
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B E.Carrier W),
    D.Tower → (∀ ρ, D.rank ρ = (basis ρ).1.val) →
    ∀ (σ : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → (ρ,d) ∈ σ.param M →
    StarFamilyLevi.Models.{t,v,k,i,g,r,o,a,w,u} (R.ops G.extension) T D M G.degree σ ρ d →
    StarFamilyHeads.Models.{t,v,k,i,g,r,o,a,w,u} (R.ops G.extension) T D M G.degree σ ρ d

end Langlands.Endoscopy.CoTempered
