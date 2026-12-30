import Langlands.Endoscopy.CoTempered.StarOrdinaryProjection
import Langlands.Endoscopy.CoTempered.StarFamilyAssembly

/-! # Ordinary presentations of a catalog block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear ECR
open HaarModulus MixedProductTensor StarPairColumn StarLinearSegment StarOrdinaryProjection
open PadicField.TopologicalData
open scoped Classical
universe t v k i g r o a w u
set_option maxHeartbeats 2000000

namespace StarOrdinaryCharts
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w}
  {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
  {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData)

/-- Transport a group element along equality of catalog blocks. -/
def identify {B : PacketTable.{t,v,k,i,g,r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (O : J.Operators) (c c' : B.C.Block) (h : c = c') :
    (O.linear.group (B.C.dim c)).X → (O.linear.group (B.C.dim c')).X := by
  subst c'
  exact id

/-- One model for the block, with a coordinate on its GL group. At all
one-factor presentations compare the parabolic and its projections. When
`need` holds also compare the ordinary face. -/
def Single :
    letI := T.topology
    TableJacquetData B F.Carrier W → ℕ → ℕ → Segment.{max g u r,u} T →
      B.C.Block → (TableOcc B → Prop) → Prop :=
  letI := T.topology
  fun D m d Δ c need =>
    letI := T.generalLinearLocallyCompactSpace (m*d)
    letI := T.generalLinearNonarchimedean (m*d)
    ∃ (f : (O.linear.group (B.C.dim c)).X → GeneralLinear (m*d) F.Carrier)
      (X : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (m*d) F.Carrier)),
      Realizes T Δ X ∧ Along (O.linear.factor c).representation X.representation id f ∧
      ∀ x s : TableOcc B, InitialPairKeys.Pair c x s → ∀ p : B.Presentation s.key,
        p.residual = x.key → p.t = 1 → ∀ h : ∀ j, p.gl j = c,
        let A := O.model p
        letI := LocalGroup.isNonarchimedean (B.group s.key)
        ∃ j : Fin p.t,
          let q := fun z : A.P => f (identify O _ c (h j) ((A.project z).1 j))
          (∃ (L : TableLevi B F.Carrier (B.P s.key).group (B.P p.residual).group (m*d))
            (a : (B.group s.key).X) (e : A.P ≃* L.P),
            D.levi (B.P s.key).group (m*d) (B.P p.residual).group = some L ∧
            (∀ z : A.P, (e z : (B.group s.key).X) = a * z * a⁻¹) ∧
            (∀ z, A.half.toMonoidHom z =
              (inductionCharacter L.U L.P L.closed L.decomp.le_normalizer).toMonoidHom (e z)) ∧
            (∀ z, (A.project z).2 = (L.equiv (L.decomp.projection (e z))).2) ∧
            ∀ z, q z = (L.equiv (L.decomp.projection (e z))).1) ∧
          (need s → ∃ H', ∃ P : TableLevi B F.Carrier s.code.1 H' m,
            D.levi s.code.1 m H' = some P ∧ Face P (m*(d-1)) A q)

/-- Use the ordinary face only for the full block in the paired case. -/
def Comparisons [DecidableEq W] :
    letI := T.topology
    ∀ (_D : TableJacquetData B F.Carrier W), TableLabels B W → TableOcc B → W → ℕ →
    (W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop) → Prop :=
  letI := T.topology
  fun D M σ ρ d attached =>
    ∀ (h : 0 < D.rank ρ) (A : SupercuspidalRep.{u,max g u r} (F := F.Carrier) (n := D.rank ρ)),
      attached ρ (D.rank ρ) A.obj →
      let b := line T h A
      (∀ hd : 0 < d, ∀ j, M.label σ.key j = (ρ,d) →
        Single.{t,v,k,i,g,r,o,a,w,u} O T D (D.rank ρ) d (centered b d hd) ((B.P σ.key).block j)
          (fun s => InFamily σ s.key ∧ (s.param M).count (ρ,d) = 2)) ∧
      ∀ (hd : 0 < d-2) (y : Key K), InFamily σ y → y.G.Tempered y.ψ → (B.P y).bad = 0 →
        ∀ j, M.label y j = (ρ,d-2) →
          Single.{t,v,k,i,g,r,o,a,w,u} O T D (D.rank ρ) (d-2) (centered b (d-2) hd) ((B.P y).block j) (fun _ => False)

end StarOrdinaryCharts

/-- The one-block comparisons imply the full and interior presentation
comparisons with arbitrary realizations of the indicated segment heads. -/
def StarOrdinaryChartsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : J.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (M : TableLabels B W) (σ : TableOcc B) (ρ : W) (d : ℕ)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop),
    2 ≤ d → StarOrdinaryCharts.Comparisons.{t,v,k,i,g,r,o,a,w,u} O T D M σ ρ d attached →
    StarFamilyAssembly.Linear.{t,v,k,i,g,r,o,a,w,u} O T D M σ ρ d attached

end Langlands.Endoscopy.CoTempered
