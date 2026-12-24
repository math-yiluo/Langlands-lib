import Langlands.Endoscopy.CoTempered.StarTableDiagrams
import Langlands.Endoscopy.CoTempered.StarDistributionFactors

/-! # Ordinary transfer on component tests of a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests
open scoped Classical
universe t v k i g r o a w u z
set_option maxHeartbeats 5000000
open StarTableDiagrams
namespace StarDistributionTable
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {M : TableLabels B W} {N : ℕ} {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

/-- In even orthogonal ranks use one component at a time. -/
def Piece {H : B.C.G} (f : B.S.Test H) : Prop :=
  B.C.kind H = .evenO → ∃ d, B.S.OnComponent d f

abbrev Tests (B : PacketTable.{t,v,k,i,g,r,o} K) :=
  {j : Full B // Piece (B := B) j.2}

abbrev evaluation (j : Tests B) := eval j.val

variable {X Y : Submodule ℂ (TableIrr B →₀ ℂ)}
    (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (pair : Tests B → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ) (x : Key K) (s : A (B.P x).I) (u : X) (v : Y)

/-- Finite expansions of the prescribed pairing at the chosen endpoint.
The coefficients also expand all irreducible characters on the test. -/
def Matched : Prop :=
  ∀ (f : B.S.Test (B.P x).group) (hf : Piece (B := B) f), B.S.Support (B.P x) (s + (B.P x).sArthur) f →
    ∃ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → B.S.Test (B.P x).group) (h : Fin n → (side D x s).Tests),
      (∀ π, B.S.theta (B.P x).group π f = ∑ j, c j * B.S.theta (B.P x).group π (k j)) ∧
      (∀ j, B.S.Support (B.P x) (s + (B.P x).sArthur) (k j) ∧ (side D x s).Matches (k j) (h j)) ∧
      pair ⟨⟨(B.P x).group,f⟩,hf⟩ u v = ∑ j, c j * ((↑(B.C.kind (B.P x).group).index : ℂ) *
        (MixedStable.ordinary B _ (h j).1 v.val * MixedStable.ordinary B _ (h j).2 u.val))

/-- The starting pair vanishes off its rank and on the opposite component. -/
def Concentration : Prop :=
  (∀ j : Tests B, j.val.1 ≠ (B.P x).group → pair j u v = 0) ∧
  (B.C.kind (B.P x).group = .evenO → ∀ (f : B.S.Test (B.P x).group) (hf : Piece (B := B) f),
    B.S.OnComponent ((B.P x).family.det s + 1) f → pair ⟨⟨(B.P x).group,f⟩,hf⟩ u v = 0)

variable (Z : Set (Factor.{t,v,k,i,g,r,o,w,z} M N jac))

/-- The chosen factors must start and finish at the actual ordered splits.
Only the source needs concentration. -/
def Split (x y : Key K) (J : Module.End ℕ (TableIrr B →₀ ℕ)) (copies : Finset (B.P x).I)
    (s : A (B.P x).I) (s' : A (B.P y).I) : Prop :=
  ∃ n ∈ Z, ∃ p ∈ Z,
    n.x = (choice D x s).neg.key ∧ p.x = (choice D x s).pos.key ∧
    n.y = (choice D y s').neg.key ∧ p.y = (choice D y s').pos.key ∧
    n.copies.card = (copies.filter fun j => s j ≠ 0).card ∧
    p.copies.card = (copies.filter fun j => s j = 0).card ∧
    ∃ b : Tests B → n.A.stable →ₗ[ℂ] p.A.stable →ₗ[ℂ] ℂ,
      StarDistributionDescent.Descent (X := ↥n.A.stable) (Y := ↥p.A.stable)
        ((complexEnd (jac n.ρ n.d)).restrict n.A.invariant)
        ((complexEnd (jac p.ρ p.d)).restrict p.A.invariant) (complexEnd J) evaluation b ∧
      Concentration b x s ⟨_,n.start⟩ ⟨_,p.start⟩ ∧
      Matched D b x s ⟨_,n.start⟩ ⟨_,p.start⟩ ∧ Matched D b y s' ⟨_,n.finish⟩ ⟨_,p.finish⟩

/-- Recursion needs only the transfers which separate off a single negative
copy. The determinant condition is for the source and target of that split. -/
def Closed : Prop :=
  ∀ b ∈ Z, 1 < b.copies.card → (∃ H, CuspidalDerivative (jac b.ρ b.d) H) ∧
    ∀ s : A (B.P b.x).I, (b.copies.filter fun j => s j ≠ 0).card = 1 →
      ∃ s', (B.P b.y).family.det s' = (B.P b.x).family.det s ∧
        Split D Z b.x b.y (jac b.ρ b.d) b.copies s s'

/-- The same closed collection may serve every marked vector in one row. -/
def Row (M : TableLabels B W) (N : ℕ) (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d) : Prop :=
  ∃ T : Set (Factor.{t,v,k,i,g,r,o,w,z} M N jac), Closed D T ∧
    ∀ s, Split D T σ.key C.key (jac ρ d)
      (Finset.univ.filter fun j => C.row.label j = (ρ,d)) s (project C.row.f s)

end StarDistributionTable

/-- A common family of diagrams for the entire row from ordinary component
tests and twisted calculations on the actual table. -/
def StarDistributionTableStatement : Prop :=
  StarDistributionFactorsStatement.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,z} →
  StarDistributionDescentStatement.{max (r+1) g v,max (r+1) g v,max (r+1) g v,max (r+1) g v} →
  StarDerivativeBoundStatement.{max (r+1) g v,max g (r+1),i,o} →
  StarSplitDerivativeStatement.{max (r+1) g v,max g (r+1),max g (r+1),i,i,o,o} →
  LocalIndependenceStatement.{t,v,k,i,g,r,o} →
  StarJacquetTwistStatement.{t,v,k,i,g,r,o,w,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.ComponentTemperedInput G → StarTablePairings L G →
    let B := L.table K
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
      (D : TableJacquetData B E W) (M : TableLabels B W), D.Signs →
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    ∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
    σ.key.G.degree ≤ G.degree → 2 ≤ d → (ρ,d) ∈ σ.param M → ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
    StarDistributionTable.Row.{t,v,k,i,g,r,o,a,w,z} (L.transfer K) M G.degree jac C →
    ∃ T : Set (ScalarDatum.{t,v,k,i,g,max g (r+1),o} B.S),
      ScalarDatum.Recursion T ∧ ∀ x, ∃ n ∈ T, ∃ m ∈ T,
        Nonempty (B.S.JacquetDiagram.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,i}
          (B.packet σ.key) (B.packet C.key) (C.matrix jac)
          (Finset.univ.filter fun j => C.row.label j = (ρ,d)) x (project C.row.f x) n m)

end Langlands.Endoscopy.CoTempered
