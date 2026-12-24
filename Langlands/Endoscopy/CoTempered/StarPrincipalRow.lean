import Langlands.Endoscopy.CoTempered.StarPrincipalTests
import Langlands.Endoscopy.CoTempered.StarDistributionTable

/-! # Principal calculations and finite sums of ordinary tensors on Jacquet orbits -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests StarPrincipalTests
open StarDistributionTable (Tests Matched Concentration evaluation)
open scoped Classical
universe t v k i g r o a w z b
set_option maxHeartbeats 4000000
namespace StarPrincipalRow
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]

abbrev Formal (B : PacketTable.{t,v,k,i,g,r,o} K) := TableIrr B →₀ ℂ
abbrev Jac (B : PacketTable.{t,v,k,i,g,r,o} K) := Module.End ℕ (TableIrr B →₀ ℕ)

/-- Each ordinary test has a finite expansion in connected tests on ordered
pairs of groups. Coefficients may include normalization factors. -/
structure Expansion (B : PacketTable.{t,v,k,i,g,r,o} K) where
  n : ℕ
  c : Fin n → ℂ
  neg : Fin n → Σ H : B.C.G, B.S.ConnectedTest H
  pos : Fin n → Σ H : B.C.G, B.S.ConnectedTest H

def Expansion.product (p : Expansion B) : Formal B →ₗ[ℂ] Formal B →ₗ[ℂ] ℂ :=
  ∑ j, p.c j • (MixedStable.ordinary B _ (p.neg j).2).smulRight (MixedStable.ordinary B _ (p.pos j).2)

/-- Evaluate a sum of tensors on any two subspaces. -/
def pairing (T : Tests B → Expansion B) (X Y : Submodule ℂ (Formal B)) (j : Tests B) :
    X →ₗ[ℂ] Y →ₗ[ℂ] ℂ where
  toFun u := ((T j).product u.val).comp Y.subtype
  map_add' u v := by ext y; exact LinearMap.congr_fun (map_add (T j).product u.val v.val) y.val
  map_smul' c u := by ext y; exact LinearMap.congr_fun (map_smul (T j).product c u.val) y.val

abbrev endpoint (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K) :
    (⊤ : Submodule ℂ (Formal B)) := ⟨vec B x,Submodule.mem_top⟩

def powers (B : PacketTable.{t,v,k,i,g,r,o} K) (F : Jac B) (x y : Key K) : Set (Formal B) :=
  {u | ∃ n : ℕ, u = (complexEnd F ^ n) (vec B x) ∨ u = (complexEnd F ^ n) (vec B y)}

/-- Only single iterates of the two endpoint packets are tested on each
factor. The list of descended tests is common to a finite rectangle. -/
def FiniteDescent (T : Tests B → Expansion B) (J F G : Jac B) (X Y : Set (Formal B)) : Prop :=
  ∀ j (s : Finset (TableIrr B)) (l r : Finset (Formal B)), ↑l ⊆ X → ↑r ⊆ Y →
    ∃ (n : ℕ) (q : Fin n → Tests B) (c : Fin n → ℂ),
      (∀ p ∈ s, evaluation j (complexEnd J (Finsupp.single p 1)) =
        ∑ i, c i * evaluation (q i) (Finsupp.single p 1)) ∧
      ∀ u ∈ l, ∀ v ∈ r, (T j).product (complexEnd F u) v + (T j).product u (complexEnd G v) =
        ∑ i, c i * (T (q i)).product u v

variable (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)

/-- The twisted comparison is required on principal tests. -/
structure Case (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (M : TableLabels B W) (N : ℕ) (jac : W → ℕ → Jac B) where
  x : Key K
  y : Key K
  tx : x.G.Tempered x.ψ
  ty : y.G.Tempered y.ψ
  hx : x.G.degree ≤ N
  hy : y.G.degree ≤ N
  same : x.G.SameFamily y.G
  ρ : W
  d : ℕ
  principal : Nonempty (Calculation.{t,v,k,i,g,r,o,a,w,z,b} D M (jac ρ d) x y ρ d)

variable {M : TableLabels B W} {N : ℕ} {jac : W → ℕ → Jac B}
    (Z : Set (Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac))

abbrev Case.copies {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (C : Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac) :=
  Finset.univ.filter fun j => M.label C.x j = (C.ρ,C.d)

/-- Ordinary calculations use ambient vectors and explicit tensor tests. -/
def Split (x y : Key K) (J : Module.End ℕ (TableIrr B →₀ ℕ)) (copies : Finset (B.P x).I)
    (s : A (B.P x).I) (s' : A (B.P y).I) : Prop :=
  ∃ n ∈ Z, ∃ p ∈ Z,
    n.x = (choice D x s).neg.key ∧ p.x = (choice D x s).pos.key ∧
    n.y = (choice D y s').neg.key ∧ p.y = (choice D y s').pos.key ∧
    n.copies.card = (copies.filter fun j => s j ≠ 0).card ∧
    p.copies.card = (copies.filter fun j => s j = 0).card ∧
    ∃ T : Tests B → Expansion B,
      FiniteDescent T J (jac n.ρ n.d) (jac p.ρ p.d)
        (powers B (jac n.ρ n.d) n.x n.y) (powers B (jac p.ρ p.d) p.x p.y) ∧
      Concentration (pairing T ⊤ ⊤) x s (endpoint B n.x) (endpoint B p.x) ∧
      Matched D (pairing T ⊤ ⊤) x s (endpoint B n.x) (endpoint B p.x) ∧
      Matched D (pairing T ⊤ ⊤) y s' (endpoint B n.y) (endpoint B p.y)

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
  ∃ T : Set (Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac), Closed D T ∧
    ∀ s, Split D T σ.key C.key (jac ρ d)
      (Finset.univ.filter fun j => C.row.label j = (ρ,d)) s (project C.row.f s)

end StarPrincipalRow

/-- Construct the closed row of stable factors and ordinary transfer data. -/
def StarPrincipalRowStatement : Prop :=
  StarPrincipalTestsStatement.{t,v,k,i,g,r,o,a,w,z,b} →
  MixedStableFixedStatement.{t,v,k,i,g,r,o,a,z,b} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)), L.ComponentTemperedInput G →
    let B := L.table K
    (∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    ∀ {W : Type w} [DecidableEq W] (M : TableLabels B W)
      (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
      {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d),
      StarPrincipalRow.Row.{t,v,k,i,g,r,o,a,w,z,b} (L.transfer K) M G.degree jac C →
      StarDistributionTable.Row.{t,v,k,i,g,r,o,a,w,z} (L.transfer K) M G.degree jac C

end Langlands.Endoscopy.CoTempered
