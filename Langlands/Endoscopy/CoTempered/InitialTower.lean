import Langlands.Endoscopy.CoTempered.InitialCut
import Langlands.Endoscopy.CoTempered.StarJacquetAction

/-! # Degree bounds in reconstruction from the negative Jacquet word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR Finsupp InitialPacking
open scoped Classical

universe t v k i g r o w u l

namespace InitialTower
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} {J : TableJacquetData B E W} {Λ : Type l}

/-- Full exponent-zero inductions along the Levis of the Jacquet data.
For each class choose families, allowing a restriction on degree parity. -/
structure System (J : TableJacquetData B E W) where
  tower : J.Tower
  cap : ℕ
  A : W → Module.End ℕ (TableIrr B →₀ ℕ)
  useAt : W → Index (Quadratic V) → Prop
  stable : ∀ b G H, G.SameFamily H → G.degree % 2 = H.degree % 2 → (useAt b G ↔ useAt b H)
  levi : ∀ b (x y : TableIrr B), useAt b (B.index x.1) → A b (single x 1) y ≠ 0 →
    J.levi y.1 (J.rank b) x.1 ≠ none

/-- Restrict by the standard degree of the group of the irreducible label. -/
def data (R : System J) (b : W) : InitialCut.Data (TableIrr B) where
  A := R.A b
  eligible x := R.useAt b (B.index x.1)
  degree x := (B.index x.1).degree
  cap := R.cap
  step := 2 * J.rank b
  raises := by
    intro x y hx hy
    have hl := R.levi b x y hx hy
    have hd := R.tower.degree _ _ _ hl
    exact ⟨(R.stable b _ _ (R.tower.family _ _ _ hl) (by omega)).mpr hx,hd⟩

/-- A standard parabolic with classical factor `K` in `H` stays in the
same family and degree parity and does not increase standard degree. -/
def StandardLevi (B : PacketTable.{t,v,k,i,g,max g r,o} K) (S : StandardModules.{g,max g r,l} Λ) : Prop :=
  ∀ (H K : B.C.G) M, S.Induced (B.Y.group H) (B.Y.group K) M →
    (B.index H).SameFamily (B.index K) ∧ ∃ m, (B.index H).degree = (B.index K).degree + 2 * m

/-- The route and degree of each constituent of the Jacquet word, the
restriction of the ordered models and commutation on the retained space. -/
structure Comparison (R : System J) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) : Prop where
  route : ∀ b k y (q p : TableIrr B), ascentJacquet N b k y (single q 1) p ≠ 0 →
    J.Reaches b q.1 (k + y) p.1 ∧
    (B.index q.1).degree = (B.index p.1).degree + (k + y) * (2 * J.rank b) ∧
    (R.useAt b (B.index q.1) ↔ R.useAt b (B.index p.1))
  models : ∀ {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W), StandardLevi B S →
    ∀ b k y (q p : TableIrr B), R.useAt b (B.index q.1) → (B.index q.1).degree ≤ R.cap →
      ascentJacquet N b k y (single q 1) p ≠ 0 → Models S f N R.A q p b k y →
      Nonempty (Models S f N (fun c => InitialCut.retained (data R c)) q p b k y)
  commute : ∀ b (a : Equiv.Perm (TableIrr B)), (∀ x, (a x).1 = x.1) →
    AubertDerivative a (R.A b) (R.A b) →
    AubertDerivative a (InitialCut.retained (data R b)) (InitialCut.retained (data R b))
  family : ∀ [DecidableEq W] (T : JacquetTable B W),
    (∀ x : TableOcc B, x.key.G.degree ≤ R.cap) → ∀ b (σ : TableOcc B), R.useAt b σ.key.G →
    ∀ x : (T.familySpectrum σ).Rep, (data R b).eligible x.val.code ∧ (data R b).degree x.val.code ≤ R.cap

end InitialTower

open InitialTower

/-- The degree bounds needed to pass from full induction to retained
induction in the ordered models follow from the actual Jacquet supports. -/
def InitialTowerStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} {J : TableJacquetData B E W} (R : System J)
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), J.Actual N →
    (∀ b, InitialCut.Laws (data R b)) → Comparison.{t,v,k,i,g,r,o,w,u,l} R N

end Langlands.Endoscopy.CoTempered
