import Langlands.Endoscopy.Classification.OrderedLevi
import Langlands.HarmonicAnalysis.GroupAction

/-! # Positive translates and the ordered Jacquet comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet HarmonicAnalysis Filter
open scoped Classical
universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

/-- Transfer on the supported tests paired with ordered tensors at the chosen keys. -/
def SpectralPair (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I)
    (v : B.S.Irr (B.P x).group →₀ ℂ)
    (vp : B.S.Irr (B.P (D.choice x s).pos.key).group →₀ ℂ)
    (vn : B.S.Irr (B.P (D.choice x s).neg.key).group →₀ ℂ) : Prop :=
  ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t →
    B.S.realize _ v f = B.S.realize _ vp (OrderedCuts.left t) * B.S.realize _ vn (OrderedCuts.right t)

namespace OrderedCuts
variable (Y : OrderedCuts D x s)

def jacquetPair (j : Y.Q × Y.R)
    (vp : B.S.Irr (B.P (D.choice x s).pos.key).group →₀ ℂ)
    (vn : B.S.Irr (B.P (D.choice x s).neg.key).group →₀ ℂ) : Distribution (Y.PairSpace j) :=
  Distribution.tensor (Y.pos.levi j.1 vp) (Y.neg.levi j.2 vn)

/-- A linear choice of matching Levi tests is required only on the indicated component. -/
def SmoothTransfer : Prop :=
  ∀ p z, ∃ T : SchwartzBruhat (Y.ambient.cut p).M →ₗ[ℂ] Y.PairTest (Y.rows.target p z),
    ∀ h, Y.Supported p h → (Y.leviOrbits p z).Matches h (T h)

/-- Geometric lifting and character comparison for large central powers.
The lifts work independently of the virtual characters. The trace bounds may
depend on those characters. -/
def Lifts : Prop :=
  ∀ p h, Y.Supported p h → ∀ k : ∀ z, Y.PairTest (Y.rows.target p z),
    (∀ z, (Y.leviOrbits p z).Matches h (k z)) →
    ∃ (b : Subgroup.center (Y.ambient.cut p).M)
      (d : ∀ z, Subgroup.center (Y.PairSpace (Y.rows.target p z)))
      (χ : Y.rows.Weyl p → ℂˣ) (N : ℕ → ℕ)
      (f : ∀ n, Fin (N n) → B.S.Test (B.P x).group) (t : ∀ n, Fin (N n) → (D.E x s).Tests),
      (∀ᶠ n in atTop, ∀ j, B.S.Support (B.P x) s (f n j) ∧
        Y.groupOrbits.Matches (f n j) (pair (t n j))) ∧
      (∀ v, ∀ᶠ n in atTop,
        Y.ambient.levi p v (GroupAction.leftTests (b.val ^ n) h) =
          ∑ j, B.S.realize _ v (f n j)) ∧
      (∀ vp vn, ∀ᶠ n in atTop,
        ∑ z, (χ z : ℂ) ^ n * Y.jacquetPair (Y.rows.target p z) vp vn
            (GroupAction.leftTests ((d z).val ^ n) (k z)) =
          ∑ j, B.S.realize _ vp (left (t n j)) * B.S.realize _ vn (right (t n j)))

/-- The unsigned normalized Jacquet comparison, one row at a time. -/
def Jacquet : Prop :=
  ∀ v vp vn, D.SpectralPair x s v vp vn → ∀ p,
    ∃ U : Y.rows.Weyl p → Distribution (Y.ambient.cut p).M,
      (∀ z, Y.IsTransfer p z (Y.jacquetPair (Y.rows.target p z) vp vn) (U z)) ∧
      ∀ h, Y.Supported p h → Y.ambient.levi p v h = ∑ z, U z h

end OrderedCuts

/-- Criterion for the Jacquet comparison using smooth transfer and lifts
of the translated tests, with no condition involving an Aubert sum. -/
def OrderedJacquetStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s),
    Y.Realizes → Y.SmoothTransfer → Y.Lifts → Y.Jacquet

end Langlands.Endoscopy.Classification.PacketTable.Transfers
