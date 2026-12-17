import Langlands.Endoscopy.Weighted.RegularSupport

/-! # Reindexing the two weighted descent sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w l k

variable {T : Type u} {B : Type v} {Λ : Type l} [CommGroup T] [CommGroup B]

/-- The stable descent coefficient `e` of §5.6. The denominator is
the index of the ambient fixed centre in the intersection. -/
def stableDescentCoeff (d : ℝ) (Z ZM ZL : Subgroup T) : ℝ :=
  d / (Z.relIndex (ZL ⊓ ZM) : ℝ)

/-- The sum I of §6.2 before the restriction to nonzero determinants. -/
def barredDescentSum [Fintype Λ] (barred : Λ → EndoscopicLifts B)
    [∀ L, Fintype (barred L).inducedElliptic] (dI : Λ → ℝ)
    (s : ∀ L, (barred L).inducedElliptic → ℂ) : ℂ :=
  ∑ L, (dI L : ℂ) * endoscopicRegularSum (barred L) (s L)

/-- The sum J of §6.2. The Levi type and its centre vary with the lift. -/
def epsilonDescentSum (D : EndoscopicLifts T) [Fintype D.inducedElliptic]
    (ε : D.toLiftCoset.Lift → Type k) [∀ q, Fintype (ε q)]
    (dJ : ∀ q, ε q → ℝ) (Z : ∀ q, ε q → Subgroup T)
    (s : ∀ q : D.inducedElliptic, ε q.val → ℂ) : ℂ :=
  endoscopicRegularSum D fun q =>
    ∑ L, (stableDescentCoeff (dJ q.val L) (D.induced q.val) D.M' (Z q.val L) : ℂ) * s q L

/-- The change of indices from (13) to (16). `C` is the common parameter
set and `n L` the size of a fibre over the barred Levi `L` and a lift. -/
def DescentReindexStatement : Prop :=
  ∀ {T : Type u} {B : Type v} {Λ : Type l} {C : Type w}
    [CommGroup T] [CommGroup B] [Fintype Λ] [Fintype C]
    (D : EndoscopicLifts T) [Fintype D.inducedElliptic]
    (barred : Λ → EndoscopicLifts B) [∀ L, Fintype (barred L).inducedElliptic]
    (ε : D.toLiftCoset.Lift → Type k) [∀ q, Fintype (ε q)]
    (dI : Λ → ℝ) (dJ : ∀ q, ε q → ℝ) (Z : ∀ q, ε q → Subgroup T)
    (n : Λ → ℕ)
    (eI : C → Σ L : Λ, {_p : (barred L).inducedElliptic // dI L ≠ 0})
    (eJ : C → Σ q : D.inducedElliptic, {L : ε q.val // dJ q.val L ≠ 0}),
    Function.Surjective eI → (∀ p, Nat.card {x : C // eI x = p} = n p.1) →
    Function.Bijective eJ →
    ∀ (sI : ∀ L, (barred L).inducedElliptic → ℂ)
      (sJ : ∀ q : D.inducedElliptic, ε q.val → ℂ),
      (barredDescentSum barred dI sI =
        ∑ x : C, let L := (eI x).1
                 let p := (eI x).2.val
                 ((dI L * ((barred L).coefficient p : ℝ) / n L : ℝ) : ℂ) * sI L p) ∧
      epsilonDescentSum D ε dJ Z sJ =
        ∑ x : C, let q := (eJ x).1
                 let L := (eJ x).2.val
                 (((D.coefficient q : ℝ) * stableDescentCoeff (dJ q.val L)
                   (D.induced q.val) D.M' (Z q.val L) : ℝ) : ℂ) * sJ q L

end Langlands.Endoscopy.Weighted
