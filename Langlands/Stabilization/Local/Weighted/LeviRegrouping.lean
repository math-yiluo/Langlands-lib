import Langlands.Stabilization.Local.Weighted.EndoscopicIndex
import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # Projecting endoscopic parameters to intermediate Levi spaces -/

noncomputable section
open Classical

universe w x y

namespace Langlands.Stabilization.Local.Weighted

/-- Parameter projection in MW II.2.5–6. `T` indexes the ambient parameters,
`L` the proper Levi spaces and `U l` the parameters at `l`. The two sets of
center indices are those entering `endoscopicFactor`. -/
structure LeviProjection (L : Type w) (T : Type x) (U : L → Type y) where
  project : ∀ l, T → U l
  ambientElliptic : T → Prop
  ambientIndex : T → ℕ
  leviElliptic : ∀ l, U l → Prop
  leviIndex : ∀ l, U l → ℕ

namespace LeviProjection

variable {L : Type w} {T : Type x} {U : L → Type y} (D : LeviProjection L T U)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Contribution of one ambient parameter, extending by zero when the
projected parameter does not give an elliptic intermediate datum. -/
def column [Fintype L] (m : ℕ) (X : T → L → V) (t : T) : V :=
  endoscopicFactor (D.ambientElliptic t) m (D.ambientIndex t) •
    ∑ l, if D.leviElliptic l (D.project l t) then X t l else 0

/-- Sum over all lifts of a Levi parameter. The numerator of the coefficient
is now the center index at this Levi. -/
def fiber [Fintype T] (X : T → L → V) (l : L) (u : U l) : V :=
  ∑ t with D.project l t = u,
    endoscopicFactor (D.ambientElliptic t) (D.leviIndex l u) (D.ambientIndex t) • X t l

/-- The sum at `l`, applied in particular to the transferred lower germs. -/
def lower [∀ l, Fintype (U l)] (m : ℕ) (l : L) (h : U l → V) : V :=
  ∑ u, endoscopicFactor (D.leviElliptic l u) m (D.leviIndex l u) • h u

end LeviProjection
end Langlands.Stabilization.Local.Weighted
