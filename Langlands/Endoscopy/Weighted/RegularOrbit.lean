import Langlands.Endoscopy.Weighted.PairedOrbit

/-! # Regularity, filtration and fixed orbits -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {D : BasedDatum} {S : Set D.I} {K k : Type*} [Field K] [Field k]

/-- Regular with respect to every ambient root, even on a proper Levi quotient. -/
def ToralOrbit.Regular (o : ToralOrbit D S K) : Prop :=
  ∃ X, toralOrbit S X = o ∧ ToralRegular X

/-- The filtration condition imposed on all integral character coordinates. -/
def ToralOrbit.InPiece (P : GradedField K k) (r : ℚ) (o : ToralOrbit D S K) : Prop :=
  ∃ X, toralOrbit S X = o ∧ ∀ x, X x ∈ P.piece r

/-- Every representative returns to the same orbit after the indicated change. -/
def ToralOrbit.IsFixedBy (a : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (o : ToralOrbit D S K) : Prop :=
  ∀ X, toralOrbit S X = o → toralOrbit S (changePoint a s X) = o

/-- The fixed point test for a label, allowing a different change of values at each depth. -/
def LabelOrbit.IsFixedBy (a : D.X ≃ₗ[ℤ] D.X) (s : ℚ → k →ₗ[ℤ] k) (z : LabelOrbit D S k) : Prop :=
  ∀ l, labelOrbit S l = z → labelOrbit S (changeLabel a s l) = z

/-- The point and label equivalences restrict to the relevant fixed loci, and
the point equivalence detects regularity and all filtration bounds. -/
def RegularOrbitStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {K k : Type*} [Field K] [Field k] (P : GradedField K k)
    (hK : ToralUnits ψ K) (hk : ToralUnits ψ k) : Prop :=
  ∀ j f, MapsToralOrbits M hK j → MapsLabelOrbits M hk f →
    (∀ o, o.Regular ↔ (j o).Regular) ∧
    (∀ r o, o.InPiece P r ↔ (j o).InPiece P r) ∧
    (∀ γ s o, o.IsFixedBy (ρ.first γ).weightEquiv s ↔ (j o).IsFixedBy (ρ.second γ).weightEquiv s) ∧
    (∀ γ s z, z.IsFixedBy (ρ.first γ).weightEquiv s ↔ (f z).IsFixedBy (ρ.second γ).weightEquiv s)

end Langlands.Endoscopy.Weighted
