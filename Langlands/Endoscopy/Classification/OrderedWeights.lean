import Langlands.Endoscopy.Classification.OrderedStrict
import Langlands.Endoscopy.Classification.OrderedCosets

/-! # Coefficients of the contributing rational classes on ordered cosets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis PrincipalCuts Filter
open scoped Classical TensorProduct
universe u v w i g r o a

namespace LocalGroup
attribute [local instance high] LocalGroup.conjugation

/-- Evaluate the coefficients of a measured row on vector-valued labels. -/
def Measured.vector {L G : LocalGroup.{g}} {ι : G.X → L.X} {R : L.ConjugacyRow}
    (A : Measured G ι R) {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : Orbit G 1 → V) : V :=
  ∑ j, ((R.term j).weight / ((A.orbit j).discriminant : ℂ)) • v (A.orbit j)

namespace Cut
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    (K : OpenSubgroup H.toSubgroup) (z h : C.M)

/-- A symbol for either side of the correspondence, with a distinguished zero. -/
abbrev Symbol := Option (Orbit (L.acted H) 1 ⊕ Orbit C.leviGroup 1)

/-- Identify missing classes with zero and each contributing Levi class with
the ambient classes corresponding to it. -/
def incidence : C.Symbol → C.Symbol → Prop
  | some (.inl x), none =>
    ¬ x.Intersects ((fun m => C.chart.i (z * m)) '' {m : C.M | m * h⁻¹ ∈ C.descent.level K})
  | some (.inr y), none =>
    ¬ y.Intersects {m : C.M | m * h⁻¹ ∈ C.descent.level K}
  | some (.inl x), some (.inr y) =>
    y.Intersects {m : C.M | m * h⁻¹ ∈ C.descent.level K} ∧ C.descent.Corresponds z h x y
  | _, _ => False

abbrev Coefficients := Quot (C.incidence K z h) →₀ ℂ

/-- Subtraction at the zero symbol makes the image of every missing class zero. -/
def column (s : C.Symbol) : C.Coefficients K z h :=
  Finsupp.single (Quot.mk _ s) 1 - Finsupp.single (Quot.mk _ none) 1

def ambientWeights {R : L.ConjugacyRow} (A : Ambient H R) : C.Coefficients K z h :=
  A.vector fun x => C.column K z h (some (.inl x))

def leviWeights {R : C.leviGroup.ConjugacyRow} (A : OnLevi C R) : C.Coefficients K z h :=
  A.vector fun y => C.column K z h (some (.inr y))

end Cut
end LocalGroup

namespace PacketTable.Transfers
open LocalGroup
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

namespace OrderedCuts
variable (Y : OrderedCuts D x s)

/-- Measured presentations for all the rows in a single cut. -/
structure Presentations (p : Y.P) where
  source : ∀ δ, Ambient (B.acting x s) (Y.groupOrbits.source δ)
  pos : ∀ δ, Ambient (B.acting (D.choice x s).pos.key 0) (Y.groupOrbits.pos δ)
  neg : ∀ δ, Ambient (B.acting (D.choice x s).neg.key 0) (Y.groupOrbits.neg δ)
  levi : ∀ z γ, OnLevi (Y.ambient.cut p) ((Y.leviOrbits p z).source γ)
  positive : ∀ z γ, OnLevi (Y.pos.cut (Y.rows.target p z).1) ((Y.leviOrbits p z).pos γ)
  negative : ∀ z γ, OnLevi (Y.neg.cut (Y.rows.target p z).2) ((Y.leviOrbits p z).neg γ)

/-- Compare the finite coefficient vectors for strict cosets. On the ordered
product the two classes enter jointly, through a pure tensor. -/
def WeightDescent (p : Y.P) : Prop :=
  let C := Y.ambient.cut p
  let P := fun z => Y.pos.cut (Y.rows.target p z).1
  let N := fun z => Y.neg.cut (Y.rows.target p z).2
  ∃ (A : Y.Presentations p)
    (b : Subgroup.center C.M) (d : ∀ z, Subgroup.center (P z).M)
    (e : ∀ z, Subgroup.center (N z).M) (χ : Y.rows.Weyl p → ℂˣ)
    (c : ∀ z, ℕ → Y.groupOrbits.Regular → (Y.leviOrbits p z).Regular →₀ ℂ),
    b.val ∈ C.leviGroup.identity ∧
    (∀ f, Y.Supported p f → ∃ T : C.Level b f,
      IsCompact {m : C.M | m.val ∈ T.K} ∧ (∀ u ∈ T.K, u.val ∈ (B.group x).identity) ∧
      ∀ m, f m ≠ 0 → ∀ᶠ n in atTop, C.StrictCoset T.K (b.val ^ n) m ∧
        ∀ δ, C.ambientWeights T.K (b.val ^ n) m (A.source δ) =
          ∑ z, (χ z : ℂ) ^ n • (c z n δ).sum fun γ w =>
            w • C.leviWeights T.K (b.val ^ n) m (A.levi z γ)) ∧
    (∀ z (f : SchwartzBruhat (P z).M) (h : SchwartzBruhat (N z).M),
      ∃ (T : (P z).Level (d z) f) (U : (N z).Level (e z) h),
        IsCompact {m : (P z).M | m.val ∈ T.K} ∧ IsCompact {m : (N z).M | m.val ∈ U.K} ∧
        ∀ m l, f m ≠ 0 → h l ≠ 0 → ∀ᶠ n in atTop,
          (P z).StrictCoset T.K ((d z).val ^ n) m ∧ (N z).StrictCoset U.K ((e z).val ^ n) l ∧
          ∀ δ, (P z).ambientWeights T.K ((d z).val ^ n) m (A.pos δ) ⊗ₜ[ℂ]
            (N z).ambientWeights U.K ((e z).val ^ n) l (A.neg δ) =
              (c z n δ).sum fun γ w => w •
                ((P z).leviWeights T.K ((d z).val ^ n) m (A.positive z γ) ⊗ₜ[ℂ]
                 (N z).leviWeights U.K ((e z).val ^ n) l (A.negative z γ)))

end OrderedCuts

/-- Evaluate the finite coefficient identities using the strict coset comparison. -/
def OrderedWeightsStatement : Prop :=
  Descent.StrictOrbitStatement.{g,g} → OrderedStrictStatement.{g} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s) (p : Y.P),
    Y.WeightDescent p → Y.CosetDescent p

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
