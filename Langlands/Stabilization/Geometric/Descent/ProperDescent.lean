import Langlands.Stabilization.Geometric.Descent.ProperRows
import Langlands.Stabilization.Geometric.Descent.StableReduction
import Langlands.Stabilization.Geometric.Descent.StableOrbitPeriod
import Langlands.Stabilization.Geometric.Descent.TamagawaIso

/-! # Auxiliary stable descent in the proper contribution -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ}
    {ha : A ∈ W.cases} {x : ↥(properRows A a)}

/-- Outer automorphisms of the specified global datum, before localization. -/
abbrev Out (x : ↥(properRows A a)) :=
  letI := A.C.proper.reps.group
  letI := A.C.proper.reps.topology
  letI := A.C.proper.reps.localGroup
  letI := A.C.proper.reps.localTopology
  (A.C.proper.reps.datum x.val.val.1.1).datum.Out

/-- Present the actual auxiliary label with central data given by the
 kernel of the chosen extension. The second extension is the one used
 to reduce stable descent for that auxiliary. -/
structure Model (ha : A ∈ W.cases) (x : ↥(properRows A a)) where
  χ : (aux x).extension.globalKernel.Character
  U : GeometricTests χ A.V
  D : DistributionBasis χ A.V U
  H : GlobalKGroup F
  r : GlobalCentralExtension H (aux x).base
  ξ : r.globalKernel.Character
  V : GeometricTests ξ A.V
  E : DistributionBasis ξ A.V V
  l : GlobalCentralExtension H (aux x).H
  transport : EllipticTransport M D E
  Z : ZExtensionReduction (q := (aux x).extension) (r := r) l transport
  e : D.ΔE
  elliptic : e ∈ (transport.left W.b).Δell
  admissible : D.admissibleΔE e
  B : StableBase (q := (aux x).extension) D e
  Y : StableSum W (transport.left W.b) B
  R : QuotientChoices (aux x).base
  identifies : (⟨⟨(aux x).H, (aux x).extension.globalKernel, χ, A.V, U, D, transport.left W.b⟩,
    rfl, (aux x).quasiSplit, ⟨e, B.stable⟩, elliptic, admissible⟩ : StableLeviLabel F A.V) = label ha x

namespace Model

variable (X : Model ha x) (I : Set (EllipticCase.{0,0,0,0} F))

/-- Inputs of the stable reduction for the auxiliary, split according
 to centrality in its own quotient. -/
structure Reduction : Prop where
  central : CentralΔE (aux x).extension X.D X.e → Nonempty X.Y.CentralData
  other : ¬ CentralΔE (aux x).extension X.D X.e →
    (∀ i, (X.H.component i).derivedDimension = ((aux x).H.component (X.l.index i)).derivedDimension) ∧
    ∃ L : StableExtension X.Z X.Y,
      Nonempty (L.upper.NoncentralData (strictCases X.H I) X.R) ∧
      (Nonempty (X.Y.QuotientComparison X.R) ∨ Nonempty (L.upper.QuotientComparison X.R))

variable {I}

theorem coefficient : (label ha x).coeff = (X.transport.left W.b).bEll (aux x).quasiSplit X.e :=
  congrArg StableLeviLabel.coeff X.identifies.symm

/-- The proper representative enters with the order of its actual outer
 group and the quotient of the two ambient arithmetic factors. -/
structure Normalized {i : A.G.Index} (b : Choice F (A.G.component i).G) : Prop where
  finite : Finite (Out x)
  weight : A.C.weight x.val = (Nat.card (Out x) : ℂ)⁻¹ * (tamagawaFactor b : ℂ) *
    (tamagawaFactor (X.R.ambient ((aux x).extension.index X.B.i)) : ℂ)⁻¹

abbrev Lifts := {d : X.B.Fibre // (X.Y.rep d).indicator ≠ 0}

variable (d : X.Lifts)

abbrev row := X.Y.term d.val d.property

abbrev components := StableComponents
  ((aux x).base.component ((aux x).extension.index X.B.i)).reductive (X.Y.rep d.val).image

abbrev neutral := X.R.neutral ((aux x).extension.index X.B.i) (X.Y.rep d.val).image
  (X.Y.rep d.val).matchesAt.1

variable {i : A.G.Index} (b : Choice F (A.G.component i).G)

/-- Individual summand after cancellation of the auxiliary ambient factor.
 The innermost index runs through distinct elements of the global orbit. -/
def summand (u : ↥(X.row d).indices) : ℂ :=
  (Nat.card (Out x) : ℂ)⁻¹ * (tamagawaFactor b : ℂ) * (tamagawaFactor (X.neutral d) : ℂ)⁻¹ *
    (Nat.card (X.components d) : ℂ)⁻¹ * (X.row d).coefficient u * transfer x

variable {b}

include X in
theorem cancel_weight (h : X.Normalized b) :
    A.C.weight x.val * X.R.ratio (X.Y.rep d.val).sectionAt =
      (Nat.card (Out x) : ℂ)⁻¹ * (tamagawaFactor b : ℂ) * (tamagawaFactor (X.neutral d) : ℂ)⁻¹ := by
  have hr : X.R.ratio (X.Y.rep d.val).sectionAt =
      (tamagawaFactor (X.R.ambient ((aux x).extension.index X.B.i)) : ℂ) *
        (tamagawaFactor (X.neutral d) : ℂ)⁻¹ := dite_eq_left (X.Y.rep d.val).matchesAt.1
  rw [h.weight, hr, mul_assoc, ← mul_assoc _ (tamagawaFactor _ : ℂ),
    inv_mul_cancel₀ (tamagawaFactor_ne_zero _), one_mul]

theorem expand_lift (h : X.Normalized b) :
    A.C.weight x.val * X.Y.quotientSummand X.R d.val * transfer x =
      ∑ u : ↥(X.row d).indices, X.summand d b u := by
  have hi : (X.Y.rep d.val).indicator = 1 :=
    ite_eq_left ((stableIndicator_ne_zero_iff _ _ _).mp d.property)
  rw [StableSum.quotientSummand, dite_eq_left d.property, hi, one_mul, ← mul_assoc,
    X.cancel_weight d h, (X.row d).inner_eq, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rfl

/-- Insert the auxiliary quotient formula, removing precisely the
 classes whose indicators vanish. -/
theorem expand (h : X.Normalized b) (hf : X.Y.QuotientFormula X.R) :
    term ha x = ∑ᶠ d : X.Lifts, ∑ u : ↥(X.row d).indices, X.summand d b u := by
  unfold term
  rw [X.coefficient, hf.2, mul_finsum, finsum_mul]
  rw [← finsum_emb_domain' (Subtype.val_injective (p := fun d => (X.Y.rep d).indicator ≠ 0))
    (fun d : X.Lifts => ∑ u : ↥(X.row d).indices, X.summand d b u)]
  apply finsum_congr
  intro y
  split_ifs with hy
  · rw [← X.expand_lift _ h, hy.choose_spec]
  · have hz : ¬ (X.Y.rep y).indicator ≠ 0 := fun hn => hy ⟨⟨y, hn⟩, rfl⟩
    rw [StableSum.quotientSummand, dite_eq_right hz, mul_zero, zero_mul]

end Model

/-- Proper contribution after applying (2.9) on each earlier group.
 The sums are still in the order of the original stable labels. -/
theorem expansion (hs : StableReductionStatement) (ht : InvariantLeviTransportStatement)
    (hdim : DescendantDimensionStatement.{0}) {I : Set (EllipticCase.{0,0,0,0} F)}
    (ih : InductionHypothesis A.G I) {i : A.G.Index} (b : Choice F (A.G.component i).G)
    (X : ∀ x : ↥(properRows A a), Model ha x)
    (h : ∀ x, (X x).Normalized b) (hr : ∀ x, (X x).Reduction I) :
    properCoordinate A.C a = ∑ᶠ x : ↥(properRows A a), ∑ᶠ d : (X x).Lifts,
      ∑ u : ↥((X x).row d).indices, (X x).summand d b u := by
  rw [sum ha]
  apply finsum_congr
  intro y
  apply (X y).expand (h y)
  exact (hs ht hdim W (X y).l (X y).transport (X y).Z I (X y).R (induction ha y ih)
    (X y).e (X y).elliptic (X y).admissible (X y).B (X y).Y (hr y).central (hr y).other).2

end Langlands.Stabilization.Geometric.Descent.ProperRow
