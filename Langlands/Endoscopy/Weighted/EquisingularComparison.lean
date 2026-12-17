import Langlands.Endoscopy.Weighted.OrbitalGerm
import Langlands.Endoscopy.Weighted.WeightedForms

/-! # Comparison of the two weighted Shalika expansions -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w
variable {A B : Tests.{u,v}}

/-- The central coset of a representative, as a preimage for left Haar measure. -/
def Auxiliary.cell (D : Auxiliary B) (x : D.C) : Set D.C :=
  (fun z => x⁻¹ * z) ⁻¹' (D.measure.K : Set D.C)

/-- A finite family of disjoint central cosets. -/
def Auxiliary.DisjointCells (D : Auxiliary B) (P : Finset D.C) : Prop :=
  (P : Set D.C).Pairwise fun x y => Disjoint (D.cell x) (D.cell y)

/-- The unweighted integrand is constant on the chosen cosets and zero outside. -/
def Auxiliary.Resolves (D : Auxiliary B) (P : Finset D.C) (δ : Dist B) : Prop :=
  (∀ x ∈ P, ∀ z ∈ D.cell x, D.ordinary.r (D.atCenter z δ) = D.ordinary.r (D.atCenter x δ)) ∧
  ∀ z, (∀ x ∈ P, z ∉ D.cell x) → D.ordinary.r (D.atCenter z δ) = 0

/-- The central average as a finite sum of volume-one contributions. -/
def CentralSumStatement : Prop :=
  ∀ (B : Tests.{u,v}) (D : Auxiliary B) (P : Finset D.C), D.DisjointCells P →
    ∀ δ, D.Resolves P δ → D.average δ =
      ∑ x ∈ P, (↑(D.χ x) : ℂ)⁻¹ * D.ordinary.r (D.atCenter x δ)

/-- The diagonal germ and the germs with target a strictly larger Levi. -/
structure LeviGerms (A : Tests.{u,v}) where
  diagonal : Module.End ℂ (Dist A)
  Larger : Type
  [finite : Fintype Larger]
  target : Larger → Tests.{u,v}
  form : ∀ i, Ordinary (target i)
  germ : ∀ i, Dist A →ₗ[ℂ] Dist (target i)

attribute [instance] LeviGerms.finite

/-- The sum in II.4.5(1) with its diagonal removed. -/
def LeviGerms.remainder (H : LeviGerms A) : Form A :=
  ∑ i, (H.form i).r.comp (H.germ i)

def LeviGerms.Expands (H : LeviGerms A) (D : Ordinary A) (L : Filter A.Index) : Prop :=
  IsGerm A L H.diagonal ∧ ∀ᶠ i in L,
    D.r (A.eval i) = D.r (H.diagonal (A.eval i)) + H.remainder (A.eval i)

/-- Vanishing of each larger Levi germ as a distribution. -/
def LeviGerms.Vanishes (H : LeviGerms A) (L : Filter A.Index) : Prop :=
  ∀ j, ∀ᶠ i in L, H.germ j (A.eval i) = 0

/-- Local data for applying the ordinary expansion on each translated lift. -/
structure LiftGerms (D : Auxiliary B) where
  points : Finset D.C
  nearClass : D.C → Filter D.aux.Index
  terms : D.C → LeviGerms D.aux

variable {D : Auxiliary B}

/-- Use the same cosets for nearby regular points and the distributions on
one semisimple support. The lifted regular distributions are locally supported
and their ordinary germs commute with the lift. -/
def LiftGerms.Expands (H : LiftGerms D) (L' : Filter B.Index) (V : Set B.Index)
    (g' : Module.End ℂ (Dist B)) : Prop :=
  D.DisjointCells H.points ∧
  (∀ τ ∈ geometricAt B L', D.Resolves H.points τ) ∧
  (∀ᶠ j in L', j ∈ V → D.Resolves H.points (B.eval j)) ∧
  ∀ x ∈ H.points,
    (H.terms x).Expands D.ordinary (H.nearClass x) ∧
    (∀ U ∈ H.nearClass x, ∀ᶠ j in L', j ∈ V →
      D.atCenter x (B.eval j) ∈ regularSpan D.aux U) ∧
    ∀ᶠ j in L', j ∈ V →
      (H.terms x).diagonal (D.atCenter x (B.eval j)) = D.atCenter x (g' (B.eval j))

def LiftGerms.remainder (H : LiftGerms D) : Form B :=
  ∑ x ∈ H.points, (↑(D.χ x) : ℂ)⁻¹ • ((H.terms x).remainder.comp (D.atCenter x))

/-- Common ordinary and stable germ data for one pair of geometric supports. -/
structure LocalComparison (A : Tests.{u,v}) (E : Tower.{u,v,w} B) where
  ordinary : LeviGerms A
  stable : Module.End ℂ (Dist B)
  lifted : ∀ n, LiftGerms (E.data n)

variable {E : Tower.{u,v,w} B}

def LocalComparison.Expands (H : LocalComparison A E) (R : Ordinary A)
    (L : Filter A.Index) (L' : Filter B.Index) (V : Set B.Index) : Prop :=
  H.ordinary.Expands R L ∧ IsGerm B L' H.stable ∧
  ∀ n, (H.lifted n).Expands L' V H.stable

def LocalComparison.Vanishes (H : LocalComparison A E) (L : Filter A.Index) : Prop :=
  H.ordinary.Vanishes L ∧ ∀ n, ∀ x ∈ (H.lifted n).points,
    ((H.lifted n).terms x).Vanishes ((H.lifted n).nearClass x)

/-- Proper Levi contributions propagated through stable subtraction. -/
def LocalComparison.stableRemainder (H : LocalComparison A E) (n : E.Node) : Form B :=
  (H.lifted n).remainder - ∑ j : E.Proper n,
    (E.weight n j : ℂ) • H.stableRemainder (E.child n j)
termination_by E.dim n
decreasing_by exact E.decreases _ _

/-- Endoscopic sum of the stable remainders. -/
def LocalComparison.endoscopicRemainder {I : Type w} [Fintype I]
    (H : LocalComparison A E) (root : I → E.Node) (weight : I → ℚ) : Form B :=
  ∑ i, (weight i : ℂ) • H.stableRemainder (root i)

/-- Expansion at each node and the equisingular simplification of II.4.5(2). -/
def StableExpansionStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (R : Ordinary A) (E : Tower.{u,v,w} B) (H : LocalComparison A E)
    (L : Filter A.Index) (L' : Filter B.Index) (V : Set B.Index), H.Expands R L L' V →
    ∀ n, (∀ᶠ j in L', j ∈ V → E.s n (B.eval j) =
      E.s n (H.stable (B.eval j)) + H.stableRemainder n (B.eval j)) ∧
    (H.Vanishes L → ∀ᶠ j in L', j ∈ V → E.s n (B.eval j) = E.s n (H.stable (B.eval j)))

/-- Comparison on an arbitrarily close regular lift, before and after vanishing. -/
def RegularComparisonStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (R : Ordinary A) (E : Tower.{u,v,w} B)
    (I : Type w) [Fintype I] (root : I → E.Node) (weight : I → ℚ)
    (m : Matching A B) (T : A.Q →ₗ[ℂ] B.Q), m.IsTransfer T →
    (∀ j : m.regular, E.rE root weight (B.eval j.val) = R.transferred T (B.eval j.val)) →
    ∀ (L : Filter A.Index) (L' : Filter B.Index)
      [FiniteDimensional ℂ (LocalTests A L)] [FiniteDimensional ℂ (LocalTests B L')],
      RowsNear m L L' → Detects B L' m.regular →
      ∀ H : LocalComparison A E, H.Expands R L L' m.regular →
      ∀ τ ∈ geometricAt B L',
        (∀ U ∈ L', ∃ δ ∈ regularSpan B (U ∩ m.regular), H.stable δ = τ ∧
          H.ordinary.diagonal (T.dualMap δ) = T.dualMap τ ∧
          E.rE root weight τ - R.transferred T τ =
            H.ordinary.remainder (T.dualMap δ) - H.endoscopicRemainder root weight δ) ∧
        (H.Vanishes L → E.rE root weight τ = R.transferred T τ)

/-- Local comparison needed for MW II.4.5(3). -/
def EquisingularComparisonStatement : Prop :=
  CentralSumStatement.{u,v} ∧ StableExpansionStatement.{u,v,w} ∧
    RegularComparisonStatement.{u,v,w}

end Langlands.Endoscopy.Weighted.Unramified
