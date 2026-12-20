import Langlands.Endoscopy.CoTempered.MixedLine
import Langlands.Endoscopy.CoTempered.DiagramRegularity
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Representation.Plancherel.NormalizedCompactPicture

/-! # Compact charts for the inductions of the standard-module diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel
open scoped NNReal

universe g r t

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]

/-- Normalized induction of unramified twists of a single Levi representation,
with an Iwasawa decomposition for the indicated compact open subgroup. -/
structure Series (S : Type t) (K : OpenSubgroup G) where
  D : Parabolic G
  closed : IsClosed (D.P : Set G)
  projection : Continuous D.split.projection
  compact : IsCompact (K : Set G)
  iwasawa : ∀ g : G, ∃ p : D.P, ∃ k : K, g = (p : G) * (k : G)
  A : SmoothRep.{0,g,r} ℂ D.M
  rank : ℕ
  ν : Fin rank → (D.M →* ℝ≥0ˣ)
  continuous : ∀ i, Continuous (ν i)
  χ : S → unramifiedCharacters ν

namespace Series
variable {S : Type t} {K : OpenSubgroup G} (Y : Series.{g,r,t} S K)

abbrev twisted (s : S) : SmoothRep.{0,g,r} ℂ Y.D.M :=
  Y.A.twist (Y.χ s).val.toMonoidHom (unramifiedCharacter_isOpen_ker Y.ν (Y.χ s))

/-- The half modulus and the inflation use the same parabolic as the Weyl integral. -/
def induced (s : S) : Inducing.{g,r} G where
  P := Y.D.P
  half := Y.D.half
  levi := SmoothRep.of ((Y.twisted s).representation.comp Y.D.split.projection)
    (isSmooth_comp _ Y.projection (Y.twisted s).isSmooth)

abbrev picture (s : S) :=
  unramifiedNormalizedInductionCompactEquiv Y.D.split K Y.D.closed Y.closed
    Y.compact Y.iwasawa Y.ν Y.continuous Y.projection (Y.χ s) Y.A

/-- Restrict to `K` and extend with the new transformation law. -/
def chart (s t : S) : (Y.induced s).Sec ≃ₗ[ℂ] (Y.induced t).Sec :=
  (Y.picture s).toLinearEquiv.trans (Y.picture t).toLinearEquiv.symm

theorem chart_self (s : S) (f : (Y.induced s).Sec) : Y.chart s s f = f :=
  (Y.picture s).toLinearEquiv.symm_apply_apply f

theorem chart_eval (s t : S) (f : (Y.induced s).Sec) (k : K) :
    (Y.chart s t f).1.1 (k : G) = f.1.1 (k : G) := by
  have h := (Y.picture t).toLinearEquiv.apply_symm_apply ((Y.picture s).toLinearEquiv f)
  exact congrArg (fun u : CompactInductionPicture Y.D.split K Y.A => u.1.1 k) h

theorem chart_act (s t : S) (k : K) (f : (Y.induced s).Sec) :
    Y.chart s t ((Y.induced s).act k.val f) = (Y.induced t).act k.val (Y.chart s t f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    ((Y.picture s).trans (Y.picture t).symm).toIntertwiningMap k f

/-- A map given by a fixed map on values over `K` is constant in the
compact charts, even when the two parabolics differ. -/
theorem chart_map (Z : Series.{g,r,t} S K)
    (J : ∀ s, (Y.induced s).act.IntertwiningMap (Z.induced s).act)
    (j : Y.A →ₗ[ℂ] Z.A) (hj : ∀ s f (k : K), (J s f).1.1 (k : G) = j (f.1.1 (k : G)))
    (s t : S) (f : (Y.induced s).Sec) :
    J t (Y.chart s t f) = Z.chart s t (J s f) := by
  apply (Z.picture t).toLinearEquiv.injective
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (J t (Y.chart s t f)).1.1 (k : G) = (Z.chart s t (J s f)).1.1 (k : G)
  rw [hj, Y.chart_eval, Z.chart_eval, hj]

variable {b : ℕ+} {n : ℕ}

/-- Trivialization over the full parameter space for the two paths. -/
def frame (Z : Series.{g,r,0} (Mixed.Parameters b n) K) : Mixed.Frame K Z.induced :=
  ⟨Z.chart 0, Z.chart_act 0⟩

end Series

variable {K : OpenSubgroup G}

/-- The three maps of one column. At compact arguments the inclusion acts
on values by the fixed inducing embedding evaluated at the inner identity. -/
structure CompactColumn (P₂ I : Series.{g,r,0} ℂ K) where
  P₁ : Series.{g,r,0} ℂ K
  P₀ : Series.{g,r,0} ℂ K
  reorder : ∀ s, (P₂.induced s).act.IntertwiningMap (P₁.induced s).act
  quotient : ∀ s, (P₁.induced s).act.IntertwiningMap (I.induced s).act
  onto : ∀ s, Function.Surjective (quotient s)
  includeImage : ∀ s, (I.induced s).act.IntertwiningMap (P₀.induced s).act
  injective : ∀ s, Function.Injective (includeImage s)
  atOne : I.A →ₗ[ℂ] P₀.A
  values : ∀ s f (k : K), (includeImage s f).1.1 (k : G) = atOne (f.1.1 (k : G))

def CompactColumn.column {P₂ I : Series.{g,r,0} ℂ K} (C : CompactColumn P₂ I) (s : ℂ) :
    Column (P₂.induced s) (I.induced s) :=
  ⟨C.P₁.induced s, C.P₀.induced s, C.reorder s, C.quotient s, C.onto s,
    C.includeImage s, C.injective s⟩

/-- Two columns on a common compact open subgroup, with the two
horizontal arrows before identification of Weyl translates. -/
structure CompactDiagram (K : OpenSubgroup G) where
  P₂ : Series.{g,r,0} ℂ K
  I : Series.{g,r,0} ℂ K
  wP₂ : Series.{g,r,0} ℂ K
  wI : Series.{g,r,0} ℂ K
  left : CompactColumn P₂ I
  right : CompactColumn wP₂ wI
  sorted : ∀ s, (P₂.induced s).act.IntertwiningMap (wP₂.induced s).act
  maximal : ∀ s, (I.induced s).act.IntertwiningMap (wI.induced s).act

namespace CompactDiagram
variable (D : CompactDiagram.{g,r} K)

def fiber (s : ℂ) : Fiber.{g,r} G :=
  ⟨D.P₂.induced s, D.I.induced s, D.wP₂.induced s, D.wI.induced s,
    D.left.column s, D.right.column s, D.sorted s, D.maximal s⟩

def charts : Charts D.fiber where
  sorted := D.P₂.chart 0
  source := D.I.chart 0
  target := fun s => D.wI.chart s 0
  bottom := fun s => D.right.P₀.chart s 0
  sorted_zero := D.P₂.chart_self 0
  source_zero := D.I.chart_self 0
  target_zero := D.wI.chart_self 0
  bottom_zero := D.right.P₀.chart_self 0

/-- The two inclusion identities follow by restriction to `K`. -/
def intermediate : D.charts.Intermediate where
  K := K
  one := D.left.P₁.chart 0
  zero := D.left.P₀.chart 0
  two' := D.wP₂.chart 0
  one' := D.right.P₁.chart 0
  sortedK := D.P₂.chart_act 0
  sourceK := D.I.chart_act 0
  oneK := D.left.P₁.chart_act 0
  twoK' := D.wP₂.chart_act 0
  oneK' := D.right.P₁.chart_act 0
  left := D.I.chart_map D.left.P₀ D.left.includeImage D.left.atOne D.left.values 0
  right := fun s f =>
    (D.wI.chart_map D.right.P₀ D.right.includeImage D.right.atOne D.right.values s 0 f).symm

end CompactDiagram

end Langlands.Endoscopy.CoTempered.MainDiagram
