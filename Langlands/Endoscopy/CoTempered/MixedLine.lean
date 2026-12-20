import Langlands.Endoscopy.CoTempered.UpperRectangle

/-! # Restricting the six operators to the line of standard exponents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r

namespace Mixed

abbrev Parameters (b : ℕ+) (k : ℕ) := Sum (Fin b.val) (Fin k) → ℂ

/-- Root coordinates involving the moving GL block. Repetition in `pair`
includes the coordinate twice a single exponent. -/
inductive Root (b : ℕ+) (k : ℕ) where
  | single (i : Fin b.val)
  | pair (i j : Fin b.val)
  | plus (i : Fin b.val) (j : Fin k)
  | minus (i : Fin b.val) (j : Fin k)

variable {b : ℕ+} {k : ℕ}

def Root.value (p : Parameters b k) : Root b k → ℂ
  | .single i => p (.inl i)
  | .pair i j => p (.inl i) + p (.inl j)
  | .plus i j => p (.inl i) + p (.inr j)
  | .minus i j => p (.inl i) - p (.inr j)

/-- An entire scalar function in one root coordinate. -/
structure Factor (b : ℕ+) (k : ℕ) where
  root : Root b k
  φ : ℂ → ℂ
  entire : AnalyticOnNhd ℂ φ Set.univ
  nonzero : ∃ z, φ z ≠ 0

def poles (l : List (Factor b k)) (p : Parameters b k) : ℂ :=
  (l.map fun a => a.φ (a.root.value p)).prod

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Charts based at the origin of the full parameter space. -/
structure Frame (K : OpenSubgroup G) (A : Parameters b k → Inducing.{g,r} G) where
  chart : ∀ p, (A 0).Sec ≃ₗ[ℂ] (A p).Sec
  equivariant : ∀ p (u : K) f, chart p ((A 0).act u.val f) = (A p).act u.val (chart p f)

variable {K : OpenSubgroup G} {A B : Parameters b k → Inducing.{g,r} G}

/-- A common scalar denominator for the coefficients of one arrow. No
value is prescribed where the denominator vanishes. -/
def Cleared (U : Frame K A) (V : Frame K B)
    (T : ∀ p, (A p).act.IntertwiningMap (B p).act) (d : Parameters b k → ℂ) : Prop :=
  ∀ f (ℓ : Module.Dual ℂ (B 0).Sec), ∃ h : Parameters b k → ℂ,
    AnalyticOnNhd ℂ h Set.univ ∧
      ∀ p, d p ≠ 0 → d p * ℓ ((V.chart p).symm (T p (U.chart p f))) = h p

structure Models (X : Parameters b k → Rectangle.{g,r} G) (K : OpenSubgroup G) where
  two : Frame K (fun p => (X p).P₂)
  one : Frame K (fun p => (X p).P₁)
  zero : Frame K (fun p => (X p).P₀)
  two' : Frame K (fun p => (X p).wP₂)
  one' : Frame K (fun p => (X p).wP₁)
  zero' : Frame K (fun p => (X p).wP₀)
  admOne : IsAdmissible (X 0).P₁.act
  admZero : IsAdmissible (X 0).P₀.act
  admTwo' : IsAdmissible (X 0).wP₂.act
  admOne' : IsAdmissible (X 0).wP₁.act

variable {X : Parameters b k → Rectangle.{g,r} G}

def Models.RegularFive (U : Models X K) (d : Parameters b k → ℂ) : Prop :=
  Cleared U.two U.one (fun p => (X p).reorder) d ∧
  Cleared U.one U.zero (fun p => (X p).long) d ∧
  Cleared U.two U.two' (fun p => (X p).sorted) d ∧
  Cleared U.two' U.one' (fun p => (X p).reorder') d ∧
  Cleared U.one' U.zero' (fun p => (X p).long') d

def Models.Dotted (U : Models X K) (e : Fin k → ℝ) : Prop :=
  ∀ f (ℓ : Module.Dual ℂ (X 0).wP₀.Sec), MeromorphicOn (fun s =>
    let p := exponents b e s
    ℓ ((U.zero'.chart p).symm ((X p).bottom (U.zero.chart p f)))) Set.univ

end Mixed

open Mixed

/-- A sufficient pole condition for the mixed affine specialization in
Steps 1 and 2, allowing poles of the dotted arrow at zero. -/
def MixedLineStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (b : ℕ+) {k : ℕ} (e : Fin k → ℝ) (X : Parameters b k → Rectangle.{g,r} G)
    (K : OpenSubgroup G) (U : Models X K) (d : Parameters b k → ℂ) (l : List (Factor b k)),
    AnalyticOnNhd ℂ d Set.univ → d (exponents b e 0) ≠ 0 → U.RegularFive d →
    Cleared U.zero U.zero' (fun p => (X p).bottom) (fun p => d p * poles l p) →
    U.Dotted e ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      d (exponents b e s) * poles l (exponents b e s) ≠ 0 ∧
      Rectangle.Continues (fun z => X (through (exponents b e s) z))

end Langlands.Endoscopy.CoTempered.MainDiagram
