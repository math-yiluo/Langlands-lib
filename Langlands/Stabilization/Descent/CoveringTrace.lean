import Langlands.Stabilization.Descent.CoveringSplitting
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The normalized unipotent trace identity along a truncation ray -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global MeasureTheory Filter
open scoped Classical NNReal _root_.Topology

universe u v w

namespace CoveringTrace

/-- The common intermediate quotient in VII.4.4, pushed down to the
space on which the functions invariant under the centre and level live.
Its two decompositions are given up to a finite scalar. -/
structure Quotients (I : Type) [Fintype I] (t ts : ℝ) where
  G : Type
  H : Type
  [mg : MeasurableSpace G]
  [mh : MeasurableSpace H]
  μ : Measure G
  ν : Measure H
  [fg : IsFiniteMeasure μ]
  [fh : IsFiniteMeasure ν]
  volume : μ.real Set.univ = t
  volumeStar : ν.real Set.univ = ts
  pos : 0 < t
  posStar : 0 < ts
  Δ : Type
  Δb : Type
  [grp : Group Δ]
  [grpb : Group Δb]
  flat : Δb →* Δ
  q : I → H → G
  measurable : ∀ i, Measurable (q i)
  c : ℝ≥0
  decompose : Measure.sum (fun _ : Δ ⧸ flat.range => μ) = c • ∑ i, ν.map (q i)

attribute [instance] Quotients.mg Quotients.mh Quotients.fg Quotients.fh
  Quotients.grp Quotients.grpb

variable {I : Type} [Fintype I] {t ts : ℝ}

/-- Polynomial asymptotic along the ray starting at the normalization
point, sampled at integer distances. -/
def AtOrigin (f : ℕ → ℂ) (x : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.eval 0 = x ∧
    Tendsto (fun n : ℕ => f n - p.eval (n : ℂ)) atTop (𝓝 0)

/-- Pullback of the twisted kernel for large truncation. The upstairs ray
starts at the normalization point for the translated maximal compact. -/
def Kernels (D : Quotients I t ts) (w : I → ℂ) (x : ℂ) (y : I → ℂ) : Prop :=
  ∃ (k : ℕ → D.G → ℂ) (ks : I → ℕ → D.H → ℂ),
    (∀ᶠ n in atTop, StronglyMeasurable (k n) ∧
      ∀ i, Integrable (k n) (D.ν.map (D.q i)) ∧
        ∀ᵐ h ∂D.ν, k n (D.q i h) = w i * ks i n h) ∧
    AtOrigin (fun n => ∫ g, k n g ∂D.μ) x ∧
    ∀ i, AtOrigin (fun n => ∫ h, ks i n h ∂D.ν) (y i)

/-- A single pair of quotient measures for all tests at each Levi. -/
def Analytic {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A U : Type} [Group A] [Fintype A] [Fintype U] {χ : U → ℂˣ}
    (X : CoveringUnipotent.Expansion F V A U χ) (ψ : A → ℂˣ) : Prop :=
  ∀ i, ∃ D : Quotients (U × A) (X.D i).t (X.D i).ts,
    ∀ f : (X.C i).near, Kernels D (fun p => (χ p.1 : ℂ) * (ψ p.2 : ℂ))
      (X.J i f) (fun p => X.Js i f p.1 p.2)

open DescentAssembly

/-- The centralizer among the Levi indices, with the analytic hypotheses
in place of the trace identity. -/
def Realized {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {P : DescentPlaces F} {R : Finset P.D.Y} {Y : Family.{u,v} P V R}
    (Z : Family.Cover.{w,u,v} Y) (W : Finset (Place F)) (d : R) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (χ : B → ℂˣ)
    (X : CoveringUnipotent.Expansion F V (Y.U W d) B χ) (i : X.I),
    X.D i = CoveringUnipotent.centralizer Z W d ∧ X.Expands ∧
    Analytic X (fun a => Y.ω (Y.s W d a)) ∧ CoveringSplitting.OnGenerators X

end CoveringTrace

open CoveringTrace DescentAssembly

/-- MW VII.4.4 (2)–(4), including the finiteness argument with the
constant function and extraction of the polynomial value. -/
def CoveringTraceStatement : Prop :=
  (∀ {I : Type} [Fintype I] [Nonempty I] {t ts : ℝ} (D : Quotients I t ts),
    D.flat.range.FiniteIndex ∧
    (∀ f : D.G → ℂ, StronglyMeasurable f → (∀ i, Integrable f (D.ν.map (D.q i))) →
      (t : ℂ)⁻¹ * (∫ g, f g ∂D.μ) =
        (ts : ℂ)⁻¹ * ((Nat.card I : ℂ)⁻¹ * ∑ i, ∫ h, f (D.q i h) ∂D.ν)) ∧
    ∀ w x y, Kernels D w x y →
      (t : ℂ)⁻¹ * x = (ts : ℂ)⁻¹ * ((Nat.card I : ℂ)⁻¹ * ∑ i, w i * y i)) ∧
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A U : Type} [Group A] [Fintype A] [Fintype U] [Nonempty U] {χ : U → ℂˣ}
    (X : CoveringUnipotent.Expansion F V A U χ) (ψ : A → ℂˣ),
    Analytic X ψ → X.Traces ψ) ∧
  (CoveringLeviRatioStatement → CoveringSplittingStatement → CoveringUnipotentStatement.{u,v,w} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      {P : DescentPlaces F} {R : Finset P.D.Y} {Y : Family.{u,v} P V R}
      (Z : Family.Cover.{w,u,v} Y) (W : Finset (Place F)) (d : R),
      Realized Z W d → (Y.m d).τ ≠ 0 ∧ Z.Comparison W d)

end Langlands.Stabilization.Descent
