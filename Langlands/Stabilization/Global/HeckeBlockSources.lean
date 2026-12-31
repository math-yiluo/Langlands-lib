import Langlands.Stabilization.Global.HeckeBlockRadius
import Langlands.Stabilization.Global.HeckeBlockTransfer
import Langlands.Stabilization.Global.HeckeSimpleSystems

/-! # Proper sources on symmetric tests and selected inducing spaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum HeckeBlockTransfer HeckeBlockRadius
universe u

namespace HeckeBlockSources
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
  {P : HeckeParameter Z K A N} {R : HeckeRanks F K A} {t : ℝ} {c : Z.U.CA Z.D}
  {L M : HeckeLower R N} {s r : FormalSum A.Class}

private theorem reads {V : Finset (FinitePlace F)} {a : Z.U.CAAt Z.D V}
    (ha : classOf a = c) (hf : P.Fits a s) (he : HeckeParameter.radius K N (P.arch s) = t) :
    P.Reads t c (P.arch s) (P.poly s) :=
  ⟨he, V, a, ha, hf.2.mono fun _ hv h w => (hv h w).2⟩

private theorem arch_add (P : HeckeParameter Z K A N) (s r : FormalSum A.Class) :
    P.arch (s + r) = fun j => P.arch s j + P.arch r j := by
  funext j
  simp [HeckeParameter.arch]

private theorem poly_add (P : HeckeParameter Z K A N) (s r : FormalSum A.Class) :
    P.poly (s + r) = fun w => P.poly s w * P.poly r w := by
  funext w
  simp [HeckeParameter.poly]

/-- Label inputs for one pair of factors, allowing separate twists. -/
def Pair (P : HeckeParameter Z K A N) (t : ℝ) (c : Z.U.CA Z.D)
    (L M : HeckeLower R N) : Prop :=
  L.n + M.n = N ∧ Compatible P L ∧ Compatible P M ∧ t ^ 2 = L.t ^ 2 + M.t ^ 2 ∧
    ∃ (T : Twist P L) (U : Twist P M), Represents P c (T.output * U.output)

theorem Pair.reads (h : Pair P t c L M) (ho : Opposite P) (ht : 0 ≤ t)
    (hs : s ∈ L.summands) (hr : r ∈ M.summands) :
    P.Reads t c (fun j => P.arch s j + P.arch r j) (fun w => P.poly s w * P.poly r w) := by
  obtain ⟨hd, hl, hm, he, T, U, hu⟩ := h
  obtain ⟨V, a, ha, hf⟩ := HeckeBlockTransfer.product T U hd hu
  have hh := HeckeBlockSources.reads ha (hf s hs r hr) (t := t) (by
    rw [product_radius P ho L M hl hm hs hr, ← he, Real.sqrt_sq ht])
  simpa only [arch_add, poly_add] using hh

private theorem extend {X I : Type*} [AddCommGroup X] [Module ℂ X]
    (f : X →ₗ[ℂ] ℂ) (g : I → X →ₗ[ℂ] ℂ) {B : Set X}
    (hb : Submodule.span ℂ B = ⊤) (hs : ∀ x ∈ B, HasSum (fun i => g i x) (f x)) :
    ∀ x, HasSum (fun i => g i x) (f x) := by
  intro x
  have hx : x ∈ Submodule.span ℂ B := by rw [hb]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hs y hy
  | zero => simpa only [map_zero] using (hasSum_zero (β := I) (α := ℂ))
  | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
  | smul a y _ hy => simpa only [map_smul] using hy.const_smul a

variable (P R t) {Y : HeckeStage F} (σ : HeckeData.Symmetries F Y.G)
  (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) (W : Y.U.ClassParts Y.D)

/-- Product identities on a spanning set of symmetric tests, with the
two lower labels attached to each tensor contribution. -/
def Products : Prop :=
  ∀ c, ∃ (I : Type) (L M : I → HeckeLower R N)
      (p : ∀ i, Y.D.symmetric σ →ₗ[ℂ]
        TensorProduct ℂ (L i).SymmetricTests (M i).SymmetricTests),
    (∀ i, Pair P t c (L i) (M i)) ∧
    ∃ B : Set (Y.D.symmetric σ), Submodule.span ℂ B = ⊤ ∧
      ∀ f ∈ B, HasSum (fun i => (L i).pairing (M i) (p i f))
        (Y.component q W c ⟨f.val, f.property.1⟩)

variable {P R t σ q W}

theorem Products.factors (h : Products P R t (Y := Y) σ q W) (ho : Opposite P)
    (ht : 0 ≤ t) : P.Factors R t (Y := Y) σ q W := by
  intro c
  obtain ⟨I, L, M, p, hp, B, hb, hs⟩ := h c
  refine ⟨I, L, M, p, fun i => ⟨(hp i).1, fun s h₁ r h₂ => (hp i).reads ho ht h₁ h₂⟩, ?_⟩
  let inc := Submodule.inclusion (show Y.D.symmetric σ ≤ Y.D.space from fun _ f => f.1)
  exact extend ((Y.component q W c).comp inc)
    (fun i => ((L i).pairing (M i)).comp (p i)) hb hs

theorem Products.vanish (h : Products P R t (Y := Y) σ q W) (ho : Opposite P)
    (ht : 0 ≤ t) (hb : R.Below N) (hp : P.Separates) (hn : ¬ P.Occurs t c)
    (f : Y.D.space) (hf : f.val ∈ Y.D.symmetric σ) : Y.component q W c f = 0 := by
  by_contra he
  exact (((heckeInduction.{u,0,0} heckeBlocks P R hb hp).2 t c).2.2 hn).1
    ((h.factors ho ht).source f hf he)

/-- The GL labels for an inducing part and, when present, a lower
discrete selection with its own twist. -/
def Induction (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (t : ℝ) (c : Z.U.CA Z.D) :
    Prop :=
  ∃ (s : FormalSum A.Class) (p : Polys F K) (E : Exchange P),
    0 < degree s ∧ Describes P s p ∧
    ((2 * degree s = N ∧ t ^ 2 = 2 * square P s ∧ Represents P c (p * E.opposite p)) ∨
    ∃ (L : HeckeLower R N) (T : Twist P L), 2 * degree s + L.n = N ∧ L.Selected ∧
      Compatible P L ∧ t ^ 2 = 2 * square P s + L.t ^ 2 ∧
        Represents P c (p * E.opposite p * T.output))

private theorem levi_reads (ho : Opposite P) (ht : 0 ≤ t)
    {V : Finset (FinitePlace F)} {a : Z.U.CAAt Z.D V} (ha : classOf a = c)
    (hr : SelfDual A r) (he : t ^ 2 = 2 * square P s + square P r)
    (hf : P.Fits a (s + dual A s + r)) :
    P.Reads t c (fun j => P.arch s j + P.arch (dual A s) j + P.arch r j)
      (fun w => P.poly s w * P.poly (dual A s) w * P.poly r w) := by
  have hh := reads ha hf (t := t) (by rw [levi_radius P ho s r hr, ← he, Real.sqrt_sq ht])
  simpa only [arch_add, poly_add] using hh

variable [IsAffineHom Y.G.X.hom] [LocallyOfFiniteType Y.G.X.hom]
  {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {κ : Type} {V : Finset (FinitePlace F)}

def Selections (P : HeckeParameter Z K A N) (R : HeckeRanks F K A)
    (H : HeckeLevi Y D κ) (J : HeckeJoint Y V) (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) : Prop :=
  ∀ (a : J.pairs) (j : H.family.Pair),
    ((selected (J.label a) Y.U.K V H.B (H.terms V)).selected j.1).Nonempty →
    Induction P R (J.radius a) (q (classOf (J.family a)))

variable {H : HeckeLevi Y D κ} {J : HeckeJoint Y V}

theorem Selections.inducing (h : Selections P R H J q) (ho : Opposite P) :
    H.Inducing P R J q := by
  intro a j b hb
  have ht : 0 ≤ J.radius a := by
    obtain ⟨_, _, _, _, -, -, hm⟩ := J.norms.spec
    obtain ⟨⟨Λ, hΛ⟩, hs⟩ := hm a.val.1
    rw [HeckeJoint.radius, (hs Λ hΛ).2]
    exact Real.sqrt_nonneg _
  obtain ⟨s, p, E, hs, hf, h₀ | h₁⟩ := h a j ⟨b, hb⟩
  refine ⟨s, hs, Or.inl ?_⟩
  · obtain ⟨hd, he, hc⟩ := h₀
    obtain ⟨S, x, hx, hfit⟩ := HeckeBlockTransfer.empty E hf hd hc
    exact ⟨hd, levi_reads (s := s) (r := 0) ho ht hx (by simp [SelfDual, dual])
      (by simpa [square, total] using he) (by simpa using hfit)⟩
  · obtain ⟨L, T, hd, hl, hm, he, hc⟩ := h₁
    obtain ⟨S, x, hx, hfit⟩ := residual E T hf hd hc
    refine ⟨s, hs, Or.inr ⟨L, hd, hl, fun r hr =>
      levi_reads ho ht hx (L.of_mem_summands hr).2 ?_ (hfit r hr)⟩⟩
    rw [summand P L hm hr, he]

theorem Selections.vanish (h : Selections P R H J q) (ho : Opposite P)
    (hb : R.Below N) (hp : P.Separates) (hn : ¬ P.Occurs t c) :
    H.EmptyProper J (J.fibre (q ∘ classOf) t c) :=
  (((heckeInduction.{u,0,0} heckeBlocks P R hb hp).2 t c).2.2 hn).2.2 H J q
    (H.sources P R J q (h.inducing ho) t c)

end HeckeBlockSources
open HeckeBlockSources

/-- Criteria for the proper product and inducing terms used in the
preliminary comparison, with strict lower-degree induction for vanishing. -/
def HeckeBlockSourcesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A), Opposite P → ∀ {Y : HeckeStage F}
    (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D),
    (∀ (σ : HeckeData.Symmetries F Y.G) (W : Y.U.ClassParts Y.D) t, 0 ≤ t →
      Products P R t (Y := Y) σ q W →
        P.Factors R t (Y := Y) σ q W ∧
        (R.Below N → P.Separates → ∀ c, ¬ P.Occurs t c →
          ∀ f : Y.D.space, f.val ∈ Y.D.symmetric σ → Y.component q W c f = 0)) ∧
    ∀ [IsAffineHom Y.G.X.hom] [LocallyOfFiniteType Y.G.X.hom]
      {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
      {κ : Type} (H : HeckeLevi Y D κ) {V : Finset (FinitePlace F)} (J : HeckeJoint Y V),
      Selections P R H J q → H.Inducing P R J q ∧
        (R.Below N → P.Separates → ∀ t c, ¬ P.Occurs t c →
          H.EmptyProper J (J.fibre (q ∘ classOf) t c))

end Langlands.Stabilization.Global
