import Langlands.Stabilization.Global.HeckeCorollary

/-! # Proof of the global comparison at a parameter -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u v

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{v}} {N : ℕ} {Z : HeckeStage F}

namespace HeckeParameter

/-- The archimedean radius of a parameter is a square root, hence nonnegative. -/
theorem t_nonneg (P : HeckeParameter Z K A N) (ψ : LinearParameters A N) : 0 ≤ P.t ψ := by
  unfold HeckeParameter.t imaginaryInfinitesimalNorm
  exact Real.sqrt_nonneg _

/-- The specialized form is the coefficient of `c(ψ)` after regrouping by `q`. -/
theorem form_apply {X : HeckeStage F} (P : HeckeParameter Z K A N)
    (q : ↥(X.U.CA X.D) → Z.U.CA Z.D) (C : ℝ → X.U.ClassParts X.D)
    (ψ : LinearParameters A N) (f : X.D.space) :
    P.form q C ψ f = Finsupp.mapDomain q (C (P.t ψ) f) (P.c ψ) := rfl

end HeckeParameter

/-- A component of a stable class decomposition is stable. -/
theorem HeckeStage.component_stable {Y : HeckeStage F} {Q : Type*} (q : ↥(Y.U.CA Y.D) → Q)
    {C : Y.U.ClassParts Y.D} (hC : Y.Stable C) (c : Q) : Y.Stable (Y.component q C c) := by
  intro f g h
  simp only [HeckeStage.component, HeckeStage.regroup, LinearMap.comp_apply, hC f g h]

namespace HeckeSystem

/-- The stable summand is the coefficient of `c(ψ)` in the grouped class term. -/
theorem contribution_apply {X : HeckeStage F} {E : Type u} (B : HeckeSystem X E)
    (P : HeckeParameter Z K A N) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D) (C' : ℝ → B.Classes)
    (ψ : LinearParameters A N) (e : E) (g : (B.Y e).D.space) :
    B.contribution P q C' ψ e g = (B.M e).classTerm q (C' (P.t ψ) e g) (P.c ψ) := rfl

/-- Expansions at every radius, chosen once, specialize along every map from the
classes of `X` to those of the ambient stage. -/
theorem expansions_specializes
    (hl : HeckeLevelsStatement) (hd : HeckeDescentStatement) (ht : HeckeTermStatement)
    (hs : HeckeSumStatement.{u,0}) (hc : HeckeComparisonStatement.{u,0})
    (P : HeckeParameter Z K A N) {X : HeckeStage F} {E : Type u} (B : HeckeSystem X E)
    (I : ℝ → X.D.space →ₗ[ℂ] ℂ) (R : ℝ → X.U.LevelParts X.D) (L : ℝ → B.Forms)
    (hB : B.Stabilizes I R L) :
    ∃ C R' C', B.Expansions I R L C R' C' ∧
      ∀ q : ↥(X.U.CA X.D) → Z.U.CA Z.D, B.Specializes P q C C' := by
  -- Stable expansions of every datum at every nonnegative radius.
  have hst : ∀ t, 0 ≤ t → ∀ e, ∃ (R'' : (B.Y e).U.LevelParts (B.Y e).D)
      (C'' : (B.Y e).U.ClassParts (B.Y e).D), (B.Y e).StableExpansion (L t e) R'' C'' :=
    fun t h e => (hc hl hd ht hs (B.Y e)).1 (L t e) (hB.stable t h e)
  choose R'₀ C'₀ hS₀ using hst
  -- The invariant expansion and the comparison at every nonnegative radius.
  have hinv := fun t (h : 0 ≤ t) =>
    (hc hl hd ht hs X).2.2 B (I t) (R t) (L t) (hB.trace t h) hB.admissible (hB.total t h)
      (hB.stable t h)
  choose C₀ hC₀ using hinv
  -- Extension by zero at negative radii.
  let R' : ℝ → B.Levels := fun t => if h : 0 ≤ t then R'₀ t h else 0
  let C' : ℝ → B.Classes := fun t => if h : 0 ≤ t then C'₀ t h else 0
  let C : ℝ → X.U.ClassParts X.D := fun t => if h : 0 ≤ t then C₀ t h else 0
  have hR' : ∀ t (h : 0 ≤ t), R' t = R'₀ t h := fun t h => dite_eq_left h
  have hC' : ∀ t (h : 0 ≤ t), C' t = C'₀ t h := fun t h => dite_eq_left h
  have hC : ∀ t (h : 0 ≤ t), C t = C₀ t h := fun t h => dite_eq_left h
  have hS : ∀ t, 0 ≤ t → ∀ e, (B.Y e).StableExpansion (L t e) (R' t e) (C' t e) := by
    intro t h e
    rw [hR' t h, hC' t h]
    exact hS₀ t h e
  have hcmp := fun t (h : 0 ≤ t) => (hC₀ t h).2.2 (R' t) (C' t) (hS t h)
  have expansions : B.Expansions I R L C R' C' := by
    refine ⟨fun t h => ?_, fun t h M hM => ?_, hS, fun t h => (hcmp t h).1⟩
    · rw [hC t h]
      exact (hC₀ t h).1
    · rw [hC t h]
      exact (hC₀ t h).2.1 M hM
  refine ⟨C, R', C', expansions, fun q => ?_⟩
  have classes : ∀ t, 0 ≤ t → B.ClassIdentity q (C t) (C' t) := by
    intro t h
    rw [hC t h]
    exact (hcmp t h).2.2 q
  have stable : ∀ ψ e, (B.Y e).Stable (B.contribution P q C' ψ e) := fun ψ e =>
    HeckeStage.component_stable _ (hS (P.t ψ) (P.t_nonneg ψ) e).stable _
  have level : ∀ ψ S, X.V ⊆ S → ∀ (f : X.Level S) (g : B.Tests), B.Matching S f g →
      P.form q C ψ (includeLevel f) =
        ∑ e ∈ B.active S, B.iota e * B.contribution P q C' ψ e (g e) := by
    intro ψ S hVS f g hg
    rw [P.form_apply, classes (P.t ψ) (P.t_nonneg ψ) S hVS f g hg, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, contribution_apply]
  refine ⟨classes, stable, level, ?_⟩
  intro ψ f g hg term
  -- Put the test at an admissible level.
  obtain ⟨b, hb⟩ := f.property.2.2.2
  obtain ⟨S, hVS, hlev⟩ := (hl X.D X.U.K X.levels).2.1 b X.V
  let fS : X.Level S := ⟨f.val, (hlev S le_rfl).2 _ f.property hb⟩
  have hfS : includeLevel fS = f := rfl
  -- Inactive data receive tests with vanishing stable orbital evaluations.
  have zero : ∀ e ∉ B.active S, term e = 0 := by
    intro e he
    have h1 : (B.M e).orbital f = 0 := hB.admissible.inactive S hVS fS e he
    have h2 : (B.Y e).stable (g e) = (B.Y e).stable 0 := by
      rw [map_zero, ← hg e, h1]
    change B.iota e * B.contribution P q C' ψ e (g e) = 0
    rw [stable ψ e (g e) 0 h2, map_zero, mul_zero]
  refine ⟨(B.active S).finite_toSet.subset fun e he => ?_, ?_⟩
  · by_contra hn
    exact he (zero e hn)
  · have hsum : HasSum term (∑ e ∈ B.active S, term e) := hasSum_sum_of_ne_finset_zero zero
    rwa [← hfS, level ψ S hVS fS g fun e _ => hg e]

/-- On the ambient stage, general linear classification and automorphic occurrence
reduce the specialized form to a single level family. -/
theorem single_of_expansions (P : HeckeParameter Z K A N) {E : Type u} (B : HeckeSystem Z E)
    {I : ℝ → Z.D.space →ₗ[ℂ] ℂ} {R : ℝ → Z.U.LevelParts Z.D} {L : ℝ → B.Forms}
    {C : ℝ → Z.U.ClassParts Z.D} {R' : ℝ → B.Levels} {C' : ℝ → B.Classes}
    (hE : B.Expansions I R L C R' C') (M : AutomorphicModel Z.D) (hM : P.Classifies M)
    (hA : ∀ t, 0 ≤ t → AutomorphicAt Z.V M (R t)) : P.Single M R C := by
  refine ⟨fun t ht f c hc => ?_, fun ψ S hS => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (hM.2.1 c).1 (hE.support t ht M (hA t ht) f c hc)
    exact ⟨ψ, hψ, fun ψ' h' => hM.1 (h'.trans hψ.symm)⟩
  · intro T
    have h0 := P.t_nonneg ψ
    have inj : Set.InjOn (classOf (U := Z.U) (D := Z.D) (S := S))
        {a | a.val ∈ Z.U.CAutAt M S} := fun a ha b hb hab => hM.2.2 S a b ha hb hab
    refine ⟨fun a ha b hb => hM.2.2 S a b ha.1 hb.1 (ha.2.trans hb.2.symm), fun f => ⟨?_, ?_⟩⟩
    · intro a ha
      rw [P.form_apply, Finsupp.mapDomain_id, ← (hE.trace _ h0).group S hS f, ← ha.2]
      exact Finsupp.mapDomain_apply' _ _ (fun x hx => hA _ h0 S hS f x hx) inj ha.1
    · intro hT
      rw [P.form_apply, Finsupp.mapDomain_id, ← (hE.trace _ h0).group S hS f]
      apply Finsupp.mapDomain_of_notMem_image_support
      rintro ⟨a, ha, hac⟩
      have hmem : a ∈ T := ⟨hA _ h0 S hS f a ha, hac⟩
      rw [hT] at hmem
      exact hmem

end HeckeSystem

/-- Arthur's (3.3.14) and (3.3.15), with the unitary choices of embedding. -/
theorem heckeCorollary : HeckeCorollaryStatement.{u,v} := by
  intro hl hd ht hs hc F _ _ K _ _ _ A N Z P
  refine ⟨P.t_nonneg, ?_, ?_⟩
  · intro E B I R L hB
    obtain ⟨C, R', C', hE, hq⟩ := B.expansions_specializes hl hd ht hs hc P I R L hB
    exact ⟨C, R', C', hE, hq id, fun M hM hA => B.single_of_expansions P hE M hM hA⟩
  · intro X E B I R L hB
    obtain ⟨C, R', C', hE, hq⟩ := B.expansions_specializes hl hd ht hs hc P I R L hB
    exact ⟨C, R', C', hE, fun ξ => hq ξ.transfer.val⟩

end Langlands.Stabilization.Global
