import Langlands.Stabilization.Spectral.AdelicTraceBases
import Langlands.Stabilization.Spectral.AdelicTestTypesProof
import Langlands.Stabilization.Spectral.TraceBasisProof
import Langlands.Stabilization.Spectral.OrthogonalTraceBasisProof

/-! # Passing between three bases of adelic traces -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Module MulAction
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Stabilization.Spectral

open Global TraceFormula TraceFormula.TwistedDiscrete

universe v w j k e b c g

namespace TraceBasis

variable {X T : Type} {I : Type w} {J : Type j} {B : Type b} {C : Type c}
  {U : T → X → Prop} {φ : I → X → ℂ} {ψ : J → X → ℂ}
  {M : (I →₀ ℂ) ≃ₗ[ℂ] (J →₀ ℂ)}

private theorem label_criterion {l : I → C}
    (h : ∀ t z, {i | i ∈ visible U φ t ∧ l i = z}.Finite) (a : I → ℂ) :
    FiniteAtTypes U φ a ↔ FiniteLabels U φ l a := by
  refine ⟨fun ha t => (ha t).image l, ?_⟩
  intro ha t
  apply ((ha t).biUnion (fun z _ => h t z)).subset
  intro i hi
  exact Set.mem_biUnion ⟨i, hi, rfl⟩ ⟨hi.2, rfl⟩

private theorem same_blocks {p : I → B} {q : J → B}
    (h : ∀ i j, column M i j ≠ 0 → p i = q j) : FiniteSources p q M := by
  intro d
  apply (Set.finite_singleton d).subset
  rintro _ ⟨i, j, rfl, rfl, hij⟩
  exact h i j hij

private theorem expansions (hU : ∀ f, ∃ t, U t f) {p : I → B} {q : J → C}
    (hp : Blocks U φ p) (hq : Blocks U ψ q) (hf : FiniteSources p q M)
    (hg : FiniteSources q p M.symm) (h : Represents φ ψ M) :
    Expansion U φ ψ M ∧ Expansion U ψ φ M.symm := by
  obtain ⟨_, _, hfwd, hbwd⟩ := change_basis U φ ψ p q M hp hq hf hg h
  constructor
  · intro a ha
    obtain ⟨hs, hc, hi, ht⟩ := hfwd a ha
    exact ⟨hs, hc, hi, fun f => (hU f).elim fun t htf => ht t f htf⟩
  · intro a ha
    obtain ⟨hs, hc, hi, ht⟩ := hbwd a ha
    exact ⟨hs, hc, hi, fun f => (hU f).elim fun t htf => ht t f htf⟩

end TraceBasis

namespace AdelicSpectrum

private def restrictType {C H : Type} [Group C] [Group H] [TopologicalSpace C]
    [TopologicalSpace H] (j : H →* C) (hj : Continuous j) (T : CompactTypeData C) :
    CompactTypeData H :=
  ⟨T.dimension, T.representation.comp j, fun v => (T.continuous_apply v).comp hj⟩

private theorem restrict_span {C H X : Type} [Group C] [Group H] [TopologicalSpace C]
    [TopologicalSpace H] [AddCommGroup X] [Module ℂ X] (j : H →* C) (hj : Continuous j)
    (T : CompactTypeData C) (ρ : Representation ℂ C X) :
    T.span ρ ≤ (restrictType j hj T).span (ρ.comp j) := by
  apply iSup_le
  intro f
  let g : (restrictType j hj T).representation.IntertwiningMap (ρ.comp j) :=
    ⟨f.toLinearMap, fun k => LinearMap.ext (Representation.IntertwiningMap.isIntertwining T.representation ρ f (j k))⟩
  exact le_iSup (fun h : (restrictType j hj T).representation.IntertwiningMap (ρ.comp j) =>
    h.toLinearMap.range) g

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- Global compact types restrict to the displayed compact at every finite set. -/
theorem exists_displayedTypes (D : AdelicTwist F G) (K : AdelicLevels F G)
    (V : Finset (FinitePlace F)) (f : D.Test) : ∃ T, displayedTypes D K V T f := by
  obtain ⟨T, hl, hr⟩ := (adelicTestTypes D K).2.1 f
  let j : K.displayed D V →* K.full D := Subgroup.inclusion inf_le_left
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨⟨restrictType j hj T.left, restrictType j hj T.right⟩, ?_, ?_⟩
  · exact restrict_span j hj T.left (TestTypes.leftAction (K.full D).subtype) hl
  · exact restrict_span j hj T.right (TestTypes.rightAction (K.full D).subtype) hr

variable (S : AdelicSpectrum.{v,w} D K ram I) (V : Finset (FinitePlace F))
  (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V)

private theorem part_ne (a : I → ℂ) (i : I) :
    S.part a V ν c i ≠ 0 ↔ i ∈ S.labelSet V ν c ∧ a i ≠ 0 := by
  classical
  simp only [part, infinitesimalPart, labelSet, Set.mem_ofPred_eq, Set.indicator]
  split_ifs <;> simp_all

private theorem label_projection (a : I → ℂ) :
    let R := S.labelSet V ν c
    let U := displayedTypes D K V
    let φ := fun i : R => (S.rep i.val).character
    (TraceBasis.FiniteAtTypes U φ (fun i => a i.val) ↔
      ∀ T, {i | S.part a V ν c i ≠ 0 ∧ (S.rep i).TraceOnTypes (K.displayed D V).subtype T}.Finite) ∧
    ∀ f, TraceBasis.trace φ (fun i => a i.val) f =
      ∑' i, S.part a V ν c i * (S.rep i).character f := by
  classical
  intro R U φ
  constructor
  · apply forall_congr'
    intro T
    have h : Subtype.val '' {i : R | a i.val ≠ 0 ∧ i ∈ TraceBasis.visible U φ T} =
        {i | S.part a V ν c i ≠ 0 ∧ (S.rep i).TraceOnTypes (K.displayed D V).subtype T} := by
      ext i
      rw [Set.mem_ofPred_eq, part_ne]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j.property, hj.1⟩, hj.2⟩
      · rintro ⟨⟨hi, ha⟩, ht⟩
        exact ⟨⟨i, hi⟩, ⟨ha, ht⟩, rfl⟩
    rw [← h, Set.finite_image_iff Subtype.val_injective.injOn]
  · intro f
    refine (tsum_subtype R (fun i => a i * (S.rep i).character f)).trans ?_
    apply tsum_congr
    intro i
    simp only [R, labelSet, part, infinitesimalPart, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp_all

end AdelicSpectrum

open TraceBasis AdelicSpectrum

/-- The displayed type condition passes through both coordinate changes. -/
theorem adelicTraceBases : AdelicTraceBasesStatement.{v,w,j,k,e,b,c,g} := by
  intro F _ _ G _ _ D K ram I S V hV ν c R U φ
  have hproj := label_projection S V ν c
  refine ⟨hproj, ?_⟩
  intro J H E _ _ L P Q B p q M hp hq hf hb hM hP hQ Γ _ _ _ hact hJ hH horb N
  have hall : ∀ f, ∃ t, U t f := exists_displayedTypes D K V
  obtain ⟨hMP, hPM⟩ := expansions hall hp hq (same_blocks hf) (same_blocks hb) hM
  obtain ⟨hN, hfix, htw⟩ := orthogonal_change.{0,0,j,k,e,c,g} U L P Q hP hQ
  obtain ⟨hpre, hpost, hforward, hback⟩ := htw Γ hact hJ hH horb
  obtain ⟨hPQ, hQP⟩ := expansions hall hpre hpost hforward hback hN
  refine ⟨hMP, hPM, hPQ, hQP, ?_, ?_⟩
  · intro a ha r s h
    have hr : TraceBasis.FiniteAtTypes U φ r := (hproj a).1.mpr (ha V hV ν c)
    obtain ⟨_, hs, his, hts⟩ := hMP r hr
    obtain ⟨_, hh, hih, hth⟩ := hPQ s hs
    refine ⟨hh, ?_, fun f => (hth f).trans ((hts f).trans ((hproj a).2 f))⟩
    exact (congrArg (change M.symm) hih).trans his
  · intro C labP labQ hl hfin
    exact ⟨label_criterion hfin, label_criterion fun t z => (hfix labP labQ hl t z).mp (hfin t z)⟩

end Langlands.Stabilization.Spectral
