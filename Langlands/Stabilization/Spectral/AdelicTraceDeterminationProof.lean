import Langlands.Stabilization.Spectral.AdelicTraceDetermination
import Langlands.Stabilization.Spectral.AdelicCharacterIndependenceProof
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparationProof
import Langlands.Stabilization.Spectral.AdelicTestTypesProof
import Langlands.Stabilization.Spectral.AdelicUnitTestProof
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Recovering spectral coefficients by interpolation between two fixed tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}

local notation "gen" => FreeAlgebra.ι ℂ

namespace AdelicOmegaRep

variable (π : AdelicOmegaRep.{0,v} D)

private theorem gen_apply (h : D.Test) (x : π.core) :
    (π.action (gen h) x).val = π.integrated h x := by
  rw [action, FreeAlgebra.lift_ι_apply]
  rfl

private theorem gen_finite (h : D.Test) :
    (π.action (gen h)).HasNoetherianRange := by
  rw [action, FreeAlgebra.lift_ι_apply]
  have : IsNoetherian ℂ (π.integrated h).toLinearMap.range := (π.integrals h).choose_spec.1
  have hfin : (π.intoCore h).HasNoetherianRange :=
    LinearMap.HasNoetherianRange.of_isNoetherian_rng.comp_left _
  exact hfin.comp_right _

private theorem gen_mul (h k : D.Test) :
    π.action (gen h * gen k) = π.action (gen (h.convolution k)) := by
  rw [map_mul]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [Module.End.mul_apply, gen_apply, gen_apply, gen_apply, integrated_convolution]

private def outerOp (h k : D.Test) : finiteRankEnd π.core :=
  ⟨(π.twistedOperator k).val.comp (π.action (gen h)),
    (π.twistedOperator k).property.comp_right _⟩

private theorem zero_on_dense (hirr : π.IsIrreducible) (T : π.V →L[ℂ] π.V)
    (ht : ∀ x : π.core, T x = 0) (v : π.V) : T v = 0 := by
  have hz : Set.EqOn T (fun _ => 0) (π.core : Set π.V) := fun x hx => ht ⟨x, hx⟩
  exact hz.closure T.continuous continuous_const (hirr.1 v)

private theorem outer_nonzero (hirr : π.IsIrreducible) :
    ∃ h k : D.Test, π.outerOp h k ≠ 0 := by
  by_contra! hz
  have ht (k : D.Test) (v : π.V) : π.integrated k v = 0 := by
    let T := (π.integrated k).comp π.twist.toContinuousLinearMap
    have hle : π.core ≤ T.toLinearMap.ker := by
      refine iSup_le fun h => ?_
      rintro _ ⟨x, rfl⟩
      change T (π.integrated h x) = 0
      apply π.zero_on_dense hirr (T.comp (π.integrated h)) _ x
      intro y
      have hy := congrArg (fun B : finiteRankEnd π.core => (B.val y).val) (hz h k)
      change T (π.action (gen h) y).val = 0 at hy
      rw [gen_apply] at hy
      exact hy
    have hv := π.zero_on_dense hirr T (fun x => hle x.property) (π.twist.symm v)
    simpa [T] using hv
  have : IsSimpleModule D.TestAlgebra π.core := hirr.2
  have hn := IsSimpleModule.nontrivial D.TestAlgebra π.core
  apply Submodule.nontrivial_iff_ne_bot.mp hn
  refine le_bot_iff.mp (iSup_le fun k => ?_)
  rintro _ ⟨v, rfl⟩
  exact ht k v

private theorem action_witness (hirr : π.IsIrreducible) :
    ∃ b : D.TestAlgebra, DistribSMul.toLinearMap ℂ π.core b ≠ 0 ∧
      DistribSMul.toLinearMap ℂ π.core b ∈ finiteRankEnd π.core := by
  obtain ⟨h, k, hk⟩ := π.outer_nonzero hirr
  refine ⟨gen h, ?_, π.gen_finite h⟩
  change π.action (gen h) ≠ 0
  intro hz
  apply hk
  apply Subtype.ext
  change (π.twistedOperator k).val.comp (π.action (gen h)) = 0
  rw [hz, LinearMap.comp_zero]

private def outerTrace (h k : D.Test) : D.TestAlgebra →ₗ[ℂ] ℂ where
  toFun a := translatedTrace (π.outerOp h k) a
  map_add' a b := by
    unfold translatedTrace
    rw [← map_add]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    exact LinearMap.ext fun x => add_smul a b ((π.outerOp h k).val x)
  map_smul' c a := by
    unfold translatedTrace
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    exact LinearMap.ext fun x => smul_assoc c a ((π.outerOp h k).val x)

private theorem outerTrace_eq (h k : D.Test) (a : D.TestAlgebra) :
    π.outerTrace h k a = FiniteRankEnd.trace
      ⟨(π.action (gen h)).comp ((π.action a).comp (π.twistedOperator k).val),
        (π.gen_finite h).comp_right _⟩ :=
  FiniteRankEnd.trace_comp_of_hasNoetherianRange _ (π.gen_finite h)
    ((π.action a).comp (π.twistedOperator k).val)

private theorem outerTrace_one (h k : D.Test) :
    π.outerTrace h k 1 = π.character (h.convolution k) := by
  rw [outerTrace_eq, character]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (π.action (gen h) (π.action 1 ((π.twistedOperator k).val x))).val =
    π.integrated (h.convolution k) (π.twist x)
  rw [gen_apply, map_one, Module.End.one_apply, integrated_convolution]
  rfl

private theorem outerTrace_gen (h k g : D.Test) :
    π.outerTrace h k (gen g) = π.character (h.convolution (g.convolution k)) := by
  rw [outerTrace_eq, character]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (π.action (gen h) (π.action (gen g) ((π.twistedOperator k).val x))).val =
    π.integrated (h.convolution (g.convolution k)) (π.twist x)
  rw [gen_apply, gen_apply, integrated_convolution, integrated_convolution]
  rfl

private theorem outerTrace_prod (h k g g' : D.Test) (b : D.TestAlgebra) :
    π.outerTrace h k (b * gen g * gen g') = π.outerTrace h k (b * gen (g.convolution g')) := by
  rw [outerTrace_eq, outerTrace_eq, mul_assoc, map_mul, gen_mul, map_mul]

end AdelicOmegaRep

private theorem vanishes_on_words (u : D.TestAlgebra →ₗ[ℂ] ℂ) (hone : u 1 = 0)
    (htest : ∀ g, u (gen g) = 0)
    (hprod : ∀ (b : D.TestAlgebra) (g g' : D.Test),
      u (b * gen g * gen g') = u (b * gen (g.convolution g'))) (a : D.TestAlgebra) :
    u a = 0 := by
  let P (b : D.TestAlgebra) := u b = 0 ∧ ∀ g, u (b * gen g) = 0
  have h (x : D.TestAlgebra) : ∀ b, P b → P (b * x) := by
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro b hb
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      exact ⟨by rw [map_smul, hb.1, smul_zero],
        fun g => by rw [smul_mul_assoc, map_smul, hb.2 g, smul_zero]⟩
    | grade1 g =>
      intro b hb
      exact ⟨hb.2 g, fun g' => (hprod b g g').trans (hb.2 _)⟩
    | mul x y ih ih' =>
      intro b hb
      rw [← mul_assoc]
      exact ih' _ (ih _ hb)
    | add x y ih ih' =>
      intro b hb
      rw [mul_add]
      exact ⟨by rw [map_add, (ih b hb).1, (ih' b hb).1, add_zero],
        fun g => by rw [add_mul, map_add, (ih b hb).2 g, (ih' b hb).2 g, add_zero]⟩
  simpa only [one_mul] using (h a 1 ⟨hone, fun g => by rw [one_mul, htest]⟩).1

theorem AgreeOnUnitTests.apply {u v : D.Test → ℂ} (h : AgreeOnUnitTests K u v)
    (f : D.Test) : u f = v f := by
  have he := (adelicUnitTest F G D K.L K.compact K.eventual (K.compact_outside ∅)).1 f
  obtain ⟨V, hv, hf⟩ := (h.and he).exists
  exact hv f hf

namespace AdelicSpectrum

variable (S : AdelicSpectrum.{v,w} D K ram I)

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

set_option maxHeartbeats 500000 in
private theorem isolate_outer (s : Finset I) (i : I) (hi : i ∈ s) (h k : D.Test)
    (hne : (S.rep i).outerOp h k ≠ 0) :
    ∃ a : D.TestAlgebra, (S.rep i).outerTrace h k a = 1 ∧
      ∀ j ∈ s, j ≠ i → (S.rep j).outerTrace h k a = 0 := by
  classical
  let t := s.filter fun j => (S.rep j).outerOp h k ≠ 0
  have hs : ∀ j : t, IsSimpleModule D.TestAlgebra (S.rep j.val).core :=
    fun j => (S.irreducible j.val).2
  obtain ⟨a, ha⟩ := finiteRankSeparation D.TestAlgebra t (fun j => (S.rep j.val).core)
    (fun _ _ hj => S.distinct (fun e => hj (Subtype.ext e)))
    (fun j => (S.rep j.val).action_witness (S.irreducible j.val))
    (fun j => (S.rep j.val).outerOp h k) (fun j => (Finset.mem_filter.mp j.property).2)
    (fun j => if j.val = i then 1 else 0)
  refine ⟨a, ?_, ?_⟩
  · have he := ha ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
    rw [ite_eq_left rfl] at he
    exact he
  · intro j hj hji
    by_cases hz : (S.rep j).outerOp h k = 0
    · change translatedTrace ((S.rep j).outerOp h k) a = 0
      rw [hz]
      unfold translatedTrace
      rw [← map_zero (FiniteRankEnd.trace (V := (S.rep j).core))]
      apply congrArg FiniteRankEnd.trace
      apply Subtype.ext
      exact LinearMap.ext fun _ => map_zero ((S.rep j).action a)
    have he := ha ⟨j, Finset.mem_filter.mpr ⟨hj, hz⟩⟩
    rw [ite_eq_right hji] at he
    exact he

private theorem outer_coefficient (s : Finset I) (i : I) (hi : i ∈ s) (h k : D.Test)
    (hne : (S.rep i).outerOp h k ≠ 0) (c : I → ℂ)
    (hone : ∑ j ∈ s, c j * (S.rep j).character (h.convolution k) = 0)
    (hgen : ∀ g : D.Test,
      ∑ j ∈ s, c j * (S.rep j).character (h.convolution (g.convolution k)) = 0) :
    c i = 0 := by
  classical
  obtain ⟨a, ha, hz⟩ := S.isolate_outer s i hi h k hne
  let u := ∑ j ∈ s, c j • (S.rep j).outerTrace h k
  have hu (x : D.TestAlgebra) : u x = ∑ j ∈ s, c j * (S.rep j).outerTrace h k x := by
    simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hv : u a = 0 := by
    refine vanishes_on_words u ?_ ?_ ?_ a
    · simpa only [hu, AdelicOmegaRep.outerTrace_one] using hone
    · intro g
      simpa only [hu, AdelicOmegaRep.outerTrace_gen] using hgen g
    · intro b g g'
      simp only [hu, AdelicOmegaRep.outerTrace_prod]
  rw [hu, Finset.sum_eq_single_of_mem i hi, ha, mul_one] at hv
  · exact hv
  · exact fun j hj hji => by rw [hz j hj hji, mul_zero]

private theorem sum_visible {a u : I → ℂ} {ν : InfChar}
    (hu : ∀ i, u i ≠ 0 → S.infinitesimal i = ν ∧ a i ≠ 0)
    {T : TestTypes (K.full D)} (s : Finset I) (hs : ∀ j ∈ S.visible a ν T, j ∈ s)
    (f : D.Test) (hf : T.Contains (K.full D).subtype f.val) :
    ∑' i, u i * (S.rep i).character f = ∑ i ∈ s, u i * (S.rep i).character f := by
  apply tsum_eq_sum
  intro i hi
  by_contra hn
  obtain ⟨hiu, hχ⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨he, hia⟩ := hu i hiu
  exact hi (hs i ⟨hia, he, f, hf, hχ⟩)

private theorem fixed_injective {a b u v : I → ℂ} {ν : InfChar}
    (ha : S.FiniteAtTypes a) (hb : S.FiniteAtTypes b)
    (hu : ∀ i, u i ≠ 0 → S.infinitesimal i = ν ∧ a i ≠ 0)
    (hv : ∀ i, v i ≠ 0 → S.infinitesimal i = ν ∧ b i ≠ 0)
    (he : ∀ f : D.Test, ∑' i, u i * (S.rep i).character f =
      ∑' i, v i * (S.rep i).character f) : u = v := by
  classical
  funext i
  obtain ⟨h, k, hne⟩ := (S.rep i).outer_nonzero (S.irreducible i)
  obtain ⟨T, ht, hg⟩ := (adelicTestTypes D K).2.2 h k
  let s := insert i ((ha ν T).toFinset ∪ (hb ν T).toFinset)
  have hz (f : D.Test) (hf : T.Contains (K.full D).subtype f.val) :
      ∑ j ∈ s, (u j - v j) * (S.rep j).character f = 0 := by
    have hs : ∀ j ∈ S.visible a ν T, j ∈ s :=
      fun j hj => Finset.mem_insert_of_mem (Finset.mem_union_left _ ((ha ν T).mem_toFinset.mpr hj))
    have hs' : ∀ j ∈ S.visible b ν T, j ∈ s :=
      fun j hj => Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hb ν T).mem_toFinset.mpr hj))
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← S.sum_visible hu s hs f hf, ← S.sum_visible hv s hs' f hf, he, sub_self]
  exact sub_eq_zero.mp (S.outer_coefficient s i (Finset.mem_insert_self _ _) h k hne
    (fun j => u j - v j) (hz _ ht) (fun g => hz _ (hg g)))

variable {a b : I → ℂ}

private theorem summable_at (ha : S.FiniteAtTypes a) (ν : InfChar) (f : D.Test) :
    Summable (fun i => S.infinitesimalPart a ν i * (S.rep i).character f) := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  apply summable_of_ne_finset_zero (s := (ha ν T).toFinset)
  intro i hi
  by_contra hn
  obtain ⟨hp, hχ⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨he, hia⟩ := S.infinitesimalPart_ne_zero.mp hp
  exact hi ((ha ν T).mem_toFinset.mpr ⟨hia, he, f, ht, hχ⟩)

theorem traceAt_sub (ha : S.FiniteAtTypes a) (hb : S.FiniteAtTypes b)
    (ν : InfChar) (f : D.Test) :
    S.traceAt (a - b) ν f = S.traceAt a ν f - S.traceAt b ν f := by
  unfold traceAt
  rw [← (S.summable_at ha ν f).tsum_sub (S.summable_at hb ν f)]
  apply tsum_congr
  intro i
  simp only [infinitesimalPart, Pi.sub_def, Set.indicator_sub, sub_mul]

variable [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D}

theorem trace_sub (ha : S.IsSemiFinite N a) (hb : S.IsSemiFinite N b) (f : D.Test) :
    S.trace (a - b) f = S.trace a f - S.trace b f := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  unfold trace
  simp_rw [S.traceAt_sub ha.finite_at_types hb.finite_at_types]
  exact (ha.absolute T f ht).of_norm.tsum_sub (hb.absolute T f ht).of_norm

theorem isSemiFinite_sub (ha : S.IsSemiFinite N a) (hb : S.IsSemiFinite N b) :
    S.IsSemiFinite N (a - b) := by
  have hs (i : I) (hi : (a - b) i ≠ 0) : a i ≠ 0 ∨ b i ≠ 0 := by
    by_contra! hz
    exact hi (by rw [Pi.sub_apply, hz.1, hz.2, sub_zero])
  have hp {V : Finset (FinitePlace F)} {ν : InfChar} {c : K.Character V} {i : I}
      (hi : S.part (a - b) V ν c i ≠ 0) :
      S.part a V ν c i ≠ 0 ∨ S.part b V ν c i ≠ 0 := by
    obtain ⟨hc, he, hi'⟩ := S.part_ne_zero.mp hi
    exact (hs i hi').imp (fun h => S.part_ne_zero.mpr ⟨hc, he, h⟩)
      (fun h => S.part_ne_zero.mpr ⟨hc, he, h⟩)
  constructor
  · exact fun i hi => (hs i hi).elim (ha.hermitian i) (hb.hermitian i)
  · intro T
    obtain ⟨R, hr, h⟩ := ha.real_bound T
    obtain ⟨R', _, h'⟩ := hb.real_bound T
    refine ⟨max R R', hr.trans_le (le_max_left _ _), fun i hi ht => ?_⟩
    exact (hs i hi).elim (fun hia => (h i hia ht).trans (le_max_left _ _))
      (fun hib => (h' i hib ht).trans (le_max_right _ _))
  · intro V hV R hR T J hJ
    apply ((ha.finite_labels V hV R hR T J hJ).union
      (hb.finite_labels V hV R hR T J hJ)).subset
    rintro s ⟨hR', i, hi, ht, hj⟩
    exact (hp hi).imp (fun h => ⟨hR', i, h, ht, hj⟩) (fun h => ⟨hR', i, h, ht, hj⟩)
  · intro V hV ν c T
    apply ((ha.finite_at_label V hV ν c T).union (hb.finite_at_label V hV ν c T)).subset
    exact fun _ hi => (hp hi.1).imp (fun h => ⟨h, hi.2⟩) (fun h => ⟨h, hi.2⟩)
  · intro ν T
    apply ((ha.finite_at_types ν T).union (hb.finite_at_types ν T)).subset
    exact fun i hi => (hs i hi.1).imp (fun h => ⟨h, hi.2⟩) (fun h => ⟨h, hi.2⟩)
  · intro T f ht
    simp_rw [S.traceAt_sub ha.finite_at_types hb.finite_at_types]
    exact ((ha.absolute T f ht).of_norm.sub (hb.absolute T f ht).of_norm).norm

theorem fixed_label_iff (ha : S.IsSemiFinite N a) (hb : S.IsSemiFinite N b) (ν : InfChar) :
    AgreeOnUnitTests K (S.traceAt a ν) (S.traceAt b ν) ↔
      S.infinitesimalPart a ν = S.infinitesimalPart b ν := by
  constructor
  · intro he
    exact S.fixed_injective (ν := ν) ha.finite_at_types hb.finite_at_types
      (fun _ => S.infinitesimalPart_ne_zero.mp) (fun _ => S.infinitesimalPart_ne_zero.mp)
      he.apply
  · intro he
    exact Eventually.of_forall fun _ f _ => by rw [traceAt, traceAt, he]

theorem fixed_part_iff (ha : S.IsSemiFinite N a) (hb : S.IsSemiFinite N b)
    (V : Finset (FinitePlace F)) (ν : InfChar) (c : K.Character V) :
    AgreeOnUnitTests K (S.trace (S.part a V ν c)) (S.trace (S.part b V ν c)) ↔
      S.part a V ν c = S.part b V ν c := by
  constructor
  · intro he
    apply S.fixed_injective (ν := ν) ha.finite_at_types hb.finite_at_types
      (fun _ hi => (S.part_ne_zero.mp hi).2) (fun _ hi => (S.part_ne_zero.mp hi).2)
    intro f
    rw [← S.trace_part, ← S.trace_part]
    exact he.apply f
  · intro he
    exact Eventually.of_forall fun _ f _ => by rw [he]

end AdelicSpectrum

theorem adelicTraceDetermination : AdelicTraceDeterminationStatement.{v,w} := by
  intro F _ _ G _ _ _ D K ram I S N a b ha hb
  refine ⟨S.fixed_label_iff ha hb, S.fixed_part_iff ha hb, fun hpeak => ⟨?_, ?_⟩⟩
  · intro he
    have hv : ∀ f ∈ (Set.univ : Set D.Test), S.trace (a - b) f = 0 := by
      intro f _
      rw [S.trace_sub ha hb, he.apply f, sub_self]
    have hν := (adelicMultiplierSeparation S N (a - b) (S.isSemiFinite_sub ha hb)
      Set.univ (fun f _ => (adelicTestTypes D K).2.1 f)
      (fun f _ => (adelicTestTypes D K).1 f) hpeak hv).1
    funext i
    have hi : S.infinitesimalPart a (S.infinitesimal i) =
        S.infinitesimalPart b (S.infinitesimal i) := by
      apply (S.fixed_label_iff ha hb _).mp
      apply Eventually.of_forall
      intro _ f _
      exact sub_eq_zero.mp ((S.traceAt_sub ha.finite_at_types hb.finite_at_types _ f).symm.trans
        (hν f (Set.mem_univ f) _))
    simpa [AdelicSpectrum.infinitesimalPart] using congrFun hi i
  · rintro rfl
    exact Eventually.of_forall fun _ _ _ => rfl

end Langlands.Stabilization.Spectral
