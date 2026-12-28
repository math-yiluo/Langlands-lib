import Langlands.Stabilization.Ordinary.Spectral.RadiusSupport
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Determination on one radius by finite-rank interpolation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}

local notation "gen" => FreeAlgebra.ι ℂ

section Operators
variable (π : AdelicOmegaRep.{0,v} D)

/-- The cyclic product on the test-generated core. The middle operator will
act to the left of this product inside a finite-rank trace. -/
def cyclic (h k : D.Test) : finiteRankEnd π.core :=
  ⟨(π.twistedOperator k).val.comp (π.action (gen h)),
    (π.twistedOperator k).property.comp_right _⟩

private theorem act (h : D.Test) (x : π.core) :
    (π.action (gen h) x).val = π.integrated h x := by
  rw [AdelicOmegaRep.action, FreeAlgebra.lift_ι_apply]
  rfl

private theorem finite_action (h : D.Test) : (π.action (gen h)).HasNoetherianRange := by
  have : IsNoetherian ℂ (π.integrated h).toLinearMap.range := (π.integrals h).choose_spec.1
  have hfin : (π.intoCore h).HasNoetherianRange :=
    LinearMap.HasNoetherianRange.of_isNoetherian_rng.comp_left _
  rw [AdelicOmegaRep.action, FreeAlgebra.lift_ι_apply]
  exact hfin.comp_right _

private theorem exists_cyclic (hirr : π.IsIrreducible) (hn : π.character ≠ 0) :
    ∃ h k : D.Test, cyclic π h k ≠ 0 := by
  by_contra! hz
  apply hn
  funext k
  let L := (π.integrated k).comp π.twist.toContinuousLinearMap
  have hle : π.core ≤ L.toLinearMap.ker := by
    refine iSup_le fun h => ?_
    rintro _ ⟨x, rfl⟩
    have he : Set.EqOn (L.comp (π.integrated h)) (fun _ => 0) (π.core : Set π.V) := by
      intro y hy
      have hw := congrArg (fun B : finiteRankEnd π.core => (B.val ⟨y, hy⟩).val) (hz h k)
      change L (π.action (gen h) ⟨y, hy⟩).val = 0 at hw
      rw [act] at hw
      exact hw
    exact he.closure (L.comp (π.integrated h)).continuous continuous_const (hirr.1 x)
  have hop : π.twistedOperator k = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    exact fun x => Subtype.ext (hle x.property)
  rw [AdelicOmegaRep.character, hop, map_zero]
  rfl

/-- Vary the middle word while keeping the two outer tests fixed. -/
def middle (h k : D.Test) : D.TestAlgebra →ₗ[ℂ] ℂ where
  toFun a := translatedTrace (cyclic π h k) a
  map_add' a b := by
    unfold translatedTrace
    rw [← map_add]
    apply congrArg FiniteRankEnd.trace
    exact Subtype.ext (LinearMap.ext fun x => add_smul a b ((cyclic π h k).val x))
  map_smul' c a := by
    unfold translatedTrace
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg FiniteRankEnd.trace
    exact Subtype.ext (LinearMap.ext fun x => smul_assoc c a ((cyclic π h k).val x))

private theorem one_value (h k : D.Test) :
    middle π h k 1 = π.character (h.convolution k) := by
  have he : middle π h k 1 = FiniteRankEnd.trace
      ⟨(π.action (gen h)).comp ((π.action 1).comp (π.twistedOperator k).val),
        (finite_action π h).comp_right _⟩ :=
    FiniteRankEnd.trace_comp_of_hasNoetherianRange _ (finite_action π h)
      ((π.action 1).comp (π.twistedOperator k).val)
  rw [he, AdelicOmegaRep.character]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (π.action (gen h) (π.action 1 ((π.twistedOperator k).val x))).val =
    π.integrated (h.convolution k) (π.twist x)
  rw [act, map_one, Module.End.one_apply, π.integrated_convolution]
  rfl

private theorem append_test (h k f : D.Test) (a : D.TestAlgebra) :
    middle π h k (a * gen f) = middle π h (f.convolution k) a := by
  change translatedTrace (cyclic π h k) (a * gen f) =
    translatedTrace (cyclic π h (f.convolution k)) a
  unfold translatedTrace
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change π.action (a * gen f) ((π.twistedOperator k).val (π.action (gen h) x)) =
    π.action a ((π.twistedOperator (f.convolution k)).val (π.action (gen h) x))
  rw [map_mul, Module.End.mul_apply]
  apply congrArg (π.action a)
  apply Subtype.ext
  rw [act]
  exact (π.integrated_convolution f k (π.twist (π.action (gen h) x))).symm

private theorem action_witness {h k : D.Test} (hne : cyclic π h k ≠ 0) :
    ∃ b : D.TestAlgebra, DistribSMul.toLinearMap ℂ π.core b ≠ 0 ∧
      DistribSMul.toLinearMap ℂ π.core b ∈ finiteRankEnd π.core := by
  refine ⟨gen h, ?_, finite_action π h⟩
  change π.action (gen h) ≠ 0
  intro he
  apply hne
  apply Subtype.ext
  change (π.twistedOperator k).val.comp (π.action (gen h)) = 0
  rw [he, LinearMap.comp_zero]

end Operators

private theorem word_induction (L : D.TestAlgebra →ₗ[ℂ] ℂ) (h₁ : L 1 = 0)
    (hg : ∀ g : D.Test, L (gen g) = 0)
    (hm : ∀ (b : D.TestAlgebra) (f g : D.Test),
      L (b * gen f * gen g) = L (b * gen (f.convolution g))) (a : D.TestAlgebra) : L a = 0 := by
  let Z (b : D.TestAlgebra) := L b = 0 ∧ ∀ g : D.Test, L (b * gen g) = 0
  have step : ∀ b, Z b → Z (b * a) := by
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro b hb
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact ⟨by rw [map_smul, hb.1, smul_zero], fun g => by
        rw [smul_mul_assoc, map_smul, hb.2, smul_zero]⟩
    | grade1 f => exact fun b hb => ⟨hb.2 f, fun g => (hm b f g).trans (hb.2 _)⟩
    | mul a b ha hb =>
      intro c hc
      rw [← mul_assoc]
      exact hb _ (ha c hc)
    | add a b ha hb =>
      intro c hc
      rw [mul_add]
      exact ⟨by rw [map_add, (ha c hc).1, (hb c hc).1, add_zero], fun g => by
        rw [add_mul, map_add, (ha c hc).2, (hb c hc).2, add_zero]⟩
  simpa only [one_mul] using (step 1 ⟨h₁, fun g => by rw [one_mul, hg]⟩).1

private theorem separate (s : Finset I) (i : I) (hi : i ∈ s) (h k : D.Test)
    (hne : cyclic (S.rep i) h k ≠ 0) (u : I → ℂ)
    (hz : ∀ f ∈ between h k, ∑ j ∈ s, u j * (S.rep j).character f = 0) : u i = 0 := by
  let L := ∑ j ∈ s, u j • middle (S.rep j) h k
  have he (a : D.TestAlgebra) : L a = 0 := by
    apply word_induction L _ _ _ a
    · simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, one_value]
        using hz _ (Or.inl rfl)
    · intro g
      have eq (j : I) : middle (S.rep j) h k (gen g) =
          (S.rep j).character (h.convolution (g.convolution k)) := by
        rw [← one_value, ← append_test, one_mul]
      simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, eq]
        using hz _ (Or.inr ⟨g, rfl⟩)
    · intro b f g
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, append_test]
      have assoc (j : I) : middle (S.rep j) h (f.convolution (g.convolution k)) b =
          middle (S.rep j) h ((f.convolution g).convolution k) b := by
        have eq : (S.rep j).twistedOperator (f.convolution (g.convolution k)) =
            (S.rep j).twistedOperator ((f.convolution g).convolution k) := by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          change (S.rep j).integrated _ ((S.rep j).twist x) =
            (S.rep j).integrated _ ((S.rep j).twist x)
          simp only [AdelicOmegaRep.integrated_convolution]
        simp only [middle, cyclic, eq]
      simp only [assoc]
  let t := s.filter fun j => cyclic (S.rep j) h k ≠ 0
  have hs : ∀ j : t, IsSimpleModule D.TestAlgebra (S.rep j.val).core :=
    fun j => (S.irreducible j.val).2
  have ht (j : t) := (Finset.mem_filter.mp j.property).2
  obtain ⟨a, ha⟩ := finiteRankSeparation D.TestAlgebra t (fun j => (S.rep j.val).core)
    (fun _ _ hj => S.distinct (fun e => hj (Subtype.ext e)))
    (fun j => action_witness _ (ht j)) (fun j => cyclic (S.rep j.val) h k) ht
    (fun j => if j.val = i then 1 else 0)
  have hm (j : I) (hj : j ∈ s) : middle (S.rep j) h k a = if j = i then 1 else 0 := by
    by_cases hv : cyclic (S.rep j) h k ≠ 0
    · exact ha ⟨j, Finset.mem_filter.mpr ⟨hj, hv⟩⟩
    have hji : j ≠ i := by rintro rfl; exact hv hne
    rw [ite_eq_right hji]
    change translatedTrace (cyclic (S.rep j) h k) a = 0
    rw [not_ne_iff.mp hv]
    unfold translatedTrace
    rw [← map_zero (FiniteRankEnd.trace (V := (S.rep j).core))]
    apply congrArg FiniteRankEnd.trace
    exact Subtype.ext (LinearMap.ext fun _ => map_zero ((S.rep j).action a))
  have hzero := he a
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [hm j hj, ite_eq_right hji, mul_zero]),
    hm i hi, ite_eq_left rfl, mul_one] at hzero
  exact hzero

/-- No hypothesis on archimedean multipliers is needed at one radius. -/
theorem project_eq [IsAffineHom G.X.hom] {N : AdelicSpectralNorms D} {a b : I → ℂ}
    (ha : S.IsSemiFinite N a) (hb : S.IsSemiFinite N b) {t : ℝ}
    (he : trace S N t a = trace S N t b) : project S N t a = project S N t b := by
  funext i
  have hn := (adelicCharacterIndependence F G D I S.rep S.irreducible S.distinct).ne_zero i
  obtain ⟨h, k, hne⟩ := exists_cyclic (S.rep i) (S.irreducible i) hn
  obtain ⟨s, hs⟩ := finite_expansion ha h k t
  obtain ⟨r, hr⟩ := finite_expansion hb h k t
  let u := insert i (s ∪ r)
  apply sub_eq_zero.mp
  apply separate u i (Finset.mem_insert_self _ _) h k hne
    (fun j => project S N t a j - project S N t b j)
  intro f hf
  have h₁ := hs u (fun j hj => Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)) f hf t le_rfl
  have h₂ := hr u (fun j hj => Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)) f hf t le_rfl
  simp only [sub_mul, Finset.sum_sub_distrib, ← h₁, ← h₂, he, sub_self]

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
