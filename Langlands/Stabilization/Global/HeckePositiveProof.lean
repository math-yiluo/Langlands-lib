import Langlands.Stabilization.Global.HeckePositive

/-! # Vanishing of nonnegative character coefficients on compatible families -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.Global

universe u i r k z x

namespace PositiveCharacters

section Block

variable {X : Type x} {I : Type k} {V : Type} {χ : I → X → ℂ} {c : I → ℝ}

/-- A probe evaluation is linear in a constant factor. -/
private theorem Probe.eval_const_mul (p : Probe X) (a : ℂ) (φ : X → ℂ) :
    p.eval (fun f => a * φ f) = a * p.eval φ := by
  unfold Probe.eval
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A probe evaluation commutes with finite sums. -/
private theorem Probe.eval_finsetSum {J : Type*} (p : Probe X) (s : Finset J) (φ : J → X → ℂ) :
    p.eval (fun f => ∑ j ∈ s, φ j f) = ∑ j ∈ s, p.eval (φ j) := by
  unfold Probe.eval
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- The probe at an index of a block, applied to the full sum of the weighted
characters, is the leading orbit sum of that index. -/
private theorem OrbitBlock.eval_tsum (R : OrbitBlock V χ c)
    (hfin : ∀ f, (Function.support fun l => (c l : ℂ) * χ l f).Finite)
    (i : I) (hi : i ∈ R.indices) :
    (R.probe i).eval (fun f => ∑' l, (c l : ℂ) * χ l f) =
      ∑ b ∈ R.terms i, (c (R.source b) : ℂ) * (∏ q, R.n b q) * R.mult b := by
  let K : Fin (R.probe i).size → Finset I := fun b => (hfin ((R.probe i).test b)).toFinset
  let U := R.indices ∪ Finset.univ.biUnion K
  have hU : ∀ b, ∑' l, (c l : ℂ) * χ l ((R.probe i).test b) =
      ∑ l ∈ U, (c l : ℂ) * χ l ((R.probe i).test b) := by
    intro b
    refine tsum_eq_sum fun l hl => ?_
    by_contra hne
    refine hl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, ?_⟩))
    exact (hfin ((R.probe i).test b)).mem_toFinset.mpr hne
  have h1 : (R.probe i).eval (fun f => ∑' l, (c l : ℂ) * χ l f) =
      ∑ l ∈ U, (R.probe i).eval (fun f => (c l : ℂ) * χ l f) := by
    rw [← Probe.eval_finsetSum]
    unfold Probe.eval
    exact Finset.sum_congr rfl fun b _ => congrArg ((R.probe i).coeff b * ·) (hU b)
  rw [h1, ← Finset.sum_subset (show R.indices ⊆ U from Finset.subset_union_left)
    (fun l _ hl => R.outside i hi l hl)]
  trans ∑ l ∈ R.indices, ∑ b ∈ R.terms i,
    if R.source b = l then (c l : ℂ) * (∏ q, R.n b q) * R.mult b else 0
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Probe.eval_const_mul, R.entries i hi l hl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split <;> simp [mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b h => by simp [(R.positive i hi b h).1]

end Block

/-- The leading-row argument on a finite block, from `LeadingOrbitSumsStatement`
applied with singleton fibres. -/
theorem blockVanishing (hmax : LeadingOrbitSumsStatement.{k,k,0,0,0}) :
    BlockVanishing.{k,x} := by
  intro X I V χ c hc hfin hsum R l hl
  let _ := R.order
  refine hmax R.indices (fun i => {i}) c R.terms R.source R.weight R.n R.mult
    (fun _ _ a _ => hc a) R.positive R.diagonal R.triangular ?_ l hl l (by simp)
  intro i hi
  have h0 : (R.probe i).eval (fun f => ∑' l, (c l : ℂ) * χ l f) = 0 := by
    unfold Probe.eval
    simp [hsum]
  simpa only [Finset.sum_singleton] using (R.eval_tsum hfin i hi).symm.trans h0

end PositiveCharacters

/-- The integrated operator of the zero test is zero. -/
private theorem TestAction.act_zero {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (T : TestAction.{z} M Q) : T.act 0 = 0 := by
  ext v
  rw [T.integrated]
  simp

namespace FamilySystem

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {A : FamilySystem.{u,i,r} D L a}

/-- Every compatible family satisfies some Hecke bound: the active set is its
finite support, with a bound chosen for each nonzero member. -/
private theorem exists_familyBound_contains (X : A.Fam) : ∃ b : A.FamilyBound, b.Contains X := by
  have h : Set.Finite {e | A.member e X ≠ 0} := X.property.1
  have htest : ∀ e, ∃ b : (A.H e).Bound, (A.H e).HasBound b (A.member e X).val :=
    fun e => (A.member e X).property.1.2.2.2
  choose bound hb using htest
  refine ⟨⟨h.toFinset, fun e _ => bound e⟩, ?_, fun e _ => hb e⟩
  intro e he
  exact by_contra fun hn => he (h.mem_toFinset.mpr hn)

namespace PositiveExpansion

variable (E : PositiveExpansion.{u,i,r,k,z} A)

/-- Under `Bounded`, the weighted terms at a family vanish outside a finite set. -/
private theorem exists_finset_term (hb : E.Bounded) (X : A.Fam) :
    ∃ K : Finset E.I, ∀ l ∉ K, E.term l X = 0 := by
  obtain ⟨b, hx⟩ := exists_familyBound_contains X
  obtain ⟨K, h⟩ := hb b
  exact ⟨K, h X hx⟩

/-- A character evaluated at a zero member is the trace of the zero operator. -/
private theorem character_eq_zero (l : E.I) (X : A.Fam) (h : A.member (E.coord l) X = 0) :
    E.character l X = 0 := by
  unfold character
  rw [h, TestAction.act_zero]
  simp [operatorTrace, traceIn]

/-- With the terms supported in `K`, each piece is a finite sum over `K`. -/
private theorem piece_eq_sum (X : A.Fam) (K : Finset E.I) (hK : ∀ l ∉ K, E.term l X = 0) (e : A.E) :
    E.piece e X = ∑ l ∈ K, if E.coord l = e then E.term l X else 0 := by
  unfold piece
  exact tsum_eq_sum fun l hl => by simp [hK l hl]

/-- A piece vanishes at a datum that is not the coordinate of an index of `K`. -/
private theorem piece_eq_zero_of_notMem (X : A.Fam) (K : Finset E.I) (hK : ∀ l ∉ K, E.term l X = 0)
    (e : A.E) (he : e ∉ K.image E.coord) : E.piece e X = 0 := by
  rw [E.piece_eq_sum X K hK]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hne : E.coord l ≠ e := fun h => he (Finset.mem_image.mpr ⟨l, hl, h⟩)
  simp [hne]

/-- A zero member gives a zero piece. -/
private theorem piece_eq_zero_of_member (X : A.Fam) (e : A.E) (h : A.member e X = 0) :
    E.piece e X = 0 := by
  unfold piece
  refine (tsum_congr fun l => ?_).trans tsum_zero
  split_ifs with hl
  · subst hl
    unfold term
    rw [E.character_eq_zero l X h, mul_zero]
  · rfl

/-- Regrouping a finitely supported sum of terms by endoscopic datum. -/
private theorem hasSum_piece (X : A.Fam) (K : Finset E.I) (hK : ∀ l ∉ K, E.term l X = 0) :
    HasSum (fun e => E.piece e X) (∑' l, E.term l X) := by
  have h : HasSum (fun e => E.piece e X) (∑ e ∈ K.image E.coord, E.piece e X) :=
    hasSum_sum_of_ne_finset_zero fun e he => E.piece_eq_zero_of_notMem X K hK e he
  convert h using 1
  rw [tsum_eq_sum hK]
  simp_rw [E.piece_eq_sum X K hK]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp [Finset.mem_image_of_mem _ hl]

end PositiveExpansion
end FamilySystem

open FamilySystem in
/-- Proof of `HeckePositiveStatement`. -/
theorem heckePositive : HeckePositiveStatement.{u,i,r,k,z} := by
  intro hmax
  refine ⟨PositiveCharacters.blockVanishing hmax, ?_⟩
  intro F _ _ G _ W _ _ D L a A E hb
  have key : ∀ X : A.Fam, (Function.support fun l => E.term l X).Finite ∧
      (Function.support fun e => E.piece e X).Finite ∧
      (∀ e, A.member e X = 0 → E.piece e X = 0) ∧
      HasSum (fun e => E.piece e X) (∑' l, E.term l X) := by
    intro X
    obtain ⟨K, hK⟩ := E.exists_finset_term hb X
    refine ⟨K.finite_toSet.subset fun l hl => ?_, (K.image E.coord).finite_toSet.subset
      fun e he => ?_, E.piece_eq_zero_of_member X, E.hasSum_piece X K hK⟩
    · by_contra hn
      exact hl (hK l hn)
    · by_contra hn
      exact he (E.piece_eq_zero_of_notMem X K hK e hn)
  refine ⟨key, fun hiso hzero l => ?_⟩
  obtain ⟨R, hl⟩ := hiso l
  exact PositiveCharacters.blockVanishing hmax E.character E.c E.nonneg (fun X => (key X).1)
    (fun X => (key X).2.2.2.tsum_eq.symm.trans (hzero X)) R l hl

end Langlands.Stabilization.Global
