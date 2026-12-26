import Langlands.Stabilization.Ordinary.Local.BoundedBlockApproximation
import Langlands.Stabilization.Ordinary.Local.BoundedApproximationProof
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-! # From scalar approximation to Levi blocks by elementary matrices -/

open Langlands.Global Langlands.Global.IdeleDensity Topology Filter
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace BlockApproximation

variable {E : Type u} [Field E] [NumberField E] {S : Finset (FinitePlace E)}
  {U : Set (FinitePlace E)} {n : ℕ}

/-- Ordinary approximation for the mixed product, by approximating the entries. -/
private theorem unrestricted (S : Finset (FinitePlace E)) (n : ℕ) : DenseRange (diagonal S n) := by
  let A := (∀ v : InfinitePlace E, InfiniteCompletion E v) × (∀ v : S, FiniteCompletion E v.val)
  let M := (∀ v : InfinitePlace E, Matrix (Fin n) (Fin n) (InfiniteCompletion E v)) ×
    (∀ v : S, Matrix (Fin n) (Fin n) (FiniteCompletion E v.val))
  let swap : (Fin n → Fin n → A) → M := fun a =>
    (fun v i j => (a i j).1 v, fun v i j => (a i j).2 v)
  have hs : Function.Surjective swap := fun g =>
    ⟨fun i j => (fun v => g.1 v i j, fun v => g.2 v i j), rfl⟩
  have hc : Continuous swap := by
    exact Continuous.prodMk (continuous_pi fun v => continuous_matrix fun i j =>
      (continuous_apply v).comp (continuous_fst.comp ((continuous_apply j).comp (continuous_apply i))))
      (continuous_pi fun v => continuous_matrix fun i j =>
      (continuous_apply v).comp (continuous_snd.comp ((continuous_apply j).comp (continuous_apply i))))
  have hd : DenseRange (fun a : Matrix (Fin n) (Fin n) E =>
      swap (fun i j => numberFieldFiniteCompletionDiagonal E S (a i j))) :=
    hs.denseRange.comp (DenseRange.piMap fun _ : Fin n => DenseRange.piMap fun _ : Fin n =>
      denseRange_numberFieldFiniteCompletionDiagonal E S) hc
  let val : LocalBlock S n → M := fun g => (fun v => (g.1 v).val, fun v => (g.2 v).val)
  have ho : IsOpenEmbedding val :=
    (IsOpenEmbedding.piMap fun v : InfinitePlace E => RankinSelberg.isOpenEmbedding_generalLinear_val
      (K := InfiniteCompletion E v) n).prodMap
    (IsOpenEmbedding.piMap fun v : S => RankinSelberg.isOpenEmbedding_generalLinear_val
      (K := FiniteCompletion E v.val) n)
  intro g
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨a, g', hg', ha⟩ := hd.mem_nhds (ho.isOpenMap.image_mem_nhds hW)
  have hdet : a.det ≠ 0 := by
    intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace E))
    apply Matrix.GeneralLinearGroup.det_ne_zero (g'.1 v)
    have he : (g'.1 v).val = (algebraMap E (InfiniteCompletion E v)).mapMatrix a :=
      congrFun (congrArg Prod.fst ha) v
    rw [he, ← RingHom.map_det, h, map_zero]
  exact ⟨g', hg', Matrix.GeneralLinearGroup.mkOfDetNeZero a hdet, ho.injective ha.symm⟩

section Generators

variable {K L : Type*} [Field K] [Field L]

private def diag (d : Fin n → Kˣ) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.diagonal (fun i => (d i : K))
  inv := Matrix.diagonal (fun i => ((d i)⁻¹ : Kˣ).val)
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

private theorem map_diag (f : K →+* L) (d : Fin n → Kˣ) :
    Matrix.GeneralLinearGroup.map f (diag d) = diag (fun i => Units.map f.toMonoidHom (d i)) := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  simp [diag, Matrix.diagonal_apply, apply_ite f]

private theorem map_trans (f : K →+* L) {i j : Fin n} (h : i ≠ j) (a : K) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.transvection i j h a) =
      Matrix.GeneralLinearGroup.transvection i j h (f a) := by
  apply Units.ext
  ext k l
  rw [Matrix.GeneralLinearGroup.map_apply]
  simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply, apply_ite f]

variable [TopologicalSpace K] [IsTopologicalDivisionRing K] [T1Space K]
  {X : Type*} [TopologicalSpace X]

private theorem continuous_diag {d : X → Fin n → Kˣ} (hd : ∀ i, Continuous (fun x => d x i)) :
    Continuous (fun x => diag (d x)) := by
  apply (RankinSelberg.isOpenEmbedding_generalLinear_val (K := K) n).isInducing.continuous_iff.mpr
  refine continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simp only [Function.comp_apply, diag, Matrix.diagonal_apply, ite_eq_left h]
    exact Units.continuous_val.comp (hd i)
  · simp only [Function.comp_apply, diag, Matrix.diagonal_apply, ite_eq_right h]
    exact continuous_const

private theorem continuous_trans {i j : Fin n} (h : i ≠ j) {a : X → Kˣ} (ha : Continuous a) :
    Continuous (fun x => Matrix.GeneralLinearGroup.transvection i j h (a x : K)) := by
  apply (RankinSelberg.isOpenEmbedding_generalLinear_val (K := K) n).isInducing.continuous_iff.mpr
  refine continuous_matrix fun k l => ?_
  change Continuous (fun x => Matrix.transvection i j (a x : K) k l)
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  refine continuous_const.add ?_
  by_cases he : i = k ∧ j = l
  · simp only [ite_eq_left he]
    exact Units.continuous_val.comp ha
  · simp only [ite_eq_right he]
    exact continuous_const

end Generators

private theorem integral_diag (v : FinitePlace E) (d : Fin n → (FiniteCompletion E v)ˣ)
    (hd : ∀ i, d i ∈ (v.adicCompletionIntegers E).units) :
    diag d ∈ FiniteAdelicGL.localIntegral E n v := by
  rw [FiniteAdelicGL.mem_localIntegral]
  constructor
  · intro i j
    change Matrix.diagonal (fun i => (d i).val) i j ∈ _
    rw [Matrix.diagonal_apply]
    split
    · exact (hd i).1
    · exact (v.adicCompletionIntegers E).zero_mem
  · intro i j
    change Matrix.diagonal (fun i => ((d i)⁻¹).val) i j ∈ _
    rw [Matrix.diagonal_apply]
    split
    · exact (hd i).2
    · exact (v.adicCompletionIntegers E).zero_mem

private theorem integral_trans (v : FinitePlace E) {i j : Fin n} (h : i ≠ j)
    (a : FiniteCompletion E v) (ha : a ∈ v.adicCompletionIntegers E) :
    Matrix.GeneralLinearGroup.transvection i j h a ∈ FiniteAdelicGL.localIntegral E n v := by
  let R := v.adicCompletionIntegers E
  have H (c : FiniteCompletion E v) (hc : c ∈ R) (k l : Fin n) :
      Matrix.transvection i j c k l ∈ R := by
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    apply R.add_mem
    · split <;> first | exact R.one_mem | exact R.zero_mem
    · split <;> first | exact hc | exact R.zero_mem
  exact ⟨H a ha, H (-a) (R.toSubring.neg_mem ha)⟩

/-- Pull back the closed subgroup generated by the bounded rational matrices. -/
private def approximable (S : Finset (FinitePlace E)) (U : Set (FinitePlace E)) (n : ℕ) :
    Subgroup (RationalGL E n) :=
  ((integralAway S n U).map (diagonal S n)).topologicalClosure.comap (diagonal S n)

private theorem diag_mem (h : Dense (boundedDiagonal S U)) (d : Fin n → Eˣ) :
    diag d ∈ approximable S U n := by
  let f : (Fin n → LocalUnits S) → LocalBlock S n := fun z =>
    (fun v => diag (fun i => (z i).1 v), fun v => diag (fun i => (z i).2 v))
  have hf : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun v => continuous_diag fun i => ?_)
      (continuous_pi fun v => continuous_diag fun i => ?_)
    · exact (continuous_apply v).comp (continuous_fst.comp (continuous_apply i))
    · exact (continuous_apply v).comp (continuous_snd.comp (continuous_apply i))
  have hf' (a : Fin n → Eˣ) : diagonal S n (diag a) = f (fun i => localDiagonal S (a i)) :=
    Prod.ext (funext fun _ => map_diag _ _) (funext fun _ => map_diag _ _)
  have hd := dense_pi (Set.univ : Set (Fin n)) (fun _ _ => h)
  have hs : f '' Set.univ.pi (fun _ : Fin n => boundedDiagonal S U) ⊆
      diagonal S n '' (integralAway S n U : Set (RationalGL E n)) := by
    rintro _ ⟨z, hz, rfl⟩
    choose a ha he using fun i => hz i (Set.mem_univ i)
    refine ⟨diag a, ?_, (hf' a).trans (congrArg f (funext he))⟩
    intro v hv hu
    rw [map_diag]
    exact integral_diag v _ (fun i => ha i v hv hu)
  change diagonal S n (diag d) ∈ closure (diagonal S n '' (integralAway S n U : Set _))
  rw [hf']
  exact closure_mono hs (image_closure_subset_closure_image hf ⟨_, hd _, rfl⟩)

private theorem trans_mem (hd : Dense (boundedDiagonal S U)) {i j : Fin n}
    (h : i ≠ j) (a : E) : Matrix.GeneralLinearGroup.transvection i j h a ∈ approximable S U n := by
  by_cases ha : a = 0
  · rw [ha, show Matrix.GeneralLinearGroup.transvection i j h (0 : E) = 1 from
      Units.ext (Matrix.transvection_zero i j)]
    exact (approximable S U n).one_mem
  let f : LocalUnits S → LocalBlock S n := fun z =>
    (fun v => Matrix.GeneralLinearGroup.transvection i j h (z.1 v).val,
      fun v => Matrix.GeneralLinearGroup.transvection i j h (z.2 v).val)
  have hf : Continuous f := by
    exact Continuous.prodMk (continuous_pi fun v =>
      continuous_trans h ((continuous_apply v).comp continuous_fst)) (continuous_pi fun v =>
      continuous_trans h ((continuous_apply v).comp continuous_snd))
  have hf' (b : Eˣ) : diagonal S n (Matrix.GeneralLinearGroup.transvection i j h (b : E)) =
      f (localDiagonal S b) :=
    Prod.ext (funext fun _ => map_trans _ h _) (funext fun _ => map_trans _ h _)
  have hs : f '' boundedDiagonal S U ⊆
      diagonal S n '' (integralAway S n U : Set (RationalGL E n)) := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨_, ?_, hf' b⟩
    intro v hv hu
    rw [map_trans]
    exact integral_trans v h _ (hb v hv hu).1
  change diagonal S n (Matrix.GeneralLinearGroup.transvection i j h a) ∈
    closure (diagonal S n '' (integralAway S n U : Set _))
  exact closure_mono hs (image_closure_subset_closure_image hf
    ⟨_, hd _, (hf' (Units.mk0 a ha)).symm⟩)

private theorem dense_block (h : Dense (boundedDiagonal S U)) (n : ℕ) :
    Dense (diagonal S n '' (integralAway S n U : Set (RationalGL E n))) := by
  intro x
  refine (isClosed_closure.closure_subset_iff.mpr ?_) (unrestricted S n x)
  rintro _ ⟨g, rfl⟩
  change g ∈ approximable S U n
  let P := fun A : Matrix (Fin n) (Fin n) E => ∃ b ∈ approximable S U n, b.val = A
  suffices P g.val by
    obtain ⟨b, hb, he⟩ := this
    exact (Units.ext he : b = g) ▸ hb
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val
    (Matrix.GeneralLinearGroup.det_ne_zero g) ?_ ?_ ?_
  · intro d hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    exact ⟨_, diag_mem h (fun i => Units.mk0 (d i) (hd i (Finset.mem_univ i))), rfl⟩
  · intro t
    exact ⟨_, trans_mem h t.hij t.c, rfl⟩
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, (approximable S U n).mul_mem ha hb, rfl⟩

end BlockApproximation

open BlockApproximation in
/-- Bounded approximation in each general linear block and vanishing on an open locus. -/
theorem boundedBlockApproximation : BoundedBlockApproximationStatement.{u,v,w} := by
  intro E _ _ S
  have H (U : Set (FinitePlace E)) (hU : ∀ᶠ v : FinitePlace E in cofinite,
      v.asIdeal.absNorm.Prime → v ∈ U) :=
    dense_block ((boundedApproximation.{u,u,u} E S).1 U hU)
  refine ⟨H, ?_⟩
  intro F _ _ _ _ V I _ n O e ho he hz
  let U := {v : FinitePlace E | v.under (𝓞 F) ∉ V ∧ SplitsCompletelyAt (N := E) (v.under (𝓞 F))}
  have hU : ∀ᶠ v : FinitePlace E in cofinite, v.asIdeal.absNorm.Prime → v ∈ U := by
    filter_upwards [BoundedApproximation.splitPlaces V (∅ : Finset (FinitePlace E))] with v hv
    exact fun hp => (hv hp).2
  let D := fun i => diagonal S (n i) '' (integralAway S (n i) U : Set (RationalGL E (n i)))
  have hd : Dense (Set.univ.pi D) := dense_pi Set.univ (fun i _ => H U hU (n i))
  have hzero : Set.EqOn e (fun _ => 0) (O ∩ Set.univ.pi D) := by
    rintro x ⟨hx, hx'⟩
    choose g hg hg' using fun i => hx' i (Set.mem_univ i)
    rw [← funext hg'] at hx ⊢
    exact hz g hg hx
  exact hzero.of_subset_closure he continuousOn_const Set.inter_subset_left
    (hd.open_subset_closure_inter ho)

end Langlands.Stabilization.Ordinary.Local
