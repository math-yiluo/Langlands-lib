import Langlands.Stabilization.Local.WeightedPadic.Descent
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeightsProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof
import Langlands.LinearAlgebra.GMFamilyDescentVolume
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # Descent of the weighted character and the series on an induced orbit -/

noncomputable section
open Classical MeasureTheory
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily Spectral Schwartz TraceFormula.Ordinary.WeightedCharacter

universe v k l r

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type k} {F : InducedOrbit.{v,k,l} Λ V}

/-- A common kernel vector has zero projection to the noncentral part of `b`.
On the normal space of `L` a nonzero descent coefficient makes this projection injective. -/
private theorem transverse {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] {R : Finset B} {a b : Submodule ℝ B}
    {Y : F.lattice →+ B} {A : ↥(leviSpaces R a) → Type l} [∀ L, AddCommGroup (A L)]
    {q' : ∀ L, F.lattice →+ A L} (h : HeightProjections F R a b Y q')
    (ha : IsLeviSpace R a) (hb : IsLeviSpace R b) (hba : b ≤ a)
    (L : ↥(leviSpaces R a)) (hd : dDescent b (centralSpace R) a L.val ≠ 0) :
    Function.Injective fun y => (F.q y, q' L y) := by
  have hzL := CentreReduction.central_le_of_mem_leviSpaces
    (centralSpace_le_of_isLeviSpace ha) L.property
  have hinj := ((dDescent_ne_zero_iff (centralSpace_le_of_isLeviSpace hb) hba hzL).mp hd).1
  intro x y hxy
  obtain ⟨hq, hq'⟩ := Prod.mk.inj hxy
  have hb' : Y (x - y) ∈ bᗮ := h.2.2.1 _ (by rw [map_sub, hq, sub_self])
  have hL : Y (x - y) ∈ L.valᗮ := h.2.2.2 L _ (by rw [map_sub, hq', sub_self])
  let w : (a ⊓ L.valᗮ : Submodule ℝ B) := ⟨Y (x - y), h.2.1 _, hL⟩
  have hw : w = 0 := by
    apply hinj
    rw [map_zero]
    change (b ⊓ (centralSpace R)ᗮ : Submodule ℝ B).orthogonalProjectionOnto (Y (x - y)) = 0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    exact Submodule.orthogonal_le inf_le_left hb'
  apply sub_eq_zero.mp
  apply h.1
  rw [map_zero]
  exact congrArg Subtype.val hw

/-- Enumerate the Levi indices and choose finite windows for the projected supports. -/
private theorem makeSeries {I : Type r} [Fintype I] {J : V → ℂ}
    {A : I → Type l} [∀ i, AddCommGroup (A i)] (q' : ∀ i, F.lattice →+ A i)
    (d : I → ℂ) (c : I → F.lattice → ℂ)
    (hs : ∀ i, Summable fun y => ‖c i y‖)
    (he : ∀ ν, J (F.induce ν) = ∑ i, d i * ∑' y, c i y * phase y ν)
    (hf : ∀ i, d i ≠ 0 → (q' i '' Function.support (c i)).Finite)
    (ht : ∀ i, d i ≠ 0 → Function.Injective fun y => (F.q y, q' i y)) :
    Nonempty (F.DescentSeries J) := by
  have windows (i : I) : ∃ s : Finset (A i), ∀ y, d i ≠ 0 → c i y ≠ 0 → q' i y ∈ s := by
    by_cases hi : d i = 0
    · exact ⟨∅, fun _ h => (h hi).elim⟩
    · exact ⟨(hf i hi).toFinset, fun y _ hy => (hf i hi).mem_toFinset.mpr ⟨y, hy, rfl⟩⟩
  choose s hsupp using windows
  let e := (Fintype.equivFin I).symm
  exact ⟨{
    n := Fintype.card I
    B := fun m => A (e m)
    other := fun m => q' (e m)
    d := fun m => d (e m)
    c := fun m => c (e m)
    window := fun m => s (e m)
    summable := fun m => hs (e m)
    expansion := fun ν => (he ν).trans (e.sum_comp (fun i => d i * ∑' y, c i y * phase y ν)).symm
    support := fun m => hsupp (e m)
    transverse := fun m => ht (e m) }⟩

theorem descent : DescentStatement.{v,k,l,r} := by
  intro E _ _ Λ V F B _ _ _ R a b ξ S J K hR ha hb hba hξ hgen hdense hJ hK hvalues d
  have eq : Set.EqOn (fun ν => J (F.induce ν)) (fun ν => ∑ L, d L * K L ν) S := by
    intro ν hν
    obtain ⟨c, hc, hj, hk⟩ := hvalues ν hν
    have hw := (leviWeights R a hR ha c hc).2.2.2.2 b hb hba ξ hξ hgen
    refine (hj.unique hw hR hb).trans ?_
    rw [← Finset.sum_finset_coe]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hL : dDescent b (centralSpace R) a L.val = 0
    · simp only [d, hL, Complex.ofReal_zero, zero_mul]
    · rw [hk L hL]
  have total (ν) : J (F.induce ν) = ∑ L, d L * K L ν :=
    eq.closure hJ (continuous_finsetSum _ fun L _ => continuous_const.mul (hK L)) (hdense ν)
  refine ⟨total, ?_⟩
  intro σ _ _ Y A _ q' hY hsmooth hfin
  have ht (L) (hL : d L ≠ 0) : Function.Injective fun y => (F.q y, q' L y) :=
    transverse hY ha hb hba L (fun h => hL (by simp only [d, h, Complex.ofReal_zero]))
  let c := fun L => torusCoefficient σ (K L)
  obtain ⟨synth, analysis, _⟩ := fourierSeries F.lattice F.full σ
  have hinv (L) : RapidlyDecreasing (c L) ∧ series (c L) = K L := analysis _ (hsmooth L)
  have hsum (L) : Summable fun y => ‖c L y‖ := by
    have h := (synth _ (hinv L).1).1 0
    simpa only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul] using
      summable_norm_iff.mpr h
  have expansion (ν) : J (F.induce ν) = ∑ L, d L * ∑' y, c L y * phase y ν := by
    refine (total ν).trans (Finset.sum_congr rfl fun L _ => congrArg (d L * ·) ?_)
    exact (congrFun (hinv L).2 ν).symm.trans (tsum_congr fun y => mul_comm _ _)
  exact ⟨ht, fun L => ⟨(hinv L).1, hsum L⟩, expansion,
    makeSeries q' d c hsum expansion hfin ht⟩

end Langlands.Stabilization.Local.WeightedPadic
