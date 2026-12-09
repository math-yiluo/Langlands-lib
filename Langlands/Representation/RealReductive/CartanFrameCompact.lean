import Langlands.Representation.RealReductive.CartanDimension
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.CartanThetaConjugacy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Finiteness of Cartan conjugacy classes -/

noncomputable section

set_option autoImplicit false

open Filter LieAlgebra LieSubalgebra Module Set Langlands.Shimura
open scoped Topology

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private abbrev Frame := Fin (LieAlgebra.rank ℝ R.lieAlgebra) → R.lieAlgebra

private abbrev frameForm (X Y : R.lieAlgebra) : ℝ :=
  involutionTraceForm R.dagger (X : A) (Y : A)

@[reducible] private def frameTraceCore : InnerProductSpace.Core ℝ R.lieAlgebra where
  inner := R.frameForm
  conj_inner_symm X Y := involutionTraceForm_comm R.dagger Y X
  re_inner_nonneg X := by
    by_cases h : X = 0
    · subst X
      change 0 ≤ involutionTraceForm R.dagger (0 : A) 0
      simp
    · exact (involutionTraceForm_self_pos R.dagger_isPositive
        (fun he => h (Subtype.ext he))).le
  add_left X Y Z := by
    change involutionTraceForm R.dagger ((X : A) + Y) Z =
      involutionTraceForm R.dagger (X : A) Z + involutionTraceForm R.dagger (Y : A) Z
    rw [map_add, LinearMap.add_apply]
  smul_left X Y r := by
    change involutionTraceForm R.dagger (r • (X : A)) Y =
      r * involutionTraceForm R.dagger (X : A) Y
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite X h := by
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive
      (fun he => hn (Subtype.ext he))).ne' h

/-- The trace-orthonormal frames of rank dimension with commuting entries and
involution-stable span. -/
def cartanFrames : Set (Fin (LieAlgebra.rank ℝ R.lieAlgebra) → R.lieAlgebra) :=
  {b | (∀ i j, R.frameForm (b i) (b j) = if i = j then 1 else 0) ∧
       (∀ i j, ⁅b i, b j⁆ = 0) ∧
       (∀ i, R.daggerLie (b i) = ∑ j, R.frameForm (R.daggerLie (b i)) (b j) • b j)}

private theorem isCompact_frameSphere : IsCompact {X : R.lieAlgebra | R.frameForm X X = 1} := by
  let T := (inferInstance : TopologicalSpace R.lieAlgebra)
  have hT : T = moduleTopology ℝ R.lieAlgebra :=
    topologicalSpace_eq_moduleTopology_of_normed R.lieAlgebra
  let core := R.frameTraceCore
  let normG := core.toNormedAddCommGroup
  let : NormedAddCommGroup R.lieAlgebra := normG
  let : MetricSpace R.lieAlgebra := normG.toMetricSpace
  let : PseudoMetricSpace R.lieAlgebra := normG.toMetricSpace.toPseudoMetricSpace
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T' := normG.toMetricSpace.toUniformSpace.toTopologicalSpace
  have hT' : T' = moduleTopology ℝ R.lieAlgebra :=
    @topologicalSpace_eq_moduleTopology_of_normed R.lieAlgebra normG inferInstance inferInstance
  let : ProperSpace R.lieAlgebra := FiniteDimensional.proper ℝ _
  have hset : {X : R.lieAlgebra | R.frameForm X X = 1} = Metric.sphere 0 1 := by
    ext X
    have hsq : R.frameForm X X = ‖X‖ ^ 2 := real_inner_self_eq_norm_sq X
    simp only [mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, hsq]
    constructor
    · intro h
      nlinarith [norm_nonneg X]
    · intro h
      rw [h, one_pow]
  have hc : @IsCompact R.lieAlgebra T' {X : R.lieAlgebra | R.frameForm X X = 1} := by
    rw [hset]
    exact isCompact_sphere (0 : R.lieAlgebra) 1
  exact (congrArg (fun t => @IsCompact R.lieAlgebra t _) (hT'.trans hT.symm)).mp hc

private theorem continuous_frameForm {E : Type*} [TopologicalSpace E] {f g : E → R.lieAlgebra}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => R.frameForm (f x) (g x)) := by
  exact (involutionTraceForm R.dagger).toContinuousBilinearMap.continuous₂.comp
    ((continuous_subtype_val.comp hf).prodMk (continuous_subtype_val.comp hg))

private theorem isClosed_cartanFrames : IsClosed R.cartanFrames := by
  have hd : Continuous R.daggerLie := R.daggerLie.toContinuousLinearMap.continuous
  have he (i : Fin (LieAlgebra.rank ℝ R.lieAlgebra)) : Continuous (fun b : R.Frame => b i) :=
    continuous_apply i
  have heq : R.cartanFrames =
    (⋂ i, ⋂ j, {b : R.Frame | R.frameForm (b i) (b j) = if i = j then 1 else 0}) ∩
    (⋂ i, ⋂ j, {b : R.Frame | ⁅b i, b j⁆ = 0}) ∩
    (⋂ i, {b : R.Frame | R.daggerLie (b i) = ∑ j, R.frameForm (R.daggerLie (b i)) (b j) • b j}) := by
    ext b
    simp only [cartanFrames, mem_inter_iff, mem_iInter, mem_ofPred_eq, and_assoc]
  rw [heq]
  refine (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (R.continuous_frameForm (he i) (he j)) continuous_const).inter ?_ |>.inter ?_
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have hi := continuous_subtype_val.comp (he i)
    have hj := continuous_subtype_val.comp (he j)
    convert isClosed_eq (hi.mul hj |>.sub (hj.mul hi)) (continuous_const (y := (0 : A))) using 1
    ext b
    change ⁅b i, b j⁆ = 0 ↔ ((⁅b i, b j⁆ : R.lieAlgebra) : A) = ((0 : R.lieAlgebra) : A)
    exact ⟨fun h => congrArg (fun X : R.lieAlgebra => (X : A)) h, Subtype.ext⟩
  · refine isClosed_iInter fun i => isClosed_eq (hd.comp (he i)) ?_
    exact continuous_finsetSum _ fun j _ => (R.continuous_frameForm (hd.comp (he i)) (he j)).smul (he j)

private theorem isCompact_cartanFrames : IsCompact R.cartanFrames := by
  refine (isCompact_pi_infinite (fun _ => R.isCompact_frameSphere)).of_isClosed_subset
    R.isClosed_cartanFrames ?_
  intro b hb i
  change R.frameForm (b i) (b i) = 1
  simpa using hb.1 i i

private def frameSubalgebra (b : R.Frame) : LieSubalgebra ℝ R.lieAlgebra :=
  LieSubalgebra.lieSpan ℝ R.lieAlgebra (range b)

private theorem frameSubalgebra_toSubmodule {b : R.Frame} (hb : b ∈ R.cartanFrames) :
    (R.frameSubalgebra b).toSubmodule = Submodule.span ℝ (range b) :=
  LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hb.2.1 i j)

private theorem finrank_frameSubalgebra {b : R.Frame} (hb : b ∈ R.cartanFrames) :
    finrank ℝ (R.frameSubalgebra b) = LieAlgebra.rank ℝ R.lieAlgebra := by
  let core := R.frameTraceCore
  let : NormedAddCommGroup R.lieAlgebra := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  have ho : Orthonormal ℝ b := (orthonormal_iff_ite).2 hb.1
  change finrank ℝ (R.frameSubalgebra b).toSubmodule = _
  rw [R.frameSubalgebra_toSubmodule hb, finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]

private theorem lie_eq_zero_of_mem_frameSubalgebra {b : R.Frame} (hb : b ∈ R.cartanFrames)
    {X Y : R.lieAlgebra} (hX : X ∈ R.frameSubalgebra b) (hY : Y ∈ R.frameSubalgebra b) :
    ⁅X, Y⁆ = 0 := by
  have hle (i : Fin (LieAlgebra.rank ℝ R.lieAlgebra)) :
      (R.frameSubalgebra b).toSubmodule ≤ LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra (b i)) := by
    rw [R.frameSubalgebra_toSubmodule hb, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hb.2.1 i j
  have hleY : (R.frameSubalgebra b).toSubmodule ≤ LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra Y) := by
    rw [R.frameSubalgebra_toSubmodule hb, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change ⁅Y, b i⁆ = 0
    rw [← lie_skew, show ⁅b i, Y⁆ = 0 from hle i hY, neg_zero]
  rw [← lie_skew, show ⁅Y, X⁆ = 0 from hleY hX, neg_zero]

private theorem isCartanSubalgebra_frameSubalgebra {b : R.Frame} (hb : b ∈ R.cartanFrames) :
    R.IsCartanSubalgebra (R.frameSubalgebra b) := by
  refine R.isCartanSubalgebra_of_finrank_eq_rank_of_dagger_stable
    (fun _ hX _ hY => R.lie_eq_zero_of_mem_frameSubalgebra hb hX hY) ?_
    (R.finrank_frameSubalgebra hb)
  suffices (R.frameSubalgebra b).toSubmodule ≤ (R.frameSubalgebra b).toSubmodule.comap R.daggerLie
    from fun _ hX => this hX
  conv_lhs => rw [R.frameSubalgebra_toSubmodule hb]
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change R.daggerLie (b i) ∈ (R.frameSubalgebra b).toSubmodule
  rw [hb.2.2 i]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (LieSubalgebra.subset_lieSpan (mem_range_self j))

private theorem exists_frameSubalgebra_eq {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsThetaStableCartan h) : ∃ b ∈ R.cartanFrames, R.frameSubalgebra b = h := by
  let core := R.frameTraceCore
  let : NormedAddCommGroup R.lieAlgebra := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let b₀ : OrthonormalBasis (Fin (LieAlgebra.rank ℝ R.lieAlgebra)) ℝ h.toSubmodule :=
    (stdOrthonormalBasis ℝ h.toSubmodule).reindex (finCongr (R.finrank_cartan_eq_rank hh.1))
  let b : R.Frame := fun i => (b₀ i : R.lieAlgebra)
  have ho : Orthonormal ℝ b := by
    exact b₀.orthonormal
  have hd (i : Fin (LieAlgebra.rank ℝ R.lieAlgebra)) : R.daggerLie (b i) ∈ h.toSubmodule := by
    have he : R.lieCartan (b i) ∈ h.toSubmodule.map R.lieCartan := ⟨b i, (b₀ i).2, rfl⟩
    rw [hh.2] at he
    change -(R.daggerLie (b i)) ∈ h.toSubmodule at he
    simpa only [neg_neg] using h.toSubmodule.neg_mem he
  have hb : b ∈ R.cartanFrames := by
    refine ⟨(orthonormal_iff_ite).1 ho, ?_, ?_⟩
    · let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh.1
      intro i j
      exact congrArg (fun Z : h => (Z : R.lieAlgebra)) (trivial_lie_zero h h (b₀ i) (b₀ j))
    · intro i
      let X : h.toSubmodule := ⟨R.daggerLie (b i), hd i⟩
      have he := congrArg (fun x : h.toSubmodule => (x : R.lieAlgebra)) (b₀.sum_repr' X)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at he
      change (∑ j, R.frameForm (b j) (R.daggerLie (b i)) • b j) = R.daggerLie (b i) at he
      refine he.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      change involutionTraceForm R.dagger (b j : A) (R.daggerLie (b i) : A) • b j = _
      exact congrArg (· • b j)
        (involutionTraceForm_comm R.dagger (b j : A) (R.daggerLie (b i) : A))
  refine ⟨b, hb, LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · change R.frameSubalgebra b ≤ h
    exact LieSubalgebra.lieSpan_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b₀ i).2)
  · exact (R.finrank_frameSubalgebra hb).trans (R.finrank_cartan_eq_rank hh.1).symm

private theorem engel_eq_of_mem_lieRegularSet {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {Y : R.lieAlgebra} (hY : Y ∈ R.lieRegularSet) (hm : Y ∈ h) :
    engel ℝ Y = h := by
  apply Eq.symm
  refine LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
  · intro Z hZ
    change Z ∈ engel ℝ Y
    rw [mem_engel_iff]
    refine ⟨1, ?_⟩
    rw [pow_one]
    let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh
    exact congrArg (fun T : h => (T : R.lieAlgebra)) (trivial_lie_zero h h ⟨Y, hm⟩ ⟨Z, hZ⟩)
  · exact (R.finrank_cartan_eq_rank hh).trans
      ((LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℝ Y).mp hY).symm

/-- The subalgebras of sufficiently nearby Lie regular elements are conjugate by the zero group
 to the Cartan subalgebra of a given regular element. -/
theorem eventually_exists_conjSubalgebra_eq_engel (hI : R.IsInnerType)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    {X : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements h) :
    ∀ᶠ Y in 𝓝 X, Y ∈ R.lieRegularSet ∧
      ∃ g : R.zeroGroup, R.conjSubalgebra (g : G) h = engel ℝ Y := by
  have hk := R.ker_ad_eq_of_mem_cartanRegularElements hh hX
  have hc := R.isCompl_range_ad_of_mem_cartanRegularElements hh hX
  have hc' : IsCompl (LinearMap.range (LieAlgebra.ad ℝ R.lieAlgebra X))
      (LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra X)) := hk.symm ▸ hc
  obtain ⟨e, h0, he⟩ := R.exists_lieAlgebraConjugationSlice_chart X hc'
  have hex : e 0 = X := (he h0).trans (R.lieAlgebraConjugationSlice_zero X)
  have hXt : X ∈ e.target :=
    (congrArg (fun Y : R.lieAlgebra => Y ∈ e.target) hex).mp (e.map_source h0)
  filter_upwards [e.open_target.mem_nhds hXt,
    R.isOpen_lieRegularSet.mem_nhds (R.mem_lieRegularSet_of_mem_cartanRegularElements hh hX)] with Y hYe hYr
  let z := e.symm Y
  let g := R.exp (-(z.1 : R.lieAlgebra))
  have hY : R.adjoint g (X + z.2) = Y :=
    (he (e.map_target hYe)).symm.trans (e.right_inv hYe)
  have hz : (z.2 : R.lieAlgebra) ∈ h.toSubmodule := hk ▸ z.2.property
  obtain ⟨g₀, hg₀⟩ := R.exists_adjoint_eq_of_zeroGroup hI g
  have hm : Y ∈ R.conjSubalgebra (g₀ : G) h := by
    refine ⟨X + z.2, h.add_mem hX.1 hz, ?_⟩
    change R.adjoint (g₀ : G) (X + z.2) = Y
    rw [hg₀, hY]
  exact ⟨hYr, g₀, (R.engel_eq_of_mem_lieRegularSet
    (R.isCartanSubalgebra_conjSubalgebra (g₀ : G) hh) hYr hm).symm⟩

private theorem eventually_conj_frameSubalgebra (hI : R.IsInnerType) {b : R.Frame}
    (hb : b ∈ R.cartanFrames) : ∀ᶠ b' in 𝓝 b, b' ∈ R.cartanFrames →
      ∃ g : R.zeroGroup, R.conjSubalgebra (g : G) (R.frameSubalgebra b) = R.frameSubalgebra b' := by
  have hh := R.isCartanSubalgebra_frameSubalgebra hb
  obtain ⟨X, hX⟩ := R.cartanRegularElements_nonempty hh
  have hm : X ∈ Submodule.span ℝ (range b) := R.frameSubalgebra_toSubmodule hb ▸ hX.1
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  let f (z : R.Frame) := ∑ i, c i • z i
  have hf : Continuous f := continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (c i)
  have hfb : f b = X := hc
  have ht : Tendsto f (𝓝 b) (𝓝 X) := by
    rw [← hfb]
    exact hf.continuousAt
  filter_upwards [ht.eventually (R.eventually_exists_conjSubalgebra_eq_engel hI hh hX)] with b' hy hb'
  obtain ⟨hr, g, hg⟩ := hy
  have hmem : f b' ∈ (R.frameSubalgebra b').toSubmodule :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (LieSubalgebra.subset_lieSpan (mem_range_self i))
  exact ⟨g, hg.trans (R.engel_eq_of_mem_lieRegularSet (R.isCartanSubalgebra_frameSubalgebra hb') hr hmem)⟩

private theorem conjSubalgebra_mul (g k : G) (h : LieSubalgebra ℝ R.lieAlgebra) :
    R.conjSubalgebra (g * k) h = R.conjSubalgebra g (R.conjSubalgebra k h) := by
  ext X
  change (∃ Y ∈ h, R.adjoint (g * k) Y = X) ↔
    ∃ Z ∈ R.conjSubalgebra k h, R.adjoint g Z = X
  rw [map_mul]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨R.adjoint k Y, ⟨Y, hY, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    exact ⟨Y, hY, rfl⟩

/-- In inner type, finitely many Cartan subalgebras represent all adjoint conjugacy classes
 under the zero group. -/
theorem exists_finset_cartanSubalgebra_conj (hI : R.IsInnerType) :
    ∃ S : Finset (LieSubalgebra ℝ R.lieAlgebra),
      (∀ h ∈ S, R.IsCartanSubalgebra h) ∧
      ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
        ∃ h' ∈ S, ∃ g : R.zeroGroup, R.conjSubalgebra (g : G) h = h' := by
  classical
  have hlocal (b : ↥R.cartanFrames) :=
    eventually_nhds_iff.mp (R.eventually_conj_frameSubalgebra hI b.2)
  choose U hU hUo hbU using hlocal
  obtain ⟨t, ht⟩ := R.isCompact_cartanFrames.elim_finite_subcover U hUo
    (fun b hb => mem_iUnion.mpr ⟨⟨b, hb⟩, hbU ⟨b, hb⟩⟩)
  refine ⟨t.image (fun b => R.frameSubalgebra b.1), ?_, ?_⟩
  · intro h hh
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hh
    exact R.isCartanSubalgebra_frameSubalgebra b.2
  · intro h hh
    obtain ⟨g, hg⟩ := R.exists_thetaStableCartan_conj hI hh
    obtain ⟨b, hb, he⟩ := R.exists_frameSubalgebra_eq hg
    obtain ⟨b', hb', hbU'⟩ := mem_iUnion₂.mp (ht hb)
    obtain ⟨k, hk⟩ := hU b' b hbU' hb
    refine ⟨R.frameSubalgebra b'.1, Finset.mem_image.mpr ⟨b', hb', rfl⟩, k⁻¹ * g, ?_⟩
    change R.conjSubalgebra ((k : G)⁻¹ * (g : G)) h = R.frameSubalgebra b'.1
    rw [R.conjSubalgebra_mul, ← he, ← hk, ← R.conjSubalgebra_mul, inv_mul_cancel]
    ext X
    change (∃ Y ∈ R.frameSubalgebra b'.1, R.adjoint 1 Y = X) ↔ X ∈ R.frameSubalgebra b'.1
    simp

end Langlands.RealReductive.RealReductiveGroup
