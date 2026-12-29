import Langlands.Stabilization.Local.WeightedPadic.WeightedCharacter
import Langlands.Stabilization.Local.WeightedReal.RegularWeightProof
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.LinearAlgebra.FiniteRankTraceExact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Construction of the p-adic weighted character from finite blocks -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis JacquetLanglands Spectral HeightChart WeightedReal

universe u v w r s t z

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {S : Set (RealTorus Λ)}
  {I : Type t} {D : I → WeightBlock.{v,w,r,s} Λ V a}

theorem WeightBlock.Regular.continuous_weight {P : WeightBlock.{v,w,r,s} Λ V a}
    (h : P.Regular R S) : Continuous P.weight := by
  have hd : Continuous P.den := by
    unfold den Finsupp.sum
    exact continuous_finsetSum _ fun x _ => (phase_continuous x).mul continuous_const
  unfold weight Finsupp.sum
  exact (hd.inv₀ h.1).smul (continuous_finsetSum _ fun x _ =>
    (phase_continuous x).smul continuous_const)

section
omit [FiniteDimensional ℝ B]

/-- Test in the algebraic dual to extend compatibility without topologizing `V`. -/
private theorem agree_on_blocks (hd : Dense S) (hc : CompatibleBlocks D S)
    (hw : ∀ i, Continuous (D i).weight) (μ : RealTorus Λ)
    (i j : I) (x : (D i).H) (y : (D j).H) (e : (D i).incl x = (D j).incl y) :
    (D i).incl ((D i).weight μ x) = (D j).incl ((D j).weight μ y) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  have cont (k : I) (v : (D k).H) :
      Continuous fun t => l ((D k).incl ((D k).weight t v)) :=
    (l.comp (D k).incl).continuous_of_finiteDimensional.comp
      ((hw k).clm_apply continuous_const)
  have eq : Set.EqOn (fun t => l ((D i).incl ((D i).weight t x)))
      (fun t => l ((D j).incl ((D j).weight t y))) S :=
    fun t ht => congrArg l (hc.2 t ht i j x y e)
  exact eq.closure (cont i x) (cont j y) (hd μ)

/-- The images on single vectors glue by compatibility. Coverage of pairs gives
additivity, even if there is no directed system of inclusions between the blocks. -/
theorem CompatibleBlocks.existsUnique (hc : CompatibleBlocks D S) (hd : Dense S)
    (hw : ∀ i, Continuous (D i).weight) : ∃! W, HasBlockWeights D W := by
  have images (μ : RealTorus Λ) (v : V) : ∃ w : V, ∀ i (x : (D i).H),
      (D i).incl x = v → w = (D i).incl ((D i).weight μ x) := by
    obtain ⟨j, ⟨y, hy⟩, -⟩ := hc.1 v v
    exact ⟨_, fun i x hx => agree_on_blocks hd hc hw μ j i y x (hy.trans hx.symm)⟩
  choose F hF using images
  have eval (μ : RealTorus Λ) (i : I) (x : (D i).H) :
      F μ ((D i).incl x) = (D i).incl ((D i).weight μ x) := hF μ _ i x rfl
  let W : RealTorus Λ → Module.End ℂ V := fun μ => {
    toFun := F μ
    map_add' := by
      intro v w
      obtain ⟨i, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hc.1 v w
      rw [← map_add, eval, eval, eval, map_add, map_add]
    map_smul' := by
      intro c v
      obtain ⟨i, ⟨x, rfl⟩, -⟩ := hc.1 v v
      rw [← map_smul, eval, eval, map_smul, map_smul, RingHom.id_apply] }
  refine ⟨W, eval, ?_⟩
  intro W' hW'
  funext μ
  apply LinearMap.ext
  intro v
  obtain ⟨i, ⟨x, rfl⟩, -⟩ := hc.1 v v
  exact (hW' μ i x).trans (eval μ i x).symm

end

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {W : RealTorus Λ → Module.End ℂ V} {P : InducedAction Λ G V}
  {dg : Measure G} [dg.IsHaarMeasure]

/-- Move the weight past the finite-rank integrated action, including its origin operator. -/
theorem InducedAction.weightedCharacter_eq_trace (P : InducedAction Λ G V)
    (dg : Measure G) [dg.IsHaarMeasure] (W : RealTorus Λ → Module.End ℂ V)
    (μ : RealTorus Λ) (f : SchwartzBruhat G) :
    P.weightedCharacter dg W μ f = FiniteRankEnd.trace
      ⟨(W μ).comp (P.integrated dg μ f).val, (P.integrated dg μ f).property.comp_left _⟩ :=
  (FiniteRankEnd.trace_comp_of_hasNoetherianRange (P.integrated dg μ f).val
    (P.integrated dg μ f).property (W μ)).symm

section
omit [FiniteDimensional ℝ B]

/-- Any factorization through a block computes the character, with the weight
acting on the output of the compression. -/
theorem HasBlockWeights.weightedCharacter_eq_block (hW : HasBlockWeights D W)
    (μ : RealTorus Λ) (f : SchwartzBruhat G) (i : I) (U : V →ₗ[ℂ] (D i).H)
    (hU : (P.integrated dg μ f).val = (D i).incl.comp U) :
    P.weightedCharacter dg W μ f =
      weightedBlock ((D i).weight μ) (U.comp (D i).incl).toContinuousLinearMap := by
  rw [InducedAction.weightedCharacter_eq_trace]
  refine FiniteRankEnd.trace_eq_of_factorization _
    (((D i).weight μ).toLinearMap.comp U) (D i).incl ?_
  change (W μ).comp (P.integrated dg μ f).val = _
  rw [hU]
  exact LinearMap.ext fun v => hW μ i (U v)

theorem HasBlockWeights.continuous_weightedCharacter (hW : HasBlockWeights D W)
    (hw : ∀ i, Continuous (D i).weight) (hf : P.Factors dg D) (f : SchwartzBruhat G) :
    Continuous fun μ => P.weightedCharacter dg W μ f := by
  obtain ⟨i, U, hU, hu⟩ := hf f
  simp_rw [fun μ => hW.weightedCharacter_eq_block μ f i (U μ) (hU μ),
    weightedBlock, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ (D i).H)]
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.inner ((hw i).clm_apply (hu.clm_apply continuous_const))

end

variable {F : Type z} [AddCommGroup F] [Module ℝ F] {Γ : AddSubgroup F}
  {C : HeightChart G Γ} {ι : RealTorus Γ →+ RealTorus Λ}

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A fixed ambient shift preserves the regular chamber data. Continuity extends
this equality across the exceptional parameters. -/
theorem AmbientTwists.weight_invariant (ht : AmbientTwists D P C ι S)
    (hd : Dense S) (hr : ∀ i, (D i).Regular R S)
    (hu : ∃! W, HasBlockWeights D W) (hW : HasBlockWeights D W)
    (μ : RealTorus Λ) (ν : RealTorus Γ) : W (μ + ι ν) = W μ := by
  have hshift : HasBlockWeights D (fun t => W (t + ι ν)) := by
    intro t i x
    have eq : Set.EqOn (fun m => (D i).weight (m + ι ν)) (D i).weight S := by
      intro m hm
      obtain ⟨hm', hj⟩ := (ht m ν).2.2 hm
      change (D i).weight (m + ι ν) = (D i).weight m
      rw [← ((hr i).2 _ hm').2, (hj i).1, (hj i).2, ((hr i).2 _ hm).2]
    have cont := (hr i).continuous_weight
    have he : (D i).weight (t + ι ν) = (D i).weight t :=
      eq.closure (cont.comp (continuous_id.add continuous_const)) cont (hd t)
    exact (hW (t + ι ν) i x).trans (by rw [he])
  exact congrFun (hu.unique hshift hW) μ

omit [FiniteDimensional ℝ B] in
/-- On the height slice, the phase from twisting the representation and the
phase of the origin combine to give exactly the phase of the slice. -/
theorem AmbientTwists.centralEquivariant (ht : AmbientTwists D P C ι S)
    (dg : Measure G) [dg.IsHaarMeasure] (hinv : ∀ μ ν, W (μ + ι ν) = W μ) :
    CentralEquivariant C ι (P.weightedCharacter dg W) := by
  intro μ ν y f
  obtain ⟨hρ, ho, -⟩ := ht μ ν
  have shift : P.weightedCharacter dg W (μ + ι ν) =
      imaginaryTrace C.linear C.loc C.origin dg (P.ρ μ) (P.admissible μ)
        ((P.origin μ).comp (W μ)) ν := by
    unfold InducedAction.weightedCharacter imaginaryTrace
    rw [hinv, ho, LinearMap.smul_comp]
    congr 1
  have cut : heightMultiply C.linear C.loc C.origin (fun x => phase x ν)
      (C.compactCut (point y) f) = phase y ν • C.compactCut (point y) f := by
    apply Subtype.ext
    funext g
    change phase (C.height g) ν * (point y (C.height g) * f g) =
      phase y ν * (point y (C.height g) * f g)
    by_cases h : C.height g = y <;> simp [HeightChart.point, h]
  rw [shift, imaginaryTrace_eq_heightMultiply, cut, map_smul, smul_eq_mul]
  rfl

/-- The weighted character on the imaginary torus, obtained by gluing the
finite regular weights and evaluating the resulting finite-rank trace. -/
theorem weightedCharacter : WeightedCharacterStatement.{u,v,w,r,s,t,z} := by
  intro G _ _ _ _ _ _ _ _ E _ _ Λ V _ _ B _ _ _ R a I D P dg _ S
    hΛ hR ha hd hr hc hf
  have hw : ∀ i, Continuous (D i).weight := fun i => (hr i).continuous_weight
  have hu := hc.existsUnique hd hw
  refine ⟨hw, ?_, hu, ?_⟩
  · intro i μ hμ
    obtain ⟨hdata, he⟩ := (hr i).2 μ hμ
    rw [← he]
    exact (regularWeight R a hR ha _ _ hdata).2.2.2.1
  intro W hW
  have hcont := hW.continuous_weightedCharacter hw hf
  refine ⟨P.weightedCharacter_eq_trace dg W, hW.weightedCharacter_eq_block,
    ?_, hcont, ?_, ?_⟩
  · intro μ hμ f
    let T := Character.finiteRankIntegratedAction dg (P.ρ μ) (P.admissible μ) f
    unfold InducedAction.weightedCharacter
    rw [hμ]
    exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange T.val T.property (W μ)).symm
  · intro σ _ _ X f
    have : CompactSpace (RealTorus Λ) := hΛ.compact
    exact ((phase_continuous (-X)).mul (hcont f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro F _ _ Γ C ι ht
    have hinv := ht.weight_invariant hd hr hu hW
    exact ⟨hinv, ht.centralEquivariant dg hinv⟩

end Langlands.Stabilization.Local.WeightedPadic
