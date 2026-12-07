import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations
import Langlands.Representation.Archimedean.RealStandardModuleAdmissible
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible
import Langlands.Global.RankinSelberg.RealStandardCompactBanachAction
import Langlands.Global.RankinSelberg.ComplexGodementStandardGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningHeightBound
import Langlands.Group.GL.SingletonBlocks

/-!
# Tempered blocks as products of discrete-series blocks

The real and complex standard modules give smooth function blocks with moderate growth.
For a tempered Langlands list, each entry gives an irreducible admissible discrete-series
block. Their normalized induction with twist zero is equivalent to the original block
on the `K`-finite vectors. See the paired Markdown.
-/

noncomputable section

open scoped Matrix.Norms.Operator Manifold TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open LeviTensor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The smooth real standard module considered as an actual function block. -/
def realStandardBlock (n : ℕ) (ds : List RealBlock) : Block ℝ n where
  space := realStandardModule n ds
  smooth _ hf := contMDiff_of_mem_realStandardModule hf
  translate g _ hf := rightTranslation_mem_realStandardModule_of_mem hf g
  derivative X _ hf := rightDerivative_mem_realStandardModule_of_mem hf X
  moderateGrowth f hf := by
    let m := RealStandardCompactBanach.embed ds ⟨f, hf⟩
    let R := RealStandardCompactBanach.representation (n := n) ds
    obtain ⟨C, d, -, hC⟩ := exists_norm_le_unitHeight_pow ℝ n R
      (RealStandardCompactBanach.isContinuousRepresentation ds)
    refine ⟨C * ‖m‖, d, fun g => ?_⟩
    have he : (R g m).val (1 : Matrix.unitaryGroup (Fin n) ℝ) = f g := by
      simp [R, m]
    calc
      ‖f g‖ = ‖(R g m).val 1‖ := congrArg norm he.symm
      _ ≤ ‖R g m‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖R g‖ * ‖m‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * unitHeight g ^ d) * ‖m‖ := mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _)
      _ = _ := by ring

/-- A positive-rank complex standard module of a list of the corresponding length
considered as an actual function block. -/
def complexStandardBlock (n : ℕ) (ds : List ComplexCharacterData) (hn : 0 < n)
    (hlen : ds.length = n) : Block ℂ n where
  space := complexStandardModule n ds
  smooth _ hf := hf.1
  translate g _ hf := rightTranslation_mem_principalSeries _ hf g
  derivative X _ hf := rightDerivative_mem_principalSeries _ hf X
  moderateGrowth f hf := by
    obtain ⟨d, hd⟩ := ComplexGodement.exists_height_bound_standard hn ds hlen
    obtain ⟨C, hC, hbound⟩ := hd f hf
    refine ⟨C * (2 * (n : ℝ) ^ 2) ^ d, 2 * d, fun g => (hbound g).trans ?_⟩
    have hval (i j : Fin n) : ‖(g : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ unitHeight g :=
      (HeightBound.norm_apply_le_norm _ _ _).trans (norm_val_le_unitHeight g)
    have hinv (i j : Fin n) :
        ‖((g⁻¹ : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ unitHeight g :=
      (HeightBound.norm_apply_le_norm _ _ _).trans (norm_inv_le_unitHeight g)
    have hheight : complexMatrixHeight g ≤ (2 * (n : ℝ) ^ 2) * unitHeight g ^ 2 := by
      unfold complexMatrixHeight
      calc
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (unitHeight g ^ 2 + unitHeight g ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hval i j) _)
              (pow_le_pow_left₀ (norm_nonneg _) (hinv i j) _)
        _ = _ := by simp; ring
    calc
      _ ≤ C * ((2 * (n : ℝ) ^ 2) * unitHeight g ^ 2) ^ d :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by unfold complexMatrixHeight; positivity) hheight _) hC
      _ = _ := by rw [mul_pow, pow_mul, mul_assoc]

/-- A real singleton standard block is irreducible admissible. -/
theorem isIrreducibleAdmissible_realStandardBlock_singleton (x : RealBlock) :
    (realStandardBlock x.rank [x]).IsIrreducibleAdmissible :=
  ⟨realTemperedStandardIrreducible x.rank [x] (RealCartanBlockLayout.realRank_singleton x)
      (by simp), realStandardAdmissible _ _⟩

/-- A complex character standard block is irreducible admissible. -/
theorem isIrreducibleAdmissible_complexStandardBlock_singleton (x : ComplexCharacterData) :
    (complexStandardBlock 1 [x] Nat.one_pos rfl).IsIrreducibleAdmissible :=
  ⟨complexTemperedStandardIrreducible 1 [x] rfl (by simp),
    PrincipalSeries.isAdmissibleGKModule_principalSeriesRep ℂ 1 _⟩

private theorem id_ne_zero_of_nontrivial {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Nontrivial V) : (LinearMap.id : V →ₗ[ℂ] V) ≠ 0 := by
  let _ : Nontrivial V := hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact fun h => hv (LinearMap.congr_fun h v)

/-- A positive-weight real singleton is a Langlands parameter for its own standard block.
For a character singleton the weight condition is vacuous. -/
theorem isRealLanglandsParameter_realStandardBlock_singleton (x : RealBlock)
    (hpos : ∀ d : ComplexCharacterData, x = RealBlock.induced d → 0 < d.weight) :
    IsRealLanglandsParameter (realStandardBlock x.rank [x]) [x] := by
  refine ⟨RealCartanBlockLayout.realRank_singleton x, by simp [IsRealLanglandsOrdered],
    fun d hd => hpos d (List.mem_singleton.mp hd).symm, LinearMap.id,
    id_ne_zero_of_nontrivial (isIrreducibleAdmissible_realStandardBlock_singleton x).1.1, ?_⟩
  exact isRealStandardIntertwiner_of_mem
    (HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

/-- The complex character list `[x]` is a Langlands parameter for its own standard block. -/
theorem isComplexLanglandsParameter_complexStandardBlock_singleton (x : ComplexCharacterData) :
    IsComplexLanglandsParameter (complexStandardBlock 1 [x] Nat.one_pos rfl) [x] := by
  refine ⟨rfl, by simp [IsComplexLanglandsOrdered], LinearMap.id,
    id_ne_zero_of_nontrivial (isIrreducibleAdmissible_complexStandardBlock_singleton x).1.1, ?_⟩
  exact isComplexStandardIntertwining_of_mem
    (HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

private theorem productPresentation_of_equiv {F : Type} [RCLike F] {n : ℕ}
    {b : Block F n} {B : BlockShape n} {δ : Blocks F B} {v : Fin B.length → ℝ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) F) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hV : IsIrreducibleGKModule ρ π) (hb : b.IsIrreducibleAdmissible)
    (e : V ≃ₗ[ℂ] inducedKFinite δ (fun i => (v i : ℂ)))
    (he : e.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners ρ π
      (inducedRep δ fun i => (v i : ℂ)) (inducedLie δ fun i => (v i : ℂ)))
    (A : V →ₗ[ℂ] b.KFinite) (hA0 : A ≠ 0)
    (hA : A ∈ HarishChandraPair.coefficientIntertwiners ρ π b.gkRep b.gkLie) :
    IsProductPresentation b B δ v := by
  obtain ⟨hK, hL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hA
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    rcases hV.2 (LinearMap.ker A)
      (fun k w hw => by rw [LinearMap.mem_ker, hK, LinearMap.mem_ker.mp hw, map_zero])
      (fun X w hw => by rw [LinearMap.mem_ker, hL, LinearMap.mem_ker.mp hw, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hA0
  have hsurj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top]
    rcases hb.1.2 (LinearMap.range A)
      (fun k _ ⟨w, hw⟩ => ⟨ρ k w, by rw [hK, hw]⟩)
      (fun X _ ⟨w, hw⟩ => ⟨π X w, by rw [hL, hw]⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hA0
    · exact h
  obtain ⟨heK, heL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (symm_mem_coefficientIntertwiners e he)
  refine ⟨A.comp e.symm.toLinearMap, HarishChandraPair.mem_coefficientIntertwiners.mpr ?_,
    ⟨hinj.comp e.symm.injective, hsurj.comp e.symm.surjective⟩⟩
  exact ⟨fun k w => by simp only [LinearMap.comp_apply, heK, hK],
    fun X w => by simp only [LinearMap.comp_apply, heL, hL]⟩

/-- An irreducible admissible tempered block of `GL_n(ℝ)` is a product at twist zero of
irreducible admissible discrete-series blocks. -/
theorem real_tempered_discrete_product (n : ℕ) (b : Block ℝ n) (hb : b.IsIrreducibleAdmissible)
    (ht : IsTemperedBlock realParameterSystem b) :
    ∃ (B : BlockShape n) (δ : Blocks ℝ B),
      (∀ j, (δ j).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ j) t) ∧
        IsProductPresentation b B δ (fun _ => 0) := by
  obtain ⟨ds, ⟨hrank, -, hpos, A, hA0, hA⟩, hexp⟩ := ht
  change ∀ x ∈ ds, realBlockExponent x = 0 at hexp
  let x : Fin ds.length → RealBlock := ds.get
  let B : BlockShape n :=
    { length := ds.length
      size i := (x i).rank
      positive := RealCartanBlockLayout.blockSizes_pos x
      sum_eq := by
        rw [← RealCartanBlockLayout.realRank_ofFn, List.ofFn_get]
        exact hrank }
  let δ : Blocks ℝ B := fun i => realStandardBlock (x i).rank [x i]
  have hx (i : Fin B.length) : x i ∈ ds := List.get_mem ds i
  have hxpos (i : Fin B.length) (d : ComplexCharacterData) (h : x i = .induced d) :
      0 < d.weight := hpos d (h ▸ hx i)
  have hδ (i : Fin B.length) : (δ i).IsIrreducibleAdmissible :=
    isIrreducibleAdmissible_realStandardBlock_singleton (x i)
  have hparam (i : Fin B.length) : IsRealLanglandsParameter (δ i) [x i] :=
    isRealLanglandsParameter_realStandardBlock_singleton (x i) (hxpos i)
  have hdisc (i : Fin B.length) : realParameterSystem.IsDiscrete (x i) := by
    refine ⟨hexp _ (hx i), ?_⟩
    split
    · trivial
    · exact hxpos i _ (by assumption)
  have htw (y : RealBlock) : RealComplexTwist.realBlockComplexTwist 0 y = y := by
    cases y <;> simp [RealComplexTwist.realBlockComplexTwist,
      RealCharacterCrossing.charData_eta, characterOfParams_eta]
  have hlist : ds = realTwistedList x (fun _ => 0) := by
    simp only [realTwistedList, htw, x, List.ofFn_get]
  obtain ⟨e, he⟩ := exists_realInducedEquiv δ (fun _ => (0 : ℂ)) x hδ hparam ds hlist
  have hV := realTemperedStandardIrreducible n ds hrank
    (fun y hy z hz => by rw [hexp y hy, hexp z hz])
  refine ⟨B, δ, fun i => ⟨hδ i, _, x i, hparam i, hdisc i, rfl⟩, ?_⟩
  exact productPresentation_of_equiv (v := fun _ => 0) hV hb e he A hA0
    (HarishChandraPair.mem_coefficientIntertwiners.mpr
      ⟨hA.map_realStandardRep, hA.map_realStandardLie⟩)

/-- An irreducible admissible tempered block of `GL_n(ℂ)` is a product at twist zero of
irreducible admissible character blocks. -/
theorem complex_tempered_discrete_product (n : ℕ) (b : Block ℂ n)
    (hb : b.IsIrreducibleAdmissible) (ht : IsTemperedBlock complexParameterSystem b) :
    ∃ (B : BlockShape n) (δ : Blocks ℂ B),
      (∀ j, (δ j).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock complexParameterSystem (δ j) t) ∧
        IsProductPresentation b B δ (fun _ => 0) := by
  obtain ⟨ds, ⟨hlen, -, A, hA0, hA⟩, hexp⟩ := ht
  change ∀ x ∈ ds, x.exponent.re = 0 at hexp
  subst n
  let x : Fin ds.length → ComplexCharacterData := ds.get
  let B := BlockShape.singletons ds.length
  let δ : Blocks ℂ B := fun i => complexStandardBlock 1 [x i] Nat.one_pos rfl
  have hδ (i : Fin B.length) : (δ i).IsIrreducibleAdmissible :=
    isIrreducibleAdmissible_complexStandardBlock_singleton (x i)
  have hparam (i : Fin B.length) : IsComplexLanglandsParameter (δ i) [x i] :=
    isComplexLanglandsParameter_complexStandardBlock_singleton (x i)
  have hlist : ds = complexTwistedList x (fun _ => 0) := by
    simp only [complexTwistedList, add_zero, characterOfParams_eta, x, List.ofFn_get]
  obtain ⟨e, he⟩ := exists_complexInducedEquiv δ (fun _ => (0 : ℂ)) x hδ hparam ds hlist
  have hV := complexTemperedStandardIrreducible ds.length ds rfl
    (fun y hy z hz => by rw [hexp y hy, hexp z hz])
  refine ⟨B, δ, fun i => ⟨hδ i, _, x i, hparam i, hexp _ (List.get_mem ds i), rfl⟩, ?_⟩
  exact productPresentation_of_equiv (v := fun _ => 0) hV hb e he A hA0
    (HarishChandraPair.mem_coefficientIntertwiners.mpr
      ⟨hA.map_complexStandardRep, hA.map_complexStandardLie⟩)

end Langlands.NormalizedIntertwining.Archimedean
