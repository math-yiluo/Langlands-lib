import Langlands.Global.AdelicNormOneWeakExponentSeparation
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof
import Langlands.Global.AdelicStandardConstantTerm

/-! # Central support of weak terms on norm-one points -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions HarishChandraSchwartz
  InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "Fun" => (A → ℂ)
local notation "P" => fam.P J
local notation "Gt" => fam.P fam.top
local notation "Pt" => fam.positiveSplitComponent fam.top
local notation "Aut" => fam.automorphicSubmodule hsmooth Kinf rho fam.top
local notation "CT" => fam.constantTerm J

local instance weakCentralSupportCommGroup (I : StandardIndex F G fam.i fam.ν) :
    CommGroup (fam.positiveSplitComponent I) where
  toGroup := inferInstance
  mul_comm a b := Subtype.ext (fam.positiveSplitComponent_mul_comm I a.property b.property)

set_option maxHeartbeats 1700000 in
private theorem constantTerm_mem_genEigenspace_of_topExponent (b : Pt)
    {f : Fun} (hf : fam.IsAutomorphicOn hsmooth Kinf rho fam.top f)
    {lam : ComplexCharacterParameter F Gt} (hexp : fam.HasExponent fam.top lam f) :
    let a := fam.splitLift (fam.le_top J) b
    (CT f) ∈ Module.End.maxGenEigenspace (fam.splitComponentRepresentation J a)
      (parameterPower F Gt lam b.val) := by
  intro a
  let v := lam + halfModulusParameter F Gt
  let D := fam.unnormalizedExponentDifference fam.top v b
  let S : Module.End ℂ Fun := fam.splitComponentRepresentation J a
  have hrad : fam.IsRadicalInvariant fam.top f := by
    intro u g
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp u.property
    exact hf.1 _ (Subgroup.mem_sup_left ⟨w, hw⟩) g
  have hInt : fam.HasIntegrableConstantTerm J f := fun g =>
    fam.integrable_constantTermIntegrand_of_le fam.top J (fam.le_top J) hf.2.1.1 hf.1 g
  obtain ⟨k, hk⟩ := HasExponent.exists_list_prod_exponentDifference_eq_zero fam fam.top hexp
  have hkill : (D ^ (k + 1)) f = 0 := by
    simpa only [List.map_replicate, List.prod_replicate] using hk (List.replicate (k + 1) b) (by simp)
  have hCT := fam.constantTerm_list_prod_unnormalizedExponentDifference (fam.le_top J) hrad hInt
    (List.replicate (k + 1) (b, v))
  simp only [List.map_replicate, List.prod_replicate] at hCT
  have hz : (D ^ (k + 1)) (CT f) = 0 := by
    rw [← hCT, hkill]
    funext g
    exact congrFun ((fam.constantTermLinear fam.top J hsmooth Kinf rho (fam.le_top J)).map_zero) g
  have hv : v = lam := by rw [show v = lam + halfModulusParameter F Gt from rfl,
    fam.halfModulusParameter_top_eq_zero, add_zero]
  have hD : D = S - parameterPower F Gt lam b.val • 1 := by
    apply LinearMap.ext
    intro w
    funext g
    change fam.unnormalizedExponentDifference fam.top v b w g = _
    rw [fam.unnormalizedExponentDifference_apply, hv]
    change w (map F Gt G (fam.p fam.top) b.val * g) - parameterPower F Gt lam b.val * w g =
      w (map F P G (fam.p J) a.val * g) - parameterPower F Gt lam b.val * w g
    rw [show map F P G (fam.p J) a.val = map F Gt G (fam.p fam.top) b.val from fam.map_splitLift _ _]
  rw [hD] at hz
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k + 1, hz⟩

/-- Every nonzero parabolic constant-term component of a function equal to its full-group
weak term has normalized unitary character on the lifted ambient positive centre. -/
def WeakCentralSupportStatement : Prop :=
  ∀ {f : Fun}, fam.IsWeakConstantTerm hsmooth Kinf rho fam.top f f →
  ∀ {s : Finset (ComplexCharacterParameter F P)} {c : ComplexCharacterParameter F P → Fun},
    fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J (CT f) s c →
    ∀ lam ∈ s, c lam ≠ 0 → ∀ b : Pt,
      ‖parameterPower F P lam (fam.splitLift (fam.le_top J) b).val‖ = 1

set_option maxHeartbeats 3600000 in
theorem weakCentralSupport : fam.WeakCentralSupportStatement J hsmooth Kinf rho := by
  classical
  intro f hF s c hC lam hlam hn b
  obtain ⟨t, v, hFull, hF⟩ := hF
  let w := t.filter fun lam => parameterRealPart F Gt lam = 0
  let j (l : w) : Aut := ⟨v l.val, hFull.automorphic l.val (Finset.mem_filter.mp l.property).1⟩
  let a := fam.splitLift (fam.le_top J) b
  let S : Module.End ℂ Fun := fam.splitComponentRepresentation J a
  let W := ⨆ z ∈ {z : ℂ | ‖z‖ = 1}, S.maxGenEigenspace z
  let V := ⨆ z ∈ {z : ℂ | ‖z‖ ≠ 1}, S.maxGenEigenspace z
  have hdis : Disjoint W V := S.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right
  have hj : (∑ l : w, j l).val = f := by
    rw [show f = ∑ l ∈ w, v l from hF, Submodule.coe_sum, ← Finset.attach_eq_univ]
    exact Finset.sum_attach w v
  have hf : CT f ∈ W := by
    let L := fam.constantTermLinear fam.top J hsmooth Kinf rho (fam.le_top J)
    rw [← hj]
    change L (∑ l : w, j l) ∈ W
    rw [map_sum]
    apply W.sum_mem
    intro l _
    let z := parameterPower F Gt l.val b.val
    have hz : z ∈ {z : ℂ | ‖z‖ = 1} := by
      change ‖parameterPower F Gt l.val b.val‖ = 1
      rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, (Finset.mem_filter.mp l.property).2,
        map_zero, LinearMap.zero_apply, Real.exp_zero]
    apply (le_iSup₂ (f := fun z _ => S.maxGenEigenspace z) z hz : S.maxGenEigenspace z ≤ W)
    exact fam.constantTerm_mem_genEigenspace_of_topExponent J hsmooth Kinf rho b (j l).property
      (hFull.exponent l.val (Finset.mem_filter.mp l.property).1)
  let r (l : ComplexCharacterParameter F P) :=
    parameterPower F P (l + halfModulusParameter F P) a.val
  let s₀ := s.filter (fun l => ‖r l‖ = 1)
  let s₁ := s.filter (fun l => ‖r l‖ ≠ 1)
  have hGen (l : ComplexCharacterParameter F P) (hl : l ∈ s) : c l ∈ S.maxGenEigenspace (r l) :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr
      ((mem_jointGenEigenspace.mp (fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent J
        ((fam.hasExponent_iff J l (c l)).mp (hC.exponent l hl)))) a)
  have h₀ : (∑ l ∈ s₀, c l) ∈ W := W.sum_mem fun l hl =>
    le_iSup₂ (f := fun z _ => S.maxGenEigenspace z) (r l) (Finset.mem_filter.mp hl).2
      (hGen l (Finset.mem_filter.mp hl).1)
  have h₁ : (∑ l ∈ s₁, c l) ∈ V := V.sum_mem fun l hl =>
    le_iSup₂ (f := fun z _ => S.maxGenEigenspace z) (r l) (Finset.mem_filter.mp hl).2
      (hGen l (Finset.mem_filter.mp hl).1)
  have heq : CT f = (∑ l ∈ s₀, c l) + ∑ l ∈ s₁, c l := by
    dsimp only [s₀, s₁]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hC.sum_eq
  have hZ : (∑ l ∈ s₁, c l) = 0 := by
    apply Submodule.disjoint_def.mp hdis _ _ h₁
    have h := W.sub_mem hf h₀
    rwa [heq, add_sub_cancel_left] at h
  have hr : ‖r lam‖ = 1 := by
    by_contra hne
    exact hn (fam.eq_zero_of_sum_eq_zero_of_hasExponent J s₁ c
      (fun l hl => hC.exponent l (Finset.mem_filter.mp hl).1) hZ lam
        (Finset.mem_filter.mpr ⟨hlam, hne⟩))
  have hδ : fam.halfModulus J a.val = 1 := by
    rw [standardNestedHalfModulusCompatibility F G fam J fam.top (fam.le_top J) b a
      (fam.map_splitLift _ _), halfModulus, fam.halfModulusParameter_top_eq_zero, parameterPower_zero]
  change ‖parameterPower F P (lam + halfModulusParameter F P) a.val‖ = 1 at hr
  rw [parameterPower_add, show parameterPower F P (halfModulusParameter F P) a.val =
    fam.halfModulus J a.val from rfl, hδ, mul_one] at hr
  exact hr

private theorem exists_nonzero_weakExponentDecomposition {f g : Fun}
    (h : fam.IsWeakConstantTerm hsmooth Kinf rho J f g) :
    ∃ s c, fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho J (CT f) s c ∧
      g = fam.unitaryExponentSum J s c ∧ ∀ lam ∈ s, c lam ≠ 0 := by
  classical
  obtain ⟨s, c, hC, hg⟩ := h
  let t := s.filter fun lam => c lam ≠ 0
  have hts : t ⊆ s := Finset.filter_subset _ _
  refine ⟨t, c, ⟨?_, fun lam h => hC.automorphic lam (hts h), fun lam h => hC.exponent lam (hts h)⟩,
    ?_, fun lam h => (Finset.mem_filter.mp h).2⟩
  · rw [hC.sum_eq]
    exact (Finset.sum_subset hts fun lam hlam hnot =>
      not_not.mp (fun hne => hnot (Finset.mem_filter.mpr ⟨hlam, hne⟩))).symm
  · rw [hg]
    unfold unitaryExponentSum
    symm
    apply Finset.sum_subset (Finset.filter_subset_filter _ hts)
    intro lam hlam hnot
    obtain ⟨hs, hu⟩ := Finset.mem_filter.mp hlam
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs, hne⟩, hu⟩)

/-- Two functions equal to their own full-group weak terms have the same weak terms
on norm-one points whenever the original functions agree there. -/
def NormOneWeakComparisonOfTopUnitaryStatement : Prop :=
  ∀ {f g u v : Fun}, (∀ x : normOneSubgroup F G, f x.val = g x.val) →
    fam.IsWeakConstantTerm hsmooth Kinf rho fam.top f f →
    fam.IsWeakConstantTerm hsmooth Kinf rho fam.top g g →
    fam.IsWeakConstantTerm hsmooth Kinf rho J f u →
    fam.IsWeakConstantTerm hsmooth Kinf rho J g v →
    ∀ x : normOneSubgroup F G, u x.val = v x.val

set_option maxHeartbeats 2200000 in
theorem normOneWeakComparisonOfTopUnitary :
    fam.NormOneWeakComparisonOfTopUnitaryStatement J hsmooth Kinf rho := by
  classical
  intro f g u v h hF hG hu hv
  obtain ⟨s, c, hC, hU, hcs⟩ := fam.exists_nonzero_weakExponentDecomposition J hsmooth Kinf rho hu
  obtain ⟨t, d, hD, hV, hdt⟩ := fam.exists_nonzero_weakExponentDecomposition J hsmooth Kinf rho hv
  have hCenter (lam : ComplexCharacterParameter F P) (hl : lam ∈ s ∪ t) (b : Pt) :
      ‖parameterPower F P lam (fam.splitLift (fam.le_top J) b).val‖ = 1 := by
    rcases Finset.mem_union.mp hl with hs | ht
    · exact fam.weakCentralSupport J hsmooth Kinf rho hF hC lam hs (hcs lam hs) b
    · exact fam.weakCentralSupport J hsmooth Kinf rho hG hD lam ht (hdt lam ht) b
  obtain ⟨a, ha, hsep⟩ := fam.normOneWeakExponentSeparation J (s ∪ t) hCenter
  rw [hU, hV]
  exact fam.normOneWeakConstantTermComparison J hsmooth Kinf rho h s t c d hC hD a ha
    (fun lam hl => hsep lam (Finset.mem_union.mpr hl))

end Langlands.Global.StandardParabolicFamily
