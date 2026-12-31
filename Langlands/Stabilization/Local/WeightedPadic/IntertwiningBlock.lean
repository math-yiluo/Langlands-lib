import Langlands.Stabilization.Local.WeightedPadic.IntertwiningMeasure
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

/-! # Restriction of the rational operator to a fixed block -/


noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel.ActualCommonLeviTensor
open Plancherel Aubert.General QuotientIntegration HarmonicAnalysis.SmoothWeakIntegral
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition
open Plancherel.DynamicCommonLeviCompact Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v u r
universe t

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M) (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
  {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
  (s : Realizes χ χ L.L.incl L.L.levi L.L.radical)
  (t : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical)
  (hc : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (E₀ : rationalPoints M.G ≃ₜ* levi χ) (h₁ : ∀ m, (E₀ m).val = L.L.chart.i m)
  (h₂ : ∀ m, (E₀ m).val = Q.L.chart.i m)
  (φ : ComplexTwist Λ → unramifiedCharacters (normCharacters χ))
  (hφ : ∀ z m, ((parameterTransport χ (φ z)).val (E₀ m) : ℂ) =
    twistValues z (e ((twistedHeight M.α).height m)))
  (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
  (hχK : ∀ g : rationalPoints X.G, ∃ p : parabolic χ, ∃ k : K, g = p.val * k.val)
  (hψK : ∀ g : rationalPoints X.G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (hl : L.L.chart.K ≤ K.toSubgroup) (hq : Q.L.chart.K ≤ K.toSubgroup)
  (p : ContinuedPair χ X.D.reductive K hK χ rfl hχK ψ hc hψK (inducing τ E₀))
  (m : RadicalMeasure L Q)
  {N : OpenSubgroup (rationalPoints X.G)} (fl : FlatLevel L N) (fq : FlatLevel Q N)
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  (i : H →ₗ[ℂ] sections L e τ 0) (j : H' →ₗ[ℂ] sections Q e τ 0)
  (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j)

local notation "A₀" => inducing τ E₀
local notation "inL" => input L e τ s rfl E₀ h₁ φ hφ fl i hi
local notation "inQ" => input Q e τ t hc E₀ h₂ φ hφ fq j hj
local notation "pkL" => pack L e τ s rfl E₀ h₁ φ hφ K hK hχK hl fl i hi
local notation "pkQ" => pack Q e τ t hc E₀ h₂ φ hφ K hK hψK hq fq j hj
local notation "cl" z => compactEquiv χ X.D.reductive K hK χ rfl hχK (φ z) A₀
local notation "cq" z => compactEquiv χ X.D.reductive K hK ψ hc hψK (φ z) A₀
local notation "op₀" => ContinuedPair.operator χ X.D.reductive K hK χ rfl hχK ψ hc hψK A₀ p
local notation "den₀" z:max => p.presentation.denominator.val (φ z)
local notation "num₀" z:max => p.presentation.numerator (φ z)

private theorem transfer_fixed :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, φ z ∈ p.regularRegion → ∀ v, ∃ w,
      (num₀ z) (pkL v) = (den₀ z) • pkQ w ∧ (φ z ∈ p.region → ∀ k : Q.L.chart.K,
        HasIntegral τ.π.representation m.ν
          (fun x => twistValues z (qHeight L e Q k.val x) • qSection L e τ Q (i v) k.val x)
          (c • (j w).val k.val)) := by
  obtain ⟨c,hn,hm⟩ := measure_transfer L Q e τ s t E₀ h₁ φ hφ K hK fl i hi m
  refine ⟨c,hn,?_⟩
  intro z hz v
  let y : p.regularRegion := ⟨φ z,hz⟩
  obtain ⟨w,hw⟩ := exists_input Q e τ t hc E₀ h₂ φ hφ fq j hj z (op₀ y (inL z v)) (by
    intro n
    exact (Representation.IntertwiningMap.isIntertwining _ _ (op₀ y) n.val (inL z v)).symm.trans
      (congrArg (op₀ y) (input_fixed L e τ s rfl E₀ h₁ φ hφ fl i hi z v n)))
  refine ⟨w,?_,?_⟩
  · have he := DFunLike.congr_fun (ContinuedPair.operator_compact χ X.D.reductive K hK
      χ rfl hχK ψ hc hψK A₀ p y) (pkL v)
    change (cq z) (op₀ y ((cl z).symm (pkL v))) = (den₀ z)⁻¹ • (num₀ z) (pkL v) at he
    have hq' := cpt_eq Q e τ t hc E₀ h₂ φ hφ K hK hψK hq fq j hj z w
    have hl' := cpt_eq L e τ s rfl E₀ h₁ φ hφ K hK hχK hl fl i hi z v
    rw [← hl',LinearEquiv.symm_apply_apply,← hw,hq',hl'] at he
    rw [he,smul_inv_smul₀ (show (den₀ z) ≠ 0 from hz)]
  · intro h k
    have hg := ContinuedPair.operator_agrees χ X.D.reductive K hK χ rfl hχK ψ hc hψK A₀ p ⟨φ z,h⟩
    have hgw := (congrArg (fun T => DFunLike.coe T (inL z v)) hg).symm.trans hw.symm
    have hv := pairFamily_spec χ K hK χ rfl ψ hc p.modulus A₀ ⟨φ z,p.converges h⟩ (inL z v) k.val
    rw [hgw] at hv
    have ht := hm z v k.val (shifted Q e τ z (j w).val k.val) hv
    unfold shifted at ht
    rw [parHeight_K Q e _ k.property,val_zero,one_smul] at ht
    exact ht

omit [Module ℝ E] in
include hφ in
theorem parameter_monomial (g : rationalPoints (parameterScheme χ)) :
    ∃ x : Λ, ∀ z, ((φ z).val g : ℂ) = twistValues z x := by
  obtain ⟨a,ha⟩ := E₀.surjective (parameterHomeomorph χ g)
  refine ⟨e ((twistedHeight M.α).height a),fun z => ?_⟩
  rw [← hφ z a,ha]
  change _ = ((φ z).val ((parameterHomeomorph χ).symm (parameterHomeomorph χ g)) : ℂ)
  rw [ContinuousMulEquiv.symm_apply_apply]

omit [Module ℝ E] in
include hφ in
private theorem expansion_num (v : CompactInductionPicture (commonDecomposition χ χ rfl) K A₀) :
    FiniteExpansion (fun z => (num₀ z) v) := by
  obtain ⟨n,b,u,hu⟩ := p.presentation.polynomial v
  have he (z : ComplexTwist Λ) : (num₀ z) v = ∑ l, (b l).val (φ z) • u l :=
    hu ⟨φ z,Set.mem_univ _⟩
  simp_rw [he]
  exact FiniteExpansion.sum Finset.univ (fun l z => (b l).val (φ z) • u l) (fun l _ =>
    (regular_pullback φ (parameter_monomial e E₀ φ hφ) (b l)).smul (FiniteExpansion.const _))

variable [FiniteDimensional ℂ H]

include s t h₁ h₂ hφ hl hq fl fq hi hj in
theorem restrict_block : ∃ B : ComplexTwist Λ → H →L[ℂ] H',
    (∀ v, FiniteExpansion (fun z => B z v)) ∧
    (∀ z, φ z ∈ p.regularRegion → Function.Injective (num₀ z) → Function.Injective (B z)) ∧
    ∀ z, φ z ∈ p.region → ∃ T, StandardIntegral L Q e τ m i j z T ∧ B z = (den₀ z) • T := by
  obtain ⟨c,hn,ht⟩ := transfer_fixed L Q e τ s t hc E₀ h₁ h₂ φ hφ K hK hχK hψK hl hq p m fl fq i j hi hj
  have hpi := pack_injective L e τ s rfl E₀ h₁ φ hφ K hK hχK hl fl i hi
  have hpj := pack_injective Q e τ t hc E₀ h₂ φ hφ K hK hψK hq fq j hj
  let R := (pkQ).leftInverse
  have hr (w : H') : R (pkQ w) = w := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hpj) w
  let B : ComplexTwist Λ → H →L[ℂ] H' := fun z =>
    ((c • R).comp ((num₀ z).comp pkL)).toContinuousLinearMap
  have hb (z : ComplexTwist Λ) (v : H) : B z v = c • R ((num₀ z) (pkL v)) := rfl
  refine ⟨B,fun v => ?_,?_,?_⟩
  · exact (expansion_num e τ hc E₀ φ hφ K hK hχK hψK p (pkL v)).map (c • R)
  · intro z hz hinj v w he
    apply hpi
    apply hinj
    obtain ⟨a,ha,_⟩ := ht z hz v
    obtain ⟨b,hb',_⟩ := ht z hz w
    rw [hb,hb,ha,hb',map_smul,map_smul,hr,hr] at he
    have hab := smul_right_injective H' (show (den₀ z) ≠ 0 from hz)
      (smul_right_injective H' hn he)
    rw [ha,hb',hab]
  · intro z hz
    have hd := p.presentation.denominator_nonzero ⟨φ z,hz⟩
    refine ⟨(den₀ z)⁻¹ • B z,integral_iff.mpr ?_,(smul_inv_smul₀ hd (B z)).symm⟩
    intro v k
    obtain ⟨a,ha,hint⟩ := ht z hd v
    have he : ((den₀ z)⁻¹ • B z) v = c • a := by
      rw [smul_apply,hb,ha,map_smul,hr,smul_comm c,inv_smul_smul₀ hd]
    rw [he,map_smul]
    exact hint hz k

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
