import Langlands.Stabilization.Local.WeightedPadic.IntertwiningBlock
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningReduction

/-! # Comparing a block fraction with a continued pair on a prescribed Levi -/

noncomputable section
open Classical Filter CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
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
  {χ ξ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
  (s : Realizes χ ξ L.L.incl L.L.levi L.L.radical)
  (t : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical)
  (hξ : Dynamic.centralizer ξ = Dynamic.centralizer χ)
  (hc : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (E₀ : rationalPoints M.G ≃ₜ* levi χ) (h₁ : ∀ m, (E₀ m).val = L.L.chart.i m)
  (h₂ : ∀ m, (E₀ m).val = Q.L.chart.i m)
  (φ : ComplexTwist Λ → unramifiedCharacters (normCharacters χ))
  (hφ : ∀ z m, ((parameterTransport χ (φ z)).val (E₀ m) : ℂ) =
    twistValues z (e ((twistedHeight M.α).height m)))
  (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
  (hξK : ∀ g : rationalPoints X.G, ∃ p : parabolic ξ, ∃ k : K, g = p.val * k.val)
  (hψK : ∀ g : rationalPoints X.G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)
  (hl : L.L.chart.K ≤ K.toSubgroup) (hq : Q.L.chart.K ≤ K.toSubgroup)
  (p : ContinuedPair χ X.D.reductive K hK ξ hξ hξK ψ hc hψK (inducing τ E₀))
  (m : RadicalMeasure L Q)
  {N : OpenSubgroup (rationalPoints X.G)} (fl : FlatLevel L N) (fq : FlatLevel Q N)
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  (i : H →ₗ[ℂ] sections L e τ 0) (j : H' →ₗ[ℂ] sections Q e τ 0)
  (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j)

local notation "A₀" => inducing τ E₀
local notation "inL" => input L e τ s hξ E₀ h₁ φ hφ fl i hi
local notation "inQ" => input Q e τ t hc E₀ h₂ φ hφ fq j hj
local notation "pkL" => pack L e τ s hξ E₀ h₁ φ hφ K hK hξK hl fl i hi
local notation "pkQ" => pack Q e τ t hc E₀ h₂ φ hφ K hK hψK hq fq j hj
local notation "cl" z => compactEquiv χ X.D.reductive K hK ξ hξ hξK (φ z) A₀
local notation "cq" z => compactEquiv χ X.D.reductive K hK ψ hc hψK (φ z) A₀
local notation "op₀" => ContinuedPair.operator χ X.D.reductive K hK ξ hξ hξK ψ hc hψK A₀ p
local notation "den₀" z:max => p.presentation.denominator.val (φ z)
local notation "num₀" z:max => p.presentation.numerator (φ z)


open private quotient_scalar from Langlands.Stabilization.Local.WeightedPadic.IntertwiningMeasure

section
local notation "G₀" => rationalPoints X.G
local notation "A" => inducing τ E₀
local notation "B" z => Plancherel.ActualCommonLeviTensor.twistObject χ (φ z) A
local notation "inp" => input L e τ s hξ E₀ h₁ φ hφ fl i hi
local notation "d" => commonDecomposition χ ξ hξ

attribute [local instance high] commonLeviRadicalMeasurableSpace commonLeviIntersectionMeasurableSpace
  commonLeviRadicalBorelSpace commonLeviIntersectionBorelSpace

include t in
private theorem measure_transfer (m : RadicalMeasure L Q) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (z : ComplexTwist Λ) (v : H) (k : G₀) (w : τ.π),
      HasIntegral (B z).representation (pairQuotientMeasure K hK ξ ψ)
        (StandardIntertwining.integrand d (radical_isClosed ξ) (radical ψ) (B z) k (inp z v)) w →
      HasIntegral τ.π.representation m.ν
        (fun x => twistValues z (qHeight L e Q k x) • qSection L e τ Q (i v) k x) (c • w) := by
  have hm := pairQuotientMeasure_isCompatible K hK ξ ψ
  obtain ⟨c,hc,hc'⟩ := quotient_scalar _ _ _ _ (radical_eq s) (radical_eq t) Q.L.chart.closed
    Q.L.chart.du m (pairQuotientMeasure K hK ξ ψ) hm.nonzero hm.regular hm.right_invariant
  refine ⟨c,hc,?_⟩
  intro z v k w hw ℓ
  let l : SmoothDual (A).representation := ⟨ℓ.val,
    (isSmoothVector_dual_comp_continuousMulEquiv_iff τ.π.representation E₀.symm ℓ.val).mpr ℓ.property⟩
  let l' := OppositeIntertwiningDualAdjunction.twistDualFunctional («A» := A)
    (parameterTransport χ (φ z)).val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ (φ z))) l
  let g := fun q => l'.val
    (StandardIntertwining.integrand d (radical_isClosed ξ) (radical ψ) (B z) k (inp z v) q)
  let f := fun q => ℓ.val (twistValues z (qHeight L e Q k q) • qSection L e τ Q (i v) k q)
  have hfg (x : Q.L.chart.U) (y : radical ψ) (h : x.val = y.val) :
      f (leftQuotientMap _ x) = g (leftQuotientMap _ y) := by
    change ℓ.val (shifted L e τ z (i v).val (x.val * k)) = ℓ.val (shifted L e τ z (i v).val (y.val * k))
    rw [h]
  obtain ⟨ha,hb⟩ := hc' f g hfg (hw l').1
  refine ⟨ha,hb.trans ?_⟩
  rw [map_smul,smul_eq_mul]
  exact congrArg (c * ·) (hw l').2

end

private theorem transfer_fixed :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, φ z ∈ p.regularRegion → ∀ v, ∃ w,
      (num₀ z) (pkL v) = (den₀ z) • pkQ w ∧ (φ z ∈ p.region → ∀ k : Q.L.chart.K,
        HasIntegral τ.π.representation m.ν
          (fun x => twistValues z (qHeight L e Q k.val x) • qSection L e τ Q (i v) k.val x)
          (c • (j w).val k.val)) := by
  obtain ⟨c,hn,hm⟩ := measure_transfer L Q e τ s t hξ E₀ h₁ φ hφ K hK fl i hi m
  refine ⟨c,hn,?_⟩
  intro z hz v
  let y : p.regularRegion := ⟨φ z,hz⟩
  obtain ⟨w,hw⟩ := exists_input Q e τ t hc E₀ h₂ φ hφ fq j hj z (op₀ y (inL z v)) (by
    intro n
    exact (Representation.IntertwiningMap.isIntertwining _ _ (op₀ y) n.val (inL z v)).symm.trans
      (congrArg (op₀ y) (input_fixed L e τ s hξ E₀ h₁ φ hφ fl i hi z v n)))
  refine ⟨w,?_,?_⟩
  · have he := DFunLike.congr_fun (ContinuedPair.operator_compact χ X.D.reductive K hK
      ξ hξ hξK ψ hc hψK A₀ p y) (pkL v)
    change (cq z) (op₀ y ((cl z).symm (pkL v))) = (den₀ z)⁻¹ • (num₀ z) (pkL v) at he
    have hq' := cpt_eq Q e τ t hc E₀ h₂ φ hφ K hK hψK hq fq j hj z w
    have hl' := cpt_eq L e τ s hξ E₀ h₁ φ hφ K hK hξK hl fl i hi z v
    rw [← hl',LinearEquiv.symm_apply_apply,← hw,hq',hl'] at he
    rw [he,smul_inv_smul₀ (show (den₀ z) ≠ 0 from hz)]
  · intro h k
    have hg := ContinuedPair.operator_agrees χ X.D.reductive K hK ξ hξ hξK ψ hc hψK A₀ p ⟨φ z,h⟩
    have hgw := (congrArg (fun T => DFunLike.coe T (inL z v)) hg).symm.trans hw.symm
    have hv := pairFamily_spec χ K hK ξ hξ ψ hc p.modulus A₀ ⟨φ z,p.converges h⟩ (inL z v) k.val
    rw [hgw] at hv
    have ht := hm z v k.val (shifted Q e τ z (j w).val k.val) hv
    unfold shifted at ht
    rw [parHeight_K Q e _ k.property,val_zero,one_smul] at ht
    exact ht

omit [Module ℝ E] in
include hφ in
private theorem expansion_num (v : CompactInductionPicture (commonDecomposition χ ξ hξ) K A₀) :
    FiniteExpansion (fun z => (num₀ z) v) := by
  obtain ⟨n,b,u,hu⟩ := p.presentation.polynomial v
  have he (z : ComplexTwist Λ) : (num₀ z) v = ∑ l, (b l).val (φ z) • u l :=
    hu ⟨φ z,Set.mem_univ _⟩
  simp_rw [he]
  exact FiniteExpansion.sum Finset.univ (fun l z => (b l).val (φ z) • u l) (fun l _ =>
    (regular_pullback φ (parameter_monomial e E₀ φ hφ) (b l)).smul (FiniteExpansion.const _))

variable [FiniteDimensional ℂ H]

/-- On an open dense set of imaginary twists the block numerator is a scalar
multiple of the full numerator on restricted sections. -/
theorem compare_num (hcont : Continuous φ) (hne : ∃ z, φ z ∈ p.region)
    (J : IntertwinerFraction Λ H H') (hJ : J.Continues L Q e τ m i j) :
    ∃ S : Set (RealTorus Λ), IsOpen S ∧ Dense S ∧ ∀ b ∈ S, ∃ a : ℂ, ∀ v,
      pkQ (laurent J.num (fun x => phase x b) v) = a • (num₀ (unitary b)) (pkL v) := by
  obtain ⟨c,_,ht⟩ := transfer_fixed L Q e τ s t hξ hc E₀ h₁ h₂ φ hφ K hK hξK hψK hl hq p m fl fq i j hi hj
  have hpj := pack_injective Q e τ t hc E₀ h₂ φ hφ K hK hψK hq fq j hj
  let R := (pkQ).leftInverse
  have hr (w : H') : R (pkQ w) = w := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hpj) w
  have hT (z : ComplexTwist Λ) (hz : φ z ∈ p.region) : ∃ T, StandardIntegral L Q e τ m i j z T ∧
      ∀ v, (den₀ z) • pkQ (T v) = c • (num₀ z) (pkL v) := by
    have hd := p.presentation.denominator_nonzero ⟨φ z,hz⟩
    let T : H →L[ℂ] H' := ((c * (den₀ z)⁻¹) • R.comp ((num₀ z).comp pkL)).toContinuousLinearMap
    have he (v : H) : ∃ w, T v = c • w ∧ (num₀ z) (pkL v) = (den₀ z) • pkQ w ∧
        ∀ k : Q.L.chart.K, HasIntegral τ.π.representation m.ν
          (fun x => twistValues z (qHeight L e Q k.val x) • qSection L e τ Q (i v) k.val x)
          (c • (j w).val k.val) := by
      obtain ⟨w,hw,hw'⟩ := ht z hd v
      refine ⟨w,?_,hw,hw' hz⟩
      change (c * (den₀ z)⁻¹) • R ((num₀ z) (pkL v)) = _
      rw [hw,map_smul,hr,mul_smul,inv_smul_smul₀ hd]
    refine ⟨T,integral_iff.mpr ?_,?_⟩
    · intro v k
      obtain ⟨w,hw,_,h⟩ := he v
      rw [hw,map_smul]
      exact h k
    · intro v
      obtain ⟨w,hw,h,_⟩ := he v
      rw [hw,map_smul,h,smul_comm]
  have ho := p.isOpen_region.preimage hcont
  have hs : φ ⁻¹' p.region ⊆ region m i j := by
    apply interior_maximal _ ho
    intro z hz
    obtain ⟨T,hT,_⟩ := hT z hz
    exact ⟨T,hT⟩
  have hd := regular_pullback φ (parameter_monomial e E₀ φ hφ) p.presentation.denominator
  obtain ⟨z,hz,hz'⟩ := (dense (den_ne hJ)).inter_open_nonempty _ ho hne
  have hcross (v : H) : ∀ w : ComplexTwist Λ,
      (den₀ w) • pkQ (laurent J.num (twistValues w) v) =
        laurent J.den (twistValues w) • c • (num₀ w) (pkL v) := by
    let ev : (H →L[ℂ] H') →ₗ[ℂ] H' := {
      toFun := fun T => T v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have hf := hd.smul (((FiniteExpansion.of_laurent J.num).map ev).map pkQ)
    have hg := (FiniteExpansion.of_laurent J.den).smul ((FiniteExpansion.const c).smul
      (expansion_num e τ hξ hc E₀ φ hφ K hK hξK hψK p (pkL v)))
    apply hf.eq_of_eventually hg z
    filter_upwards [ho.mem_nhds hz, (open_den J).mem_nhds hz'] with w hw hw'
    obtain ⟨T,hint,h⟩ := hT w hw
    have hh := unique hj.1 (hJ.2 w (hs hw) hw') hint
    change (den₀ w) • pkQ (laurent J.num (twistValues w) v) = _
    rw [value_eq (A := J) hw',hh,smul_apply,map_smul,smul_comm,h]
  obtain ⟨D,hD⟩ := hd
  have hn : D ≠ 0 := by
    intro he
    apply p.presentation.denominator_nonzero ⟨φ z,hz⟩
    exact (hD z).trans (by simp [he,laurent])
  refine ⟨_,isOpen_ne_fun (continuous_imaginary D) continuous_const,dense_imaginary hn,?_⟩
  intro b hb
  have hn' : (den₀ (unitary b)) ≠ 0 := (hD _).trans_ne hb
  refine ⟨(den₀ (unitary b))⁻¹ * (laurent J.den (twistValues (unitary b)) * c),fun v => ?_⟩
  rw [mul_smul,mul_smul,← hcross v (unitary b),inv_smul_smul₀ hn']
  rfl

end Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
