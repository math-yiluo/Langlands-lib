import Langlands.Stabilization.Local.WeightedPadic.ReturnBlock

/-! # The constant Haar scale in the comparison of fixed and compact pictures -/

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

set_option maxHeartbeats 3200000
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

open private transfer_fixed expansion_num from Langlands.Stabilization.Local.WeightedPadic.ReturnBlock
variable [FiniteDimensional ℂ H]

/-- The single nonzero Haar scale on the convergence domain applies on an open
dense set of unitary parameters where both presentations are defined. -/
theorem compare_scaled (hcont : Continuous φ) (hne : ∃ z, φ z ∈ p.region)
    (J : IntertwinerFraction Λ H H') (hJ : J.Continues L Q e τ m i j) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ S : Set (RealTorus Λ), IsOpen S ∧ Dense S ∧ ∀ b ∈ S,
      ∃ hb : φ (unitary b) ∈ p.regularRegion, ∀ v,
        pkQ (J.imaginary b v) = c • p.presentation.continuedOperator ⟨φ (unitary b),hb⟩ (pkL v) := by
  obtain ⟨c,hc₀,ht⟩ := transfer_fixed L Q e τ s t hξ hc E₀ h₁ h₂ φ hφ K hK hξK hψK hl hq p m fl fq i j hi hj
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
  have hoD := isOpen_ne_fun (continuous_imaginary D) (continuous_const (y := (0 : ℂ)))
  have hoJ := isOpen_ne_fun (continuous_imaginary J.den) (continuous_const (y := (0 : ℂ)))
  refine ⟨c,hc₀,_,hoD.inter hoJ,
    (dense_imaginary hn).inter_of_isOpen_left (dense_imaginary (den_ne hJ)) hoD,?_⟩
  rintro b ⟨hb,hb'⟩
  have hn' : (den₀ (unitary b)) ≠ 0 := (hD _).trans_ne hb
  have hj' : laurent J.den (twistValues (unitary b)) ≠ 0 := hb'
  refine ⟨hn',fun v => ?_⟩
  change pkQ (J.value (twistValues (unitary b)) v) =
    c • ((den₀ (unitary b))⁻¹ • (num₀ (unitary b)) (pkL v))
  have h := congrArg (fun x => (den₀ (unitary b))⁻¹ • x) (hcross v (unitary b))
  rw [inv_smul_smul₀ hn',smul_comm _ (laurent J.den _),smul_comm _ c] at h
  rw [IntertwinerFraction.value,smul_apply,map_smul,h,inv_smul_smul₀ hj']

end Langlands.Stabilization.Local.WeightedPadic.StandardChart.Return
