import Langlands.Covering.KazhdanPatterson.KPScaledTraceTest
import Langlands.Covering.KazhdanPatterson.KPScaledPowerNeighborhood
import Langlands.Covering.KazhdanPatterson.KPCompactPowerMatch
import Langlands.Covering.KazhdanPatterson.KPCompactCharacterDetection
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticPower

/-! # Orbital matching of small compact characters in arbitrary degree -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear ValuativeRel MeasureTheory HarmonicAnalysis _root_.Topology
  JacquetLanglands BaseChange LocalField KTheory Hecke TraceFormula QuotientIntegration
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_inl sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
local notation "G" => GeneralLinear (m+1) F
open kpAffinePullback
namespace EllipticTrace
section Sheet
variable {A : Type} [CommGroup A] {σ : CentralTwoCocycle (GeneralLinear (m+1) F) A}
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
  {S : Subgroup σ.Extension} {ho : IsOpen (S : Set σ.Extension)}
  {hc : IsCompact (S : Set σ.Extension)} {hp : Continuous (projection σ)}
  (hs : ∀ x ∈ S, ∀ a : σ.Extension, projection σ (a*x*a⁻¹) ∈ S.map (projection σ) → a*x*a⁻¹ ∈ S)
  {f : SchwartzBruhat (GeneralLinear (m+1) F)} (hf : ∀ x, x ∉ S.map (projection σ) → f x = 0)
include hs hf
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem sheet_eq (δ : σ.Extension) :
    ∃ b : ℂ, ∀ a : σ.Extension, kpAffinePullback S ho hc hp f (a⁻¹ * δ * a) =
      b * f ((projection σ a)⁻¹ * projection σ δ * projection σ a) := by
  by_cases h : ∃ z : σ.Extension, z⁻¹ * δ * z ∈ S
  · obtain ⟨z, hz⟩ := h
    refine ⟨1, fun a => ?_⟩
    rw [one_mul, ← map_inv, ← map_mul, ← map_mul]
    by_cases ha : a⁻¹ * δ * a ∈ S
    · exact of_mem ha _
    rw [of_notMem ha]
    refine (hf _ fun ht => ha ?_).symm
    have he : a⁻¹ * z * (z⁻¹ * δ * z) * (a⁻¹ * z)⁻¹ = a⁻¹ * δ * a := by group
    exact he ▸ hs _ hz (a⁻¹ * z) (by rw [he]; exact ht)
  · refine ⟨0, fun a => ?_⟩
    rw [zero_mul, of_notMem (fun ha => h ⟨a, ha⟩)]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem sheet_sum [Fintype A] (δ : σ.Extension) (e : A → ℂ) :
    ∃ b : ℂ, ∀ a : σ.Extension,
      (∑ c, kpAffinePullback S ho hc hp f (inl σ c * (a⁻¹ * δ * a)) * e c) =
        b * f ((projection σ a)⁻¹ * projection σ δ * projection σ a) := by
  choose b hb using fun c => sheet_eq (ho := ho) (hc := hc) (hp := hp) hs hf (inl σ c * δ)
  refine ⟨∑ c, b c * e c, fun a => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he : inl σ c * (a⁻¹ * δ * a) = a⁻¹ * (inl σ c * δ) * a := by
    rw [← mul_assoc, ← mul_assoc, ← (Subgroup.mem_center_iff.mp (σ.inl_mem_center c) a⁻¹), mul_assoc a⁻¹]
  rw [he, hb, map_mul, projection_inl, one_mul, mul_right_comm]
end Sheet

variable [Fintype (rootsOfUnity n F)] {f l : SchwartzBruhat (GeneralLinear (m+1) F)}
variable [CharZero F] [NeZero n] {hn : (n : F) ≠ 0}
  {K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
local notation "σ" => K.pointwiseMul (determinantTwist H c)
variable {hζ : (primitiveRoots n F).Nonempty}
  {S : Subgroup (K.pointwiseMul (determinantTwist H c)).Extension}
  [TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension]
  [IsTopologicalGroup (K.pointwiseMul (determinantTwist H c)).Extension]
  {ho : IsOpen (S : Set (K.pointwiseMul (determinantTwist H c)).Extension)}
  {hc : IsCompact (S : Set (K.pointwiseMul (determinantTwist H c)).Extension)}
  {hp : Continuous (projection (K.pointwiseMul (determinantTwist H c)))}

private theorem scaled_pointwise
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hi : Set.InjOn (projection σ) S) (d : ℝ) {B J : Subgroup G}
    (hroot : ∀ a : rootsOfUnity n F, scalar a.val ∈ B → a = 1)
    (hw : ∀ x ∈ B, IsRegularSemisimple (x^n) → kpTwistedStarMap hn K H c x ∈ S ∧
      kpWeylDiscriminantFactor (x^n) = d * kpWeylDiscriminantFactor x)
    (him : (fun x : G => x^n) '' (B : Set G) = (J : Set G))
    (hl : IsKPCharacterTest B l) (hf : IsKPCharacterTest J f) (heq : ∀ x ∈ B, l x = f (x^n))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (x : G) (he : IsRegularElliptic (x ^ n)) :
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
      (∑ a : rootsOfUnity n F, kpAffinePullback S ho hc hp f
        (inl σ a * kpTwistedStarMap hn K H c x) * (ε.val a : ℂ)) =
      (kpWeylDiscriminantFactor x : ℂ) * ((d : ℂ) * rootSum n l x) := by
  classical
  rw [rootSum_apply]
  by_cases hg : x^n ∈ (J : Set G)
  case neg =>
    have hz : ∑ a : rootsOfUnity n F, l (scalar a.val * x) = 0 := by
      refine Finset.sum_eq_zero fun a _ => hl.2.1 _ fun h => hg ?_
      rw [← him]
      exact ⟨_,h,kpAffine_scalar_pow a x⟩
    rw [hz,mul_zero,mul_zero]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : inl σ a * kpTwistedStarMap hn K H c x ∈ S
    · rw [of_mem ha,map_mul,projection_inl,one_mul,projection_kpTwistedStarMap,hf.2.1 _ hg,zero_mul]
    · rw [of_notMem ha,zero_mul]
  rw [← him] at hg
  obtain ⟨y,hy,hpow⟩ := hg
  obtain ⟨a,rfl⟩ := exists_scalar_mul_of_same_elliptic_power hζ x he hpow
  have hu (b : rootsOfUnity n F) (hb : scalar b.val * x ∈ B) : b = a := by
    apply div_eq_one.mp
    apply hroot
    simpa only [Subgroup.coe_div,map_div,mul_div_mul_right_eq_div] using B.div_mem hb hy
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ hba =>
    hl.2.1 _ (fun hb => hba (hu b hb))), heq _ hy,kpAffine_scalar_pow]
  have hA (b : rootsOfUnity n F) : b ^ n = 1 := Subtype.ext b.property
  obtain ⟨hm,hw'⟩ := hw _ hy (by rw [kpAffine_scalar_pow]; exact he.1)
  rw [kpStar_scalar_root hζ hn hA K H c hH hdiag x he.1 a] at hm
  rw [kpAffine_scalar_pow,kpWeylDiscriminantFactor,kpWeylDiscriminantFactor,
    weylDiscriminant_scalar_mul] at hw'
  rw [show kpWeylDiscriminantFactor (x ^ n) = d * kpWeylDiscriminantFactor x from hw',
    Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [map_one,one_mul,of_mem hm,projection_kpTwistedStarMap,map_one,Units.val_one,mul_one,
      Complex.ofReal_mul,mul_comm (d : ℂ),mul_assoc]
  intro b _ hb
  have hm' : inl σ b * kpTwistedStarMap hn K H c x ∉ S := by
    intro h
    have hu := hi h hm (by rw [map_mul, projection_inl, one_mul])
    have hu' : inl σ b = 1 := mul_right_cancel (hu.trans (one_mul _).symm)
    exact hb (inl_injective σ (hu'.trans (map_one _).symm))
  rw [of_notMem hm', zero_mul]

private theorem scaled_orbital
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hdiag : ∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hs : ∀ x ∈ S, ∀ a : (σ).Extension, projection σ (a*x*a⁻¹) ∈ S.map (projection σ) → a*x*a⁻¹ ∈ S)
    (hi : Set.InjOn (projection σ) S) (d : ℝ) {B J : Subgroup G}
    (hroot : ∀ a : rootsOfUnity n F, scalar a.val ∈ B → a = 1)
    (hw : ∀ x ∈ B, x ∈ S.map (projection σ) ∧ (IsRegularSemisimple (x^n) → kpTwistedStarMap hn K H c x ∈ S ∧
      kpWeylDiscriminantFactor (x^n) = d * kpWeylDiscriminantFactor x))
    (him : (fun x : G => x^n) '' (B : Set G) = (J : Set G))
    (hl : IsKPCharacterTest B l) (hf : IsKPCharacterTest J f) (heq : ∀ x ∈ B, l x = f (x^n))
    (hvl : HasVanishingConstantTerms ⇑l) (hvf : HasVanishingConstantTerms ⇑f)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPStarOrbitalMatch hn K H c ((d : ℂ) • rootSum n l : SchwartzBruhat G) (fun y =>
      ∑ a, kpAffinePullback S ho hc hp f (inl σ a * y) * (ε.val a : ℂ)) := by
  intro x hx ν hν hinv
  by_cases he : IsRegularElliptic (x ^ n)
  · rw [orbital_out, coverOrbitalIntegral, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    let g := Quotient.out q
    have hpow : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
      simpa only [inv_inv] using (conj_pow (a := g⁻¹) (b := x) (i := n))
    have he' : IsRegularElliptic ((g⁻¹ * x * g) ^ n) := by
      rw [hpow, BaseChange.isRegularElliptic_conj_iff]; exact he
    have h := scaled_pointwise (ho := ho) (hc := hc) (hp := hp) (hn := hn) hH hdiag hi d
      hroot (fun x hx => (hw x hx).2) him hl hf heq ε _ he'
    rw [hpow,kpWeylDiscriminantFactor_conj,kpWeylDiscriminantFactor_conj,kpTwistedStarMap_conj] at h
    exact h
  have hne : ¬ IsRegularElliptic x := fun h => he (kpTrace_elliptic_power h hx)
  have hz := cusp_vanishing (rootSum_cusp (n := n) hvl) x (kpRegular_of_regular_pow hx) hne ν hν hinv
  rw [orbital_out] at hz ⊢
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,integral_const_mul,hz,mul_zero]
  apply mul_eq_zero_of_right
  have hfo (g) (hg : g ∉ S.map (projection σ)) : f g = 0 := by
    apply hf.2.1
    intro h
    obtain ⟨y,hy,rfl⟩ := (show g ∈ (fun x : G => x^n) '' (B : Set G) by rw [him]; exact h)
    exact hg (pow_mem (hw y hy).1 n)
  let e := (glCentralizer_pow_of_regular hx).symm
  have hv := cusp_vanishing hvf _ hx he (transportOrbitalMeasure e ν)
    (transportOrbitalMeasure_regular e hν) (transportOrbitalMeasure_right e hinv)
  obtain ⟨b,hb⟩ := sheet_sum (ho := ho) (hc := hc) (hp := hp) hs hfo (kpTwistedStarMap hn K H c x)
    (fun a => (ε.val a : ℂ))
  rw [← coverOrbitalIntegral_transport σ e,coverOrbitalIntegral]
  rw [orbital_out] at hv
  simp_rw [hb,NormalizedTwoCocycle.Extension.projection_sectionMap,projection_kpTwistedStarMap]
  rw [integral_const_mul,hv,mul_zero]

end EllipticTrace
open EllipticTrace

/-- The matching ordinary function is a positive multiple of the sum over scalar roots.
The matching covering function before coefficient averaging is a character test. -/
def HasScaledPowerMatch [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (K : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))) (W : Set G) : Prop :=
  let σ := K.pointwiseMul (determinantTwist H c)
  letI := D.topology
  ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (φ : SchwartzBruhat G), IsScaledTest n W φ →
    ∃ (B : Subgroup G) (q : G) (l : SchwartzBruhat G) (A : Subgroup σ.Extension)
      (ft : SchwartzBruhat σ.Extension) (d : ℝ),
      IsOpen (B : Set G) ∧ IsCompact (B : Set G) ∧ IsKPCharacterTest B l ∧ φ = TestFunction.leftTranslate q l ∧
      IsOpen (A : Set σ.Extension) ∧ IsCompact (A : Set σ.Extension) ∧ IsKPCharacterTest A ft ∧
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) ∧ 0 < d ∧
      KPStarOrbitalMatch hn K H c ((d : ℂ) • rootSum n l : SchwartzBruhat G) (fun y =>
        ∑ a, ft (inl σ a * y) * (ε.val a : ℂ))

def KPScaledPowerMatchStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹ →
    let σ := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ), ∃ W ∈ 𝓝 (1 : GeneralLinear (m+1) F), HasScaledPowerMatch hn K H c D W

theorem kpScaledPowerMatch : KPScaledPowerMatchStatement := by
  intro F _ _ _ _ _ m n _ _ hn hζ K H c hH σ hdiag D
  let := D.topology
  have := D.isTopologicalGroup
  obtain ⟨S,W,d,ho,hc,hi,hs,hW,hd,hr,hw⟩ := kpScaledPowerNeighborhood hn K H c D
  refine ⟨W,hW,?_⟩
  intro ε φ hφ
  obtain ⟨B,J,q,l,f,hbo,hbc,hsub,_,hjo,_,_,him,hl,hf,heq,hvl,hvf,hφ⟩ := hφ
  obtain ⟨hao,hac,hft⟩ := kpAffinePullback.character_inter S ho hc D.continuous_projection hjo hf
  refine ⟨B,q,l,_,_,d,hbo,hbc,hl,hφ,hao,hac,hft,?_,hd,?_⟩
  · intro y hy
    have h : y ∈ S ⊓ J.comap (projection σ) := Classical.byContradiction fun h => hy (hft.2.1 _ h)
    have h' : projection σ y ∈ (fun x => x^n) '' (B : Set (GeneralLinear (m+1) F)) := by
      rw [him]; exact h.2
    obtain ⟨x,_,hx⟩ := h'
    exact ⟨determinant x,by change determinant x ^ n = determinant (projection σ y); rw [← map_pow,show x^n = projection σ y from hx]⟩
  · exact EllipticTrace.scaled_orbital hH hdiag hs hi d (fun a ha => hr a (hsub ha))
      (fun x hx => hw x (hsub hx)) him hl hf heq hvl hvf ε

#check HasScaledPowerMatch
#check KPScaledPowerMatchStatement
end Langlands.KazhdanPatterson
