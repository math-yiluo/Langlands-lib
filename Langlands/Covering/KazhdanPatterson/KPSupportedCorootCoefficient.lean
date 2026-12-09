import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPAdelicCorootDefect
import Langlands.Covering.KazhdanPatterson.KPSupportedRootAverage
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # The norm-weighted coroot coefficient on supported power classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open NumberField IsDedekindDomain KTheory KummerTheory Langlands.Global
open GlobalClassFieldTheory.ClassFieldAxiom
open GlobalClassFieldTheory.Reciprocity
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open NormalizedTwoCocycle.Extension (inl sectionMap)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

private theorem decompose_powerLocalUnit (n : ℕ+) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a : IdeleGroup K} (ha : a ∈ idelePowerLocalUnitSubgroup n S ∅) :
    ∃ q u : IdeleGroup K, a = q ^ (n : ℕ) * u ∧
      (∀ w : NumberField.InfinitePlace K, IdeleGroup.infiniteComponent w u = 1) ∧
      (∀ v ∈ S, IdeleGroup.finiteComponent v u = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent v u ∈ (v.adicCompletionIntegers K).units) := by
  classical
  obtain ⟨hInf, hS, hAway⟩ := (mem_idelePowerLocalUnitSubgroup_iff n S ∅ a).mp ha
  have hInfinite (w : NumberField.InfinitePlace K) : ∃ q : w.Completionˣ,
      q ^ (n : ℕ) = IdeleGroup.infiniteComponent w a := hInf w
  choose qInf hqInf using hInfinite
  have hFinite (v : ↥S) : ∃ q : (v.1.adicCompletion K)ˣ,
      q ^ (n : ℕ) = IdeleGroup.finiteComponent v.1 a := hS v.1 v.2
  choose qS hqS using hFinite
  let q : IdeleGroup K := (ContinuousMulEquiv.piUnits.symm qInf, IdeleGroup.finiteIdeleOfFinset S qS)
  let u := (q ^ (n : ℕ))⁻¹ * a
  have hInfU (w : NumberField.InfinitePlace K) : IdeleGroup.infiniteComponent w u = 1 := by
    rw [map_mul, map_inv, map_pow]
    have h : IdeleGroup.infiniteComponent w q = qInf w :=
      congrFun (ContinuousMulEquiv.piUnits.apply_symm_apply qInf) w
    rw [h, ← hqInf, inv_mul_cancel]
  have hFinU (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) :
      IdeleGroup.finiteComponent v u = 1 := by
    rw [map_mul, map_inv, map_pow]
    let vS : ↥S := ⟨v, hv⟩
    have h : IdeleGroup.finiteComponent v q = qS vS :=
      IdeleGroup.finiteIdeleOfFinset_apply_mem S qS vS
    rw [h, hqS vS]
    exact inv_mul_cancel _
  refine ⟨q, u, (mul_inv_cancel_left _ _).symm, hInfU, hFinU, fun v => ?_⟩
  by_cases hv : v ∈ S
  · rw [hFinU v hv]
    exact Subgroup.one_mem _
  have h : IdeleGroup.finiteComponent v q = 1 :=
    IdeleGroup.finiteIdeleOfFinset_apply_notMem S qS v hv
  rw [map_mul, map_inv, map_pow, h, one_pow, inv_one, one_mul]
  exact hAway v (by simpa using hv)

variable {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "L" => fun hij a => kpAdelicCorootLift D₀ hij (e a)
local notation "normCharacter" => HeckeCharacter.onIdeles (HeckeCharacter.normPower K 1)

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem transvection_mem_integral {R : Type u} [CommRing R] (O' : Subring R)
    {i j : Fin r} (hij : i ≠ j) {t : R} (ht : t ∈ O') :
    transvectionUnit hij t ∈ GeneralLinearGroup.integralSubgroup (Fin r) O' := by
  have hentries (x : R) (hx : x ∈ O') :
      ∀ k l, (transvectionUnit hij x).val k l ∈ O' := by
    intro k l
    rw [coe_transvectionUnit, Matrix.transvection, Matrix.add_apply]
    apply O'.add_mem
    · rw [Matrix.one_apply]
      split
      · exact O'.one_mem
      · exact O'.zero_mem
    · rw [Matrix.single_apply]
      split
      · exact hx
      · exact O'.zero_mem
  have hinv : (transvectionUnit hij t)⁻¹ = transvectionUnit hij (-t) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    simp only [Units.val_mul, coe_transvectionUnit, Units.val_one]
    rw [Matrix.transvection_mul_transvection_same _ _ hij, add_neg_cancel, Matrix.transvection_zero]
  refine (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr ⟨hentries t ht, ?_⟩
  rw [hinv]
  exact hentries (-t) (O'.neg_mem ht)

private theorem localCorootLift_mem_level (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ)
    (ha : a ∈ (O v).toSubmonoid.units) :
    kpLocalCorootLift ((D₀).localCocycle v) n hij a ∈ (D₀).liftedLevel v := by
  have hdegree : (n : F v)⁻¹ ∈ O v := by
    rcases v with v | w
    · let E := (HeightOneSpectrum.adicAbv K v).Completion
      have hv' : HeightOneSpectrum.adicAbv K v (n : K) = 1 := hv
      apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
      change ‖(n : E)⁻¹‖ ≤ 1
      rw [norm_inv, ← map_natCast (algebraMap K E) n, norm_algebraMap_finitePlaceCompletion, hv',
        inv_one]
    · exact False.elim hv
  have hroot {k l : Fin r} (hkl : k ≠ l) (t : F v) (ht : t ∈ O v) :
      kpLocalPowerRootLift ((D₀).localCocycle v) n hkl t ∈ (D₀).liftedLevel v := by
    unfold kpLocalPowerRootLift
    apply Subgroup.pow_mem
    apply ((D₀).mem_liftedLevel_iff v _).mpr
    refine ⟨rfl, ?_⟩
    rw [adelicTameLinearLevel, ite_eq_left hv]
    exact transvection_mem_integral (O v) hkl ((O v).mul_mem hdegree ht)
  have hweyl (b : (F v)ˣ) (hb : b ∈ (O v).toSubmonoid.units) :
      kpLocalWeylRootLift ((D₀).localCocycle v) n hij b ∈ (D₀).liftedLevel v := by
    exact Subgroup.mul_mem _ (hroot hij _ hb.1)
      (Subgroup.mul_mem _ (hroot hij.symm _ ((O v).neg_mem hb.2)) (hroot hij _ hb.1))
  exact Subgroup.mul_mem _ (hweyl a ha) (hweyl (-1) ⟨(O v).neg_mem (O v).one_mem, by
    change (↑((-1 : (F v)ˣ)⁻¹) : F v) ∈ O v
    simp⟩)

include hcoeff in
private theorem localCorootLift_one (v : V) {i j : Fin r} (hij : i ≠ j) :
    kpLocalCorootLift ((D₀).localCocycle v) n hij 1 = 1 := by
  have hn : (n : F v) ≠ 0 := by
    rw [← map_natCast (algebraMap K (F v))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have h := kpLevelNormalizedCorootLift_defect (hc v) (ρ v) (s v)
    (kpNumberFieldPlacePairing hζ v) c hn coefficient_pow hij 1 1
  simp only [hcoeff, map_one, inv_one, one_mul, mul_inv_cancel_right] at h
  exact h

/-- The finite places in `S` together with all archimedean places. -/
def kpRootLevelPlaces (S : Finset (HeightOneSpectrum (𝓞 K))) : Set V :=
  {v : V | Sum.elim (fun v => v ∈ S) (fun _ => True) v}

include hcoeff in
private theorem adelicCorootLift_mem_levelAway (S : Finset (HeightOneSpectrum (𝓞 K)))
    (htame : ∀ v, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {i j : Fin r} (hij : i ≠ j) {a : IdeleGroup K}
    (hInf : ∀ w : NumberField.InfinitePlace K, IdeleGroup.infiniteComponent w a = 1)
    (hS : ∀ v ∈ S, IdeleGroup.finiteComponent v a = 1)
    (hunit : ∀ v : HeightOneSpectrum (𝓞 K),
      IdeleGroup.finiteComponent v a ∈ (v.adicCompletionIntegers K).units) :
    L hij a ∈ (D₀).liftedLevelAway (kpRootLevelPlaces S) := by
  obtain ⟨x, hx, hxv⟩ := exists_kpAdelicCorootLift_family D₀ coefficient_pow hij (e a)
  have hxv' (v : V) :
      x v = kpLocalCorootLift ((D₀).localCocycle v) n hij (idelePlaceComponent v a) := by
    rw [hxv]
    congr 1
    apply Units.ext
    cases v <;> rfl
  have hone (v : V) (hv : v ∈ kpRootLevelPlaces S) : x v = 1 := by
    rw [hxv']
    have hcomp : idelePlaceComponent v a = 1 := by
      rcases v with v | w
      · change finitePlaceLocalArtinInputMonoidHom v (IdeleGroup.finiteComponent v a) = 1
        rw [hS v hv, map_one]
      · exact hInf w
    rw [hcomp, localCorootLift_one hζ c hc ρ hJ s hs hcoeff]
  refine (D₀).mem_liftedLevelAway_iff.mpr ⟨x, fun v => ?_, hone, hx⟩
  by_cases hv : v ∈ kpRootLevelPlaces S
  · rw [hone v hv]
    exact Subgroup.one_mem _
  rcases v with v | w
  · rw [hxv']
    apply localCorootLift_mem_level hζ c hc ρ hJ s hs _ (htame v hv)
    have hu := localArtinInput_mem_finitePlaceUnits v _ (hunit v)
    let E := (HeightOneSpectrum.adicAbv K v).Completion
    let b : Eˣ := idelePlaceComponent (.inl v) a
    have hnorm : ‖(b : E)‖ = 1 := (mem_finitePlaceUnits_iff b).mp hu
    refine ⟨(mem_kpNumberFieldIntegralRings_iff_norm v _).mpr hnorm.le, ?_⟩
    change (↑(b⁻¹) : E) ∈ O (.inl v)
    apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
    rw [Units.val_inv_eq_inv_val, norm_inv, hnorm, inv_one]
  · exact (hv trivial).elim

private def normWeight : IdeleGroup K →* ℂˣ :=
  (normCharacter).toMonoidHom.comp (e).toMonoidHom

private theorem normWeight_eq_one {a : IdeleGroup K}
    (hInf : ∀ w : NumberField.InfinitePlace K, IdeleGroup.infiniteComponent w a = 1)
    (hunit : ∀ v : HeightOneSpectrum (𝓞 K),
      IdeleGroup.finiteComponent v a ∈ (v.adicCompletionIntegers K).units) :
    normWeight a = 1 := by
  let x := (ideleProductEquiv K (e a)).2
  have hx : x ∈ IdeleAbsoluteValue.allIntegral K :=
    ⟨fun v => (hunit v).1, fun v => (hunit v).2⟩
  have hInfNorm (w : NumberField.InfinitePlace K) : ‖(e a).val.1 w‖ = 1 := by
    change ‖(IdeleGroup.infiniteComponent w a : w.Completion)‖ = 1
    rw [hInf]
    exact norm_one
  have hFinNorm (v : HeightOneSpectrum (𝓞 K)) : ‖(e a).val.2 v‖ = 1 :=
    IdeleAbsoluteValue.norm_eq_one_of_mem_allIntegral K x hx v
  apply Units.ext
  change ((normCharacter (e a) : ℂˣ) : ℂ) = 1
  rw [HeckeCharacter.normPower_onIdeles, IdeleAbsoluteValue.coe_full]
  simp only [hInfNorm, hFinNorm, one_pow, Finset.prod_const_one, finprod_one, mul_one,
    Complex.ofReal_one, Complex.one_cpow]

private theorem normWeight_principal (b : Kˣ) :
    normWeight (IdeleGroup.principalIdele K b) = 1 := by
  apply Units.ext
  change ((normCharacter (e ((e).symm (diagonalUnits K b))) : ℂˣ) : ℂ) = 1
  rw [HeckeCharacter.normPower_onIdeles, MulEquiv.apply_symm_apply]
  simp

/-- The norm-weighted coroot coefficient of a genuine function with the indicated
torus and level equivariance descends to supported local power classes. Its sum
is the value at the identity times the cardinality of the principal classes. -/
def KPSupportedCorootCoefficientStatement : Prop :=
  (∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
  ∀ (hn : 1 < n) (σ : RationalGL K r →* (D₀).cocycle.Extension),
    (∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (f : (D₀).cocycle.Extension → ℂ),
    (∀ z x, f (inl (D₀).cocycle z * x) = (ε z : ℂ) * f x) →
    (∀ (t : Fin r → Kˣ) x,
      f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x) = f x) →
  ∀ {i j : Fin r} (hij : i ≠ j),
    (∀ (a : IdeleGroup K) x, f (L hij (a ^ n) * x) = (normCharacter (e (a ^ n)) : ℂ) * f x) →
  ∀ seed : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ x y, y ∈ (D₀).liftedLevelAway (kpRootLevelPlaces seed) → f (x * y) = f x) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), seed ⊆ S ∧
      (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) ∧
      let d : ℕ+ := ⟨n, by omega⟩
      let U := supportedRootIdeles K S
      let H := supportedIdelePowerLocalUnitSubgroup (K := K) d S ∅
      let Q := SupportedRootClasses K d S
      ∃ coef : Q → ℂ,
        (∀ a : U, coef (QuotientGroup.mk' H a) = ((normCharacter (e a))⁻¹ : ℂˣ) * f (L hij a)) ∧
        ∑ᶠ x, coef x = (n : ℂ) ^ totalPlaceCard (K := K) S * f 1

theorem kpSupportedCorootCoefficient :
    KPSupportedCorootCoefficientStatement hζ c hc ρ hJ s hs := by
  intro hcoeff hn σ hσ ε hεin f hε hrat i j hij hpowers seed hlevel
  classical
  let d : ℕ+ := ⟨n, by omega⟩
  let bad : Set V := {v | v ∉ kpNumberFieldTamePlaces (K := K) n}
  have hbad : bad.Finite :=
    Filter.eventually_cofinite.mp (eventually_kpNumberFieldTamePlaces (K := K) n)
  let T := (hbad.preimage (f := Sum.inl) Sum.inl_injective.injOn).toFinset
  obtain ⟨S, hsub, B, hB, -, -, havg⟩ := kpSupportedRootAverage K d hn hζ (seed ∪ T)
  have hseed : seed ⊆ S := (Finset.subset_union_left (s₂ := T)).trans hsub
  have htame (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n := by
    by_contra hb
    have hvT : v ∈ T := Set.Finite.mem_toFinset _ |>.mpr hb
    exact hv (hsub (Finset.mem_union_right seed hvT))
  let U := supportedRootIdeles K S
  let H := supportedIdelePowerLocalUnitSubgroup (K := K) d S ∅
  let Q := SupportedRootClasses K d S
  let P := supportedPrincipalRootClasses (K := K) d S
  let W : U → ℂ := fun a => ((normWeight (a : IdeleGroup K))⁻¹ : ℂˣ) * f (L hij a)
  have hLmul (a b : IdeleGroup K) (hab : ideleHilbertPairing hζ a b = 1) :
      L hij (a * b) = L hij a * L hij b := by
    have h := kpAdelicCorootLift_mul hζ c hc ρ hJ s hs hcoeff hij a b
    rw [hab, map_one, one_mul] at h
    exact h.symm
  have hdenom (a h : U) (hh : h ∈ H) : W (a * h) = W a := by
    obtain ⟨q, u, hu, hInf, hS, hunit⟩ := decompose_powerLocalUnit d S
      (show (h : IdeleGroup K) ∈ idelePowerLocalUnitSubgroup d S ∅ from hh)
    change (h : IdeleGroup K) = q ^ n * u at hu
    have hzero : ideleHilbertPairing hζ (a : IdeleGroup K) (h : IdeleGroup K) = 1 := calc
      _ = B (QuotientGroup.mk' H a) (QuotientGroup.mk' H h) := (hB a h).symm
      _ = 1 := by
        have hh1 : QuotientGroup.mk' H h = (1 : Q) := (QuotientGroup.eq_one_iff h).mpr hh
        rw [hh1, map_one]
    have hright : ideleHilbertPairing hζ (a : IdeleGroup K) u = 1 := by
      rw [hu, map_mul, map_pow, coefficient_pow, one_mul] at hzero
      exact hzero
    have hleft : ideleHilbertPairing hζ (q ^ n) ((a : IdeleGroup K) * u) = 1 := by
      rw [map_pow]
      change (ideleHilbertPairing hζ q ((a : IdeleGroup K) * u)) ^ n = 1
      exact coefficient_pow _
    have hlu := adelicCorootLift_mem_levelAway hζ c hc ρ hJ s hs hcoeff S htame hij hInf hS hunit
    obtain ⟨z, hz, hz', hzu⟩ := (D₀).mem_liftedLevelAway_iff.mp hlu
    have hlevelU : L hij u ∈ (D₀).liftedLevelAway (kpRootLevelPlaces seed) := by
      refine (D₀).mem_liftedLevelAway_iff.mpr ⟨z, hz, fun v hv => hz' v ?_, hzu⟩
      rcases v with v | w
      · exact hseed hv
      · trivial
    have hnorm : normWeight (q ^ n * ((a : IdeleGroup K) * u)) =
        normWeight (q ^ n) * normWeight (a : IdeleGroup K) := by
      rw [map_mul, map_mul, normWeight_eq_one hInf hunit, mul_one]
    change ((normWeight (↑(a * h) : IdeleGroup K))⁻¹ : ℂˣ) * f (L hij (a * h)) = W a
    rw [Subgroup.coe_mul, hu, mul_left_comm (↑a : IdeleGroup K), hnorm, hLmul _ _ hleft,
      hLmul _ _ hright, hpowers, hlevel _ _ hlevelU]
    change (((normWeight (q ^ n) * normWeight (a : IdeleGroup K))⁻¹ : ℂˣ) : ℂ) *
      ((normWeight (q ^ n) : ℂ) * f (L hij a)) = W a
    rw [← mul_assoc, ← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  let coef : Q → ℂ := Quotient.lift W fun a b hab => by
    obtain ⟨h, hh, hab'⟩ := (QuotientGroup.mk'_eq_mk' (N := H)).mp
      (show QuotientGroup.mk' H a = QuotientGroup.mk' H b from Quotient.sound hab)
    rw [← hab', hdenom a h hh]
  have htranslate (y : P) (x : Q) : coef ((y : Q) * x) = (ε (B x y) : ℂ) * coef x := by
    induction x using QuotientGroup.induction_on with
    | _ a =>
      obtain ⟨b, hb, hb'⟩ := Subgroup.mem_map.mp y.property
      obtain ⟨t, ht⟩ : ∃ t, IdeleGroup.principalIdele K t = (b : IdeleGroup K) := hb
      change coef ((y : Q) * QuotientGroup.mk' H a) =
        (ε (B (QuotientGroup.mk' H a) y) : ℂ) * W a
      rw [← hb', ← map_mul, hB]
      change ((normWeight (↑(b * a) : IdeleGroup K))⁻¹ : ℂˣ) * f (L hij (b * a)) =
        (ε (ideleHilbertPairing hζ (a : IdeleGroup K) (b : IdeleGroup K)) : ℂ) * W a
      have h := kpCorootPrincipalTranslation hζ c hc ρ hJ s hs
        hcoeff σ hσ ε f hε hrat hij (a : IdeleGroup K) t 1
      simp only [mul_one] at h
      rw [Subgroup.coe_mul, ← ht, map_mul, normWeight_principal, one_mul, h]
      exact mul_left_comm _ _ _
  have hL1 : L hij (1 : IdeleGroup K) = 1 := by
    have h := hLmul 1 1 (by simp)
    rw [one_mul] at h
    exact mul_left_cancel (by simpa only [mul_one] using h.symm)
  have hF1 : coef 1 = f 1 := by
    change (((normWeight 1)⁻¹ : ℂˣ) : ℂ) * f (L hij (1 : IdeleGroup K)) = f 1
    rw [map_one, inv_one, Units.val_one, hL1, one_mul]
  refine ⟨S, hseed, htame, coef, fun _ => rfl, (havg ε hεin coef htranslate).trans ?_⟩
  rw [hF1, show (d : ℕ) = n from rfl]

end Langlands.KazhdanPatterson.WeilHilbertSymbol
