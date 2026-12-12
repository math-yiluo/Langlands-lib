import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationFinitePlace
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationBoxProduct
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.CoverCenter

/-! # The adelic scalar power homomorphism -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField KTheory IsDedekindDomain
open GeneralLinear (scalar scalarToCenter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped Classical commutatorElement _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

/-- The power of a symbol contributed by the upper triangular pairs and the determinant twist
on two scalar matrices. -/
def scalarSymbolWeight {A : Type*} [CommGroup A] (r : ℕ) (c : ℤ) : A →* A :=
  powMonoidHom ((Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2)).card *
    (zpowGroupHom c : A →* A).comp ((powMonoidHom (α := A) r).comp (powMonoidHom r))

theorem torusPairing_const_const {U A : Type*} [CommGroup U] [CommGroup A]
    (H : U →* U →* A) (c : ℤ) (r : ℕ) (x y : U) :
    torusPairing H c (fun _ : Fin r => x) (fun _ => y) = scalarSymbolWeight r c (H x y) := by
  rw [torusPairing_apply]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, MonoidHom.pow_apply]
  rfl

theorem scalarPowerLift_eq_corrected_pow {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (n : ℕ) (a : Fˣ) :
    scalarPowerLift σ n a = inl σ ((scalarSymbolWeight r c (H a a) ^ n.choose 2)⁻¹) *
      sectionMap σ (scalar a) ^ n := by
  have h := sectionMap_diagonalUnits_pow σ H c hσ (fun _ => a) n
  rw [diagonalUnits_const_eq_scalar, torusPairing_const_const,
    show (fun _ : Fin r => a) ^ n = fun _ => a ^ n from funext fun _ => Pi.pow_apply _ _ _,
    diagonalUnits_const_eq_scalar] at h
  rw [h, map_inv, inv_mul_cancel_left, scalarPowerLift]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "eI" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)

/-- The Hilbert self-pairing as a character of the ideles. -/
def ideleHilbertSelf (hζ : (primitiveRoots n K).Nonempty) : Ideles K →* rootsOfUnity n K where
  toFun x := ideleHilbertPairing hζ ((eI).symm x) ((eI).symm x)
  map_one' := by simp only [map_one]
  map_mul' x y := by
    simp only [map_mul, MonoidHom.mul_apply]
    rw [ideleHilbertPairing_swap hζ ((eI).symm x) ((eI).symm y)]
    group

open private mem_finitePlaceUnits_of_integral_unit from Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationLocalBox

local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The component of an idele in Hilbert-symbol coordinates. -/
def kpTraceIdeleComponent (v : V) : Ideles K →* (F v)ˣ :=
  (idelePlaceComponent v).comp (eI).symm.toMonoidHom

theorem kpTraceIdeleComponent_val (v : V) (x : Ideles K) :
    (kpTraceIdeleComponent v x).val = (kpNumberFieldAdeleEquiv.symm x.val) v := by
  have h (y : _root_.IdeleGroup K) : (idelePlaceComponent v y).val =
      (kpNumberFieldAdeleEquiv.symm (eI y).val) v := by cases v <;> rfl
  change (idelePlaceComponent v ((eI).symm x)).val = _
  rw [h, MulEquiv.apply_symm_apply]

theorem continuous_kpTraceIdeleComponent (v : V) : Continuous (kpTraceIdeleComponent v) := by
  have he : Continuous fun x : Ideles K => (kpTraceIdeleComponent v x).val := by
    simp_rw [kpTraceIdeleComponent_val]
    exact (RestrictedProduct.continuous_eval v).comp
      (kpNumberFieldAdeleHomeomorph.symm.continuous.comp Units.continuous_val)
  refine Units.continuous_iff.mpr ⟨he, ?_⟩
  simp only [← map_inv]
  exact he.comp continuous_inv

theorem eventually_kpTraceIdeleComponent_units : ∀ᶠ x : Ideles K in 𝓝 1,
    ∀ v : V, kpTraceIdeleComponent v x ∈ (O v).toSubmonoid.units := by
  let U : Set (KPNumberFieldRestrictedAdeles (K := K)) := {y | ∀ v, y.1 v ∈ O v}
  have ho : IsOpen U := RestrictedProduct.isOpen_forall_mem isOpen_kpNumberFieldIntegralRings
  have h : ∀ᶠ x : Ideles K in 𝓝 1, ∀ v, (kpTraceIdeleComponent v x).val ∈ O v := by
    simp_rw [kpTraceIdeleComponent_val]
    apply (ho.preimage (kpNumberFieldAdeleHomeomorph.symm.continuous.comp
      Units.continuous_val)).mem_nhds
    change kpNumberFieldAdeleEquiv.symm (1 : Adeles K) ∈ U
    rw [map_one]
    exact fun v => (O v).one_mem
  have hi := (continuousAt_inv (x := (1 : Ideles K))).tendsto
  rw [inv_one] at hi
  filter_upwards [h, hi.eventually h] with x hx hx' v
  exact (Submonoid.mem_units_iff _ _).mpr ⟨hx v, by rw [← map_inv]; exact hx' v⟩

/-- The self-pairing is trivial near the identity, even when the degree is even. -/
theorem eventually_ideleHilbertSelf_eq_one (hζ : (primitiveRoots n K).Nonempty) :
    ∀ᶠ x : Ideles K in 𝓝 1, ideleHilbertSelf hζ x = 1 := by
  let S := (eventually_cofinite.mp (eventually_kpNumberFieldTamePlaces (K := K) n)).toFinset
  have hs : ∀ᶠ x : Ideles K in 𝓝 1, ∀ v ∈ S, ∃ y : (F v)ˣ, y ^ n = kpTraceIdeleComponent v x := by
    refine (eventually_all_finset S).mpr fun v _ => ?_
    have ht := (continuous_kpTraceIdeleComponent v).tendsto 1
    rw [map_one] at ht
    filter_upwards [ht (image_pow_mem_nhds_one_placeCompletion v (NeZero.ne n) univ_mem)]
      with x hx using ⟨hx.choose, hx.choose_spec.2⟩
  filter_upwards [eventually_kpTraceIdeleComponent_units, hs] with x hu hx
  change ideleHilbertPairing hζ ((eI).symm x) ((eI).symm x) = 1
  rw [ideleHilbertPairing_apply]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  by_cases hv : v ∈ S
  · obtain ⟨y, hy⟩ := hx v hv
    change placeHilbertPairing hζ v (kpTraceIdeleComponent v x) (kpTraceIdeleComponent v x) = 1
    rw [← hy, map_pow]
    exact Subtype.ext ((mem_rootsOfUnity _ _).mp (placeHilbertPairing hζ v (y ^ n) y).property)
  · have ht : v ∈ kpNumberFieldTamePlaces (K := K) n := by
      by_contra hn
      exact hv (Set.Finite.mem_toFinset _ |>.mpr hn)
    rcases v with v | w
    · have h := mem_finitePlaceUnits_of_integral_unit v _ (hu (.inl v))
      exact finitePlaceSteinbergSymbol_units v hζ ht h h
    · exact False.elim ht

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "I" => inl (RestrictedProductCocycleData.cocycle D₀)
local notation "W" => scalarSymbolWeight r c
local notation "B" => (ideleHilbertPairing hζ)⁻¹

omit [NumberField K] [NeZero n] in
private theorem coeff_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem scalar_eq_idelic (a : Ideles K) :
    (scalar a : AdelicGL K r) = kpIdelicDiagonal K r (fun _ => (eI).symm a) := by
  apply Units.ext
  change Matrix.scalar (Fin r) a.val = Matrix.diagonal (fun _ => (eI ((eI).symm a)).val)
  rw [MulEquiv.apply_symm_apply]
  rfl

include hcoeff in
private theorem commutator_scalar_choose {x y : E} {a b : Ideles K}
    (hx : P x = scalar a) (hy : P y = scalar b) : ⁅x, y⁆ ^ n.choose 2 = 1 := by
  have hxy : ⁅x, y⁆ ∈ Subgroup.center E := by
    apply kpNumberFieldAdelicProjection_ker_le_center D₀
    rw [MonoidHom.mem_ker, map_commutatorElement, hx, hy, ← map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b), map_one]
  rw [← commutatorElement_pow_left_of_mem_center hxy, commutatorElement_eq_one_iff_commute]
  rw [scalar_eq_idelic] at hx hy
  have hx' := (map_pow P x (n.choose 2)).trans ((congrArg (· ^ n.choose 2) hx).trans
    (map_pow (kpIdelicDiagonal K r) _ _).symm)
  refine (kpIdelicDiagonal_commute_iff hζ c D₀ hc ρ s
    (kpNumberFieldPlacePairing hζ) B (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx' hy).mpr ?_
  have hskew : B ((eI).symm b) ((eI).symm a) = (B ((eI).symm a) ((eI).symm b))⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ ((eI).symm a) ((eI).symm b)]
  rw [map_pow, MonoidHom.pow_apply, torusCommutatorPairing_apply, torusPairing_const_const,
    torusPairing_const_const, hskew, map_inv, div_inv_eq_mul, ← sq, ← pow_mul, mul_comm 2,
    Nat.choose_two_right, Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n)),
    pow_mul, coeff_pow, one_pow]

/-- The corrected scalar power in the adelic cover, expressed using any lift to take the power. -/
def adelicScalarPower (a : Ideles K) : E :=
  I (W (ideleHilbertSelf hζ a) ^ n.choose 2) * kpRootPowerLift D₀ 1 (scalar a)

local notation "L" => adelicScalarPower hζ c hc ρ hJ s hs

theorem adelicScalarPower_eq {a : Ideles K} {x : E} (hx : P x = scalar a) :
    L a = I (W (ideleHilbertSelf hζ a) ^ n.choose 2) * x ^ n := by
  unfold adelicScalarPower
  rw [← hx, ← map_one P, kpRootPowerLift_eq D₀ coeff_pow, commutatorElement_one_right,
    one_pow, mul_one]

theorem projection_adelicScalarPower (a : Ideles K) : P (L a) = scalar (a ^ n) := by
  obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D₀ (scalar a)
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hx, map_mul, kpNumberFieldAdelicProjection_inl,
    one_mul, map_pow, hx, map_pow]

private theorem commutator_scalar_mem {x : E} {a : Ideles K} (hx : P x = scalar a) (y : E) :
    ⁅x, y⁆ ∈ (P).ker := by
  rw [MonoidHom.mem_ker, map_commutatorElement, hx, commutatorElement_eq_one_iff_commute]
  exact (Subgroup.mem_center_iff.mp (scalarToCenter (n := r) a).property _).symm

theorem adelicScalarPower_mem_center (a : Ideles K) : L a ∈ Subgroup.center E := by
  obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D₀ (scalar a)
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hx]
  refine Subgroup.mul_mem _ ((D₀).cocycle.inl_mem_center _) (Subgroup.mem_center_iff.mpr ?_)
  intro y
  have hk := commutator_scalar_mem hζ c hc ρ hJ s hs hx y
  exact (pow_mul_eq_mul_pow_of_commutator_mem_center n
    (kpNumberFieldAdelicProjection_ker_le_center D₀ hk)
    (kpNumberFieldAdelicProjection_ker_pow D₀ coeff_pow _ hk)).symm

include hcoeff in
theorem adelicScalarPower_mul (a b : Ideles K) : L (a * b) = L a * L b := by
  obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D₀ (scalar a)
  obtain ⟨y, hy⟩ := kpNumberFieldAdelicProjection_surjective D₀ (scalar b)
  have hxy : P (x * y) = scalar (a * b) := by rw [map_mul, hx, hy, map_mul]
  have hp := mul_pow_mul_commutatorElement_pow_choose (kpNumberFieldAdelicProjection_ker_le_center
    D₀ (commutator_scalar_mem hζ c hc ρ hJ s hs hx y)) n
  rw [commutator_scalar_choose hζ c hc ρ hJ s hs hcoeff hx hy, mul_one] at hp
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hxy, adelicScalarPower_eq hζ c hc ρ hJ s hs hx,
    adelicScalarPower_eq hζ c hc ρ hJ s hs hy, map_mul, map_mul, mul_pow, map_mul, hp]
  rw [mul_assoc, ← mul_assoc _ (x ^ n), ← Subgroup.mem_center_iff.mp
    ((D₀).cocycle.inl_mem_center _) (x ^ n)]
  simp only [mul_assoc]

/-- The scalar power map into the full center of the adelic extension. -/
def adelicScalarPowerHom (hcoeff : ∀ (v : V) (α : TypeARoot (r + 1)) (a b : (F v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) :
    Ideles K →* Subgroup.center E where
  toFun a := ⟨L a, adelicScalarPower_mem_center hζ c hc ρ hJ s hs a⟩
  map_mul' a b := Subtype.ext (adelicScalarPower_mul hζ c hc ρ hJ s hs hcoeff a b)
  map_one' := Subtype.ext (by
    change L 1 = 1
    have h := adelicScalarPower_mul hζ c hc ρ hJ s hs hcoeff 1 1
    rw [one_mul] at h
    exact mul_left_cancel (show L 1 * L 1 = L 1 * 1 by rw [← h, mul_one]))

/-- On principal ideles the corrected power coincides with any splitting over rational points. -/
theorem adelicScalarPower_principal (σ : RationalGL K r →* E)
    (hσ : ∀ γ, P (σ γ) = AdelicGL.rational K r γ) (a : Kˣ) :
    L (Global.diagonalUnits K a) = σ (scalar (a ^ n)) := by
  have hp : P (σ (scalar a)) = scalar (Global.diagonalUnits K a) := by
    rw [hσ]
    change AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K (fun _ => a)) = _
    rw [rational_diagonalMatrixUnits]
    rfl
  have hh : ideleHilbertSelf hζ (Global.diagonalUnits K a) = 1 :=
    ideleHilbertPairing_principalIdele hζ a a
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hp, hh, map_one, one_pow, map_one, one_mul,
    map_pow, map_pow]

open private eval_kpPlaceIdeleInclusion from Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower

theorem ideleHilbertSelf_place (v : V) (a : (F v)ˣ) :
    ideleHilbertSelf hζ (kpPlaceIdeleInclusion v a) = (kpNumberFieldPlacePairing hζ v a a)⁻¹ := by
  classical
  let x := (eI).symm (kpPlaceIdeleInclusion v a)
  have he (w : V) : idelePlaceComponent w x = Pi.mulSingle (M := fun q : V => (F q)ˣ) v a w := by
    have h := eval_kpPlaceIdeleInclusion v w a
    rw [← show eI x = kpPlaceIdeleInclusion v a from (eI).apply_symm_apply _] at h
    refine Eq.trans ?_ h
    apply Units.ext
    cases w <;> rfl
  change ideleHilbertPairing hζ x x = _
  rw [ideleHilbertPairing_apply, finprod_eq_single _ v]
  · rw [ideleHilbertFactor, he, Pi.mulSingle_eq_same]
    exact (inv_inv _).symm
  · intro w hw
    rw [ideleHilbertFactor, he, Pi.mulSingle_eq_of_ne hw]
    exact (placeHilbertPairing hζ w 1).map_one

local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs

include hcoeff in
/-- The normalized Bruhat section at a scalar power gives the component of the adelic map. -/
theorem adelicScalarPower_place (v : V) (a : (F v)ˣ) :
    L (kpPlaceIdeleInclusion v a) = (D₀).localEmbedding v ((e v).symm (scalarPowerLift (Q v) n a)) := by
  let x := (e v).symm (sectionMap (Q v) (scalar a))
  have hr : x.right = diagonalUnits (fun _ : Fin r => a) := by
    rw [diagonalUnits_const_eq_scalar, ← kpNumberFieldLocalBruhatEquiv_right hζ c hc ρ hJ s hs v x]
    unfold x
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hp : P ((D₀).localEmbedding v x) = scalar (kpPlaceIdeleInclusion v a) :=
    kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits D₀ v x _ hr
  have hi (b : rootsOfUnity n K) : (e v).symm (inl (Q v) b) = inl _ b := by
    apply (e v).symm_apply_eq.mpr
    exact (kpLevelNormalizedBruhatEquiv_inl (hc v) (ρ v) (s v) _ _
      (kpNumberFieldPlacePairing hζ v) c b).symm
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hp, ideleHilbertSelf_place, map_inv, inv_pow,
    scalarPowerLift_eq_corrected_pow _ _ _
      (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff v), map_mul, hi, map_pow,
    map_mul, RestrictedProductCocycleData.localEmbedding_inl, map_pow]

private theorem map_scalarSymbolWeight (r : ℕ) {A A' : Type*} [CommGroup A] [CommGroup A']
    (f : A ≃* A') (x : A) : scalarSymbolWeight r c (f x) = f (scalarSymbolWeight r c x) := by
  simp only [scalarSymbolWeight, MonoidHom.mul_apply, MonoidHom.comp_apply,
    powMonoidHom_apply, zpowGroupHom_apply, map_mul, map_pow, map_zpow]

variable (v : HeightOneSpectrum (𝓞 K))

local notation "σv" => kpFinitePlaceLocalCocycle hζ v c hc ρ
local notation "Hv" => kpFinitePlaceHilbertPairing hζ v
local notation "jv" => kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs

include hcoeff in
/-- The same formula in the finite-place model with local coefficients. -/
theorem adelicScalarPower_finite (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    L (kpPlaceIdeleInclusion (.inl v) a) = jv (scalarPowerLift σv n a) := by
  have hp : P (jv (sectionMap σv (scalar a))) = scalar (kpPlaceIdeleInclusion (.inl v) a) :=
    kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs _
      (fun _ => a) (diagonalUnits_const_eq_scalar a).symm
  have hw : (kpFinitePlaceCoefficientEquiv hζ v).symm
      ((W (Hv a a) ^ n.choose 2)⁻¹) = W (ideleHilbertSelf hζ (kpPlaceIdeleInclusion (.inl v) a)) ^
        n.choose 2 := by
    have he := ideleHilbertSelf_place hζ (.inl v) a
    apply (kpFinitePlaceCoefficientEquiv hζ v).symm_apply_eq.mpr
    rw [kpNumberFieldPlacePairing_finite hζ v a a, map_scalarSymbolWeight, ← map_pow,
      ← map_inv]
    rw [← inv_pow, ← map_inv]
    exact congrArg (fun z => kpFinitePlaceCoefficientEquiv hζ v (W z ^ n.choose 2)) he.symm
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hp,
    scalarPowerLift_eq_corrected_pow σv Hv c (kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v),
    map_mul, kpFinitePlaceAdelicEmbedding_inl, hw, map_pow jv]

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))

include hOpen hπ hcoeff in
/-- Continuity uses the open covering projection and local triviality of the correction. -/
theorem continuous_adelicScalarPowerHom :
    letI := (D₀).adelicTopology
    Continuous (adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff) := by
  let _ := (D₀).adelicTopology
  let _ := (D₀).adelic_isTopologicalGroup hOpen
  apply continuous_of_continuousAt_one (adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff)
  have he : L =ᶠ[𝓝 1] fun x => kpRootPowerLift D₀ 1 (scalar x) := by
    filter_upwards [eventually_ideleHilbertSelf_eq_one hζ] with x hx
    rw [adelicScalarPower, hx, map_one, one_pow, map_one, one_mul]
  have hc' : Continuous (fun x : Ideles K => kpRootPowerLift D₀ 1 (scalar x)) :=
    (continuous_kpRootPowerLift D₀ hOpen hπ coeff_pow 1).comp
      (GeneralLinear.scalarContinuous (n := r)).continuous
  exact tendsto_subtype_rng.mpr (show ContinuousAt L 1 from hc'.continuousAt.congr he.symm)

end WeilHilbertSymbol

section Twisted

open WeilHilbertSymbol

/-- The finite component in the twisted coordinates used for central-average matching. -/
theorem adelicScalarPower_twisted {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (KTheory.placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (KTheory.placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (KTheory.placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (KTheory.placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

  (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r' + 1 + 1))
    (a b : (KTheory.placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
  (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    adelicScalarPower hζ c hc ρ hJ s hs (kpPlaceIdeleInclusion (.inl v) a) =
      kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs
        (scalarPowerLift (kpFinitePlaceTwistedCocycle hζ v c hc ρ) n a) := by
  rw [adelicScalarPower_finite hζ c hc ρ hJ s hs hcoeff v a]
  apply congrArg (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs)
  apply NormalizedTwoCocycle.Extension.ext
  · change (1 : rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) = 1 * 1
    rw [one_mul]
  · rfl

end Twisted
end Langlands.KazhdanPatterson
