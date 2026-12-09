import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCommutator
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerRationalIntersectionProof
import Langlands.Covering.KazhdanPatterson.KPSUnitPowerDetectionProof
import Langlands.Topology.ComplexCharacterExtension
import Langlands.GroupTheory.RestrictedProductLocalCharts
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.MathlibComparison


/-!
# Existence of the rank-two finite-level character extension

This module proves `KPRankTwoWhittakerExtensionStatement`, the extension of the
quasicharacters of `Ω_ε(𝔄) ∩ Ω` to the rank-two inducing torus `H̃_{*,𝔸}` in Kazhdan–Patterson,
*Metaplectic forms*, §II.3, pp. 128–129, for the Weil-symbol cover with `c = 0`.

* The local rank-two tori are commutative (`localTorus_commute`): the commutator of two lifts of
  diagonal matrices `diag(t)` and `diag(s)` is `(t₀, s₁)(s₀, t₁)⁻¹`, and both symbols are trivial
  on the inducing torus. At the places of `S` the first entries are `n`-th powers; outside `S` the
  entries are `n`-th powers times units at a tame place; at the complex places the symbol is
  trivial.
* `H̃_{n,𝔸}` lies in the inducing torus, and a lifted rational diagonal matrix in the product of
  `H̃_{n,𝔸}` with the image of the level components lies in `H̃_{n,𝔸}`
  (`rational_mem_kpPowerCenterPreimage`), by `kpRankTwoWhittakerRationalIntersection` and
  `kpSUnitPowerDetection`.
* The quasicharacter is trivial on the intersection of `H̃_{n,𝔸}` with the image of the level
  components (`eq_one_of_mem_adelicLevelTorus`): the finite truncations of a restricted family
  converge to it.
* The quasicharacter then extends algebraically, trivially on the lifted rational intersection
  and on the level image (`exists_character_extension`), and every such extension is continuous
  (`continuous_of_eq_on_powerCenter_level`).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson.KPRankTwoWhittakerExtension

open Filter Function KTheory IsDedekindDomain
open scoped _root_.Topology
open scoped NumberField
open KTheory (NumberFieldPlace placeCompletion)
open Langlands.Global
open Langlands.ClassFieldTheory.Global (exponentMod localPowers localUnits mem_localPowers_iff
  mem_localUnits_iff ker_exponentMod_le)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)

open NormalizedTwoCocycle.Extension (inl projection)
open GlobalClassFieldTheory.Reciprocity
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

local notation "dU" => Langlands.GeneralLinear.Iwasawa.diagonalUnits

universe u

section Symbols

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

local notation "Ls" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ

/-- The Weil symbol is trivial when its first argument is an `n`-th power. -/
theorem pairing_pow_left (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    Ls v (a ^ n) b = 1 := by
  rw [map_pow, MonoidHom.pow_apply]
  exact Subtype.ext ((mem_rootsOfUnity _ _).mp (Ls v a b).property)

/-- The Weil symbol is trivial when its second argument is an `n`-th power. -/
theorem pairing_pow_right (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    Ls v a (b ^ n) = 1 := by
  rw [map_pow]
  exact Subtype.ext ((mem_rootsOfUnity _ _).mp (Ls v a b).property)

/-- The comparison of unit groups from the adic completion to the completion used by the
local Hilbert symbols. -/
def unitsComparison (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* (placeCompletion K (.inl v))ˣ :=
  (finitePlaceCompletionUnitsContinuousMulEquiv v).symm.toMonoidHom

/-- `unitsComparison` inverts the comparison map of unit groups. -/
theorem unitsComparison_units_map (v : HeightOneSpectrum (𝓞 K))
    (x : (placeCompletion K (.inl v))ˣ) :
    unitsComparison v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x) = x := by
  apply (finitePlaceCompletionUnitsContinuousMulEquiv v).injective
  change (finitePlaceCompletionUnitsContinuousMulEquiv v)
    ((finitePlaceCompletionUnitsContinuousMulEquiv v).symm _) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- A unit of the adic completion of valuation one is a norm-one unit of the completion used by
the local Hilbert symbol. -/
theorem unitsComparison_mem_finitePlaceUnits (v : HeightOneSpectrum (𝓞 K))
    (w : (v.adicCompletion K)ˣ) (hw : w ∈ localUnits v) :
    (finitePlaceCompletionUnitsContinuousMulEquiv v).symm w ∈ finitePlaceUnits v := by
  rw [mem_finitePlaceUnits_iff]
  let e := finitePlaceCompletionUnitsContinuousMulEquiv v
  have he (y : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ) :
      ‖((e y : (v.adicCompletion K)ˣ) : v.adicCompletion K)‖ =
        ‖(y : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ :=
    (finitePlaceCompletionRingHom_isometry v).norm_map_of_map_zero
      (map_zero (finitePlaceCompletionRingHom v)) y
  have hv : Valued.v (w : v.adicCompletion K) = 1 := (mem_localUnits_iff v w).mp hw
  have h₁ : (w : v.adicCompletion K) ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hv]
  have h₂ : ((w⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈
      v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hv,
      inv_one]
  have hx₁ := norm_le_one_of_mem_adicCompletionIntegers v h₁
  have hx₂ := norm_le_one_of_mem_adicCompletionIntegers v h₂
  rw [Units.val_inv_eq_inv_val, norm_inv] at hx₂
  have hwnorm : ‖(w : v.adicCompletion K)‖ = 1 :=
    le_antisymm hx₁ ((inv_le_one₀ (norm_pos_iff.mpr w.ne_zero)).mp hx₂)
  change ‖((e.symm w : (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion)‖ = 1
  rw [← he, e.apply_symm_apply, hwnorm]

omit [NeZero n] in
/-- At a finite place, an element whose image is an `n`-th power is an `n`-th power. -/
theorem exists_pow_eq_of_mem_localPowers (v : HeightOneSpectrum (𝓞 K))
    (x : (placeCompletion K (.inl v))ˣ)
    (hx : Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x ∈ localPowers v n) :
    ∃ a, a ^ n = x := by
  obtain ⟨y, hy⟩ := (mem_localPowers_iff v n _).mp hx
  refine ⟨unitsComparison v y, ?_⟩
  rw [← map_pow, hy, unitsComparison_units_map]

omit [NeZero n] in
/-- At a finite place, an element of order divisible by `n` is an `n`-th power times a unit. -/
theorem exists_pow_mul_of_mem_exponentMod_ker (v : HeightOneSpectrum (𝓞 K))
    (x : (placeCompletion K (.inl v))ˣ)
    (hx : Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom x ∈ (exponentMod v n).ker) :
    ∃ a u : (placeCompletion K (.inl v))ˣ, u ∈ placeUnits K (.inl v) ∧ x = a ^ n * u := by
  obtain ⟨p, hp, w, hw, hpw⟩ := Subgroup.mem_sup.mp (ker_exponentMod_le v n hx)
  obtain ⟨y, rfl⟩ := hp
  refine ⟨unitsComparison v y, unitsComparison v w,
    unitsComparison_mem_finitePlaceUnits v w hw, ?_⟩
  rw [← map_pow, ← map_mul, ← powMonoidHom_apply, hpw, unitsComparison_units_map]

variable [NumberField.IsTotallyComplex K]

/-- The symbol of a first coordinate and a second coordinate of the rank-two inducing torus
is trivial. -/
theorem pairing_eq_one_of_mem_coordinates (S : Finset (HeightOneSpectrum (𝓞 K)))
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (v : NumberFieldPlace K) {t s : Fin 2 → (placeCompletion K v)ˣ}
    (ht : t ∈ kpRankTwoWhittakerTorusCoordinates n S v)
    (hs : s ∈ kpRankTwoWhittakerTorusCoordinates n S v) :
    Ls v (t 0) (s 1) = 1 := by
  classical
  rcases v with v | w
  · by_cases hv : v ∈ S
    · have h0 : Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (t 0) ∈
          localPowers v n := by
        simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_left hv, Subgroup.mem_comap,
          MonoidHom.comp_apply, Pi.evalMonoidHom_apply] at ht
        exact ht
      obtain ⟨a, ha⟩ := exists_pow_eq_of_mem_localPowers v (t 0) h0
      rw [← ha]
      exact pairing_pow_left hζ _ a _
    · have hmem : ∀ (z : Fin 2 → (placeCompletion K (.inl v))ˣ),
          z ∈ kpRankTwoWhittakerTorusCoordinates n S (.inl v) → ∀ i,
            Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (z i) ∈
              (exponentMod v n).ker := by
        intro z hz
        simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_right hv, Subgroup.mem_pi,
          Set.mem_univ, true_implies, Subgroup.mem_comap] at hz
        exact hz
      obtain ⟨a, u, hu, ha⟩ := exists_pow_mul_of_mem_exponentMod_ker v (t 0) (hmem t ht 0)
      obtain ⟨b, w, hw, hb⟩ := exists_pow_mul_of_mem_exponentMod_ker v (s 1) (hmem s hs 1)
      rw [ha, hb]
      simp only [map_mul, MonoidHom.mul_apply, pairing_pow_left hζ, pairing_pow_right hζ, one_mul,
        mul_one]
      rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
      exact finitePlaceSteinbergSymbol_units v hζ (htame v hv) hw hu
  · obtain ⟨a, ha⟩ := mem_powMonoidHom_range_of_isTotallyComplex n w (t 0)
    rw [← ha, powMonoidHom_apply]
    exact pairing_pow_left hζ (.inr w) a _

end Symbols


section LocalCommute

/-- For commuting points, two cocycles related by a cochain over the identity maps have the same
ratio of values on the two orders. A private lemma of `KPAdelicTorusCommutator` states the same. -/
private theorem cocycle_ratio_eq_of_mapData {G A : Type*} [Group G] [CommGroup A]
    {σ τ : CentralTwoCocycle G A}
    (m : NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) (MonoidHom.id G))
    {g h : G} (hgh : g * h = h * g) :
    σ (g, h) / σ (h, g) = τ (g, h) / τ (h, g) := by
  have h₁ := m.compatible g h
  have h₂ := m.compatible h g
  change σ (g, h) * m.cochain (g * h) = m.cochain g * m.cochain h * τ (g, h) at h₁
  change σ (h, g) * m.cochain (h * g) = m.cochain h * m.cochain g * τ (h, g) at h₂
  have he := congrArg₂ (· / ·) h₁ h₂
  rwa [hgh, mul_div_mul_right_eq_div, mul_comm (m.cochain g) (m.cochain h),
    mul_div_mul_left_eq_div] at he

/-- The commutator ratio of two diagonal points for the level-normalized determinant pullback
of a Steinberg pushout cocycle is the torus commutator pairing. The proof is that of the private
lemma `kpLocalLevel_diagonal_ratio` of `KPAdelicTorusCommutator`. -/
theorem levelNormalized_diagonal_ratio {F A : Type u} [Field F] [CommGroup A]
    {r : ℕ}
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A)
    {J : Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) F)}
    (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hcoeff : ∀ i a b, ρ (typeASteinbergDefect (TypeARoot.simple i) a b) = H⁻¹ a b)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (t w : Fin r → Fˣ) :
    let σ := kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s) H c
    σ (dU t, dU w) / σ (dU w, dU t) =
      torusCommutatorPairing H c t w := by
  let g := dU t
  let h := dU w
  let τ := steinbergPushoutCocycle hc ρ
  have hgh : g * h = h * g := (Commute.all t w).map dU
  have hdet := (show Commute g h from hgh).map
    (determinantEmbedding : GeneralLinear r F →* Matrix.SpecialLinearGroup (Fin (r + 1)) F)
  have hlevel :
      kpPullbackCocycle (τ.levelNormalizedCocycle s) H c (g, h) /
        kpPullbackCocycle (τ.levelNormalizedCocycle s) H c (h, g) =
      kpPullbackCocycle τ H c (g, h) / kpPullbackCocycle τ H c (h, g) := by
    simp only [kpPullbackCocycle, twistedPullbackCocycle, CentralTwoCocycle.pointwiseMul_apply,
      CentralTwoCocycle.pullback_apply, CentralTwoCocycle.levelNormalizedCocycle_apply]
    simp only [hdet.eq, mul_comm (τ.levelCochain s (determinantEmbedding g))
      (τ.levelCochain s (determinantEmbedding h)), mul_assoc, mul_div_mul_left_eq_div]
  have hinv (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    change (H a b)⁻¹ * (H b a)⁻¹ = 1
    rw [hskew a b, inv_inv, inv_mul_cancel]
  change kpPullbackCocycle (τ.levelNormalizedCocycle s) H c (g, h) /
    kpPullbackCocycle (τ.levelNormalizedCocycle s) H c (h, g) = _
  rw [hlevel, ← cocycle_ratio_eq_of_mapData (steinbergKPCocycleMapData hc ρ n hn hA H c) hgh]
  change steinbergKPCocycle hc ρ n hn hA H c (dU t, dU w) /
    steinbergKPCocycle hc ρ n hn hA H c (dU w, dU t) = _
  rw [steinbergKPCocycle_diagonal _ _ _ _ _ _ _ hcoeff hinv,
    steinbergKPCocycle_diagonal _ _ _ _ _ _ _ hcoeff hinv, torusCommutatorPairing_apply]

/-- For `r = 2` and `c = 0` the torus commutator pairing is `H(t₀, w₁) / H(w₀, t₁)`. -/
theorem torusCommutatorPairing_two_zero {U A : Type*} [CommGroup U] [CommGroup A]
    (H : U →* U →* A) (t w : Fin 2 → U) :
    torusCommutatorPairing H 0 t w = H (t 0) (w 1) / H (w 0) (t 1) := by
  have hP : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter fun ij => ij.1 < ij.2) =
      {((0 : Fin 2), (1 : Fin 2))} := by decide
  rw [torusCommutatorPairing_apply, torusPairing_apply, torusPairing_apply, hP,
    Finset.prod_singleton, Finset.prod_singleton, zpow_zero, zpow_zero, mul_one, mul_one]

/-- The two diagonal embeddings of tuples of units agree. -/
theorem diagonalMatrixUnits_eq_diagonalUnits {F : Type*} [Field F] {m : ℕ} (t : Fin m → Fˣ) :
    diagonalMatrixUnits F t = dU t :=
  Units.ext rfl

/-- The diagonal embedding of tuples of units is injective. -/
theorem diagonalUnits_injective {F : Type*} [Field F] {m : ℕ} :
    Function.Injective (dU : (Fin m → Fˣ) →* Matrix.GeneralLinearGroup (Fin m) F) := by
  intro a b h
  funext i
  apply Units.ext
  have := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin m) F => (g : Matrix (Fin m) (Fin m) F) i i) h
  simpa only [Langlands.GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_eq]
    using this

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

include hcoeff in
/-- Two elements of the local rank-two inducing torus commute in the Weil-symbol cover with
`c = 0`. -/
theorem localTorus_commute (S : Finset (HeightOneSpectrum (𝓞 K)))
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (v : NumberFieldPlace K)
    {x y : ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
      v).Extension}
    (hx : x ∈ kpRankTwoWhittakerLocalTorus
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) S v)
    (hy : y ∈ kpRankTwoWhittakerLocalTorus
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs) S v) :
    x * y = y * x := by
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
  obtain ⟨t, ht, hxt⟩ := Subgroup.mem_map.mp hx
  obtain ⟨w, hw, hyw⟩ := Subgroup.mem_map.mp hy
  have hxr : x.right = dU t := hxt.symm.trans (diagonalMatrixUnits_eq_diagonalUnits t)
  have hyr : y.right = dU w := hyw.symm.trans (diagonalMatrixUnits_eq_diagonalUnits w)
  have hcomm : Commute x.right y.right := by
    rw [hxr, hyr]
    exact (Commute.all t w).map dU
  have hn : (n : placeCompletion K v) ≠ 0 := by
    simpa only [map_natCast, map_zero] using
      (algebraMap K (placeCompletion K v)).injective.ne
        (show (n : K) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hpow (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  have hskew (a b : (placeCompletion K v)ˣ) :
      WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v b a =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹ :=
    congrArg Inv.inv ((placeSteinbergSymbol hζ v).swap a b)
  have hratio : D.localCocycle v (x.right, y.right) / D.localCocycle v (y.right, x.right) = 1 := by
    rw [hxr, hyr]
    refine (levelNormalized_diagonal_ratio (hc v) (ρ v) (s v) n hn hpow
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v) 0
      (fun i a b => hcoeff v (TypeARoot.simple i) a b) hskew t w).trans ?_
    rw [torusCommutatorPairing_two_zero,
      pairing_eq_one_of_mem_coordinates hζ S htame v ht hw,
      pairing_eq_one_of_mem_coordinates hζ S htame v hw ht, div_one]
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [CentralTwoCocycle.commutator_of_commute _ x y hcomm, hratio, map_one]

end LocalCommute

section PowerCenter

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)

/-- The preimage in the local cover of the diagonal matrices with `n`-th power entries. -/
def localPowerTorus (v : NumberFieldPlace K) : Subgroup (D.localCocycle v).Extension :=
  (((powMonoidHom n : (Fin 2 → (placeCompletion K v)ˣ) →* _).range).map
    (diagonalMatrixUnits (placeCompletion K v))).comap (projection (D.localCocycle v))

omit [NeZero n] in
/-- For `r = 2` and `c = 0` the tuples of `torusScalarPowerSubgroup` are the `n`-th powers. -/
theorem mem_torusScalarPowerSubgroup_two_zero_iff {U : Type*} [CommGroup U] (t : Fin 2 → U) :
    t ∈ torusScalarPowerSubgroup (0 : ℤ) n 2 ↔ ∃ c : Fin 2 → U, c ^ n = t := by
  let m : ℤ := ((2 : ℕ) : ℤ) - 1 + 2 * (2 : ℕ) * 0
  have hm : m = 1 := by norm_num [m]
  change (∃ δ : U, (∃ a : U, a ^ n = δ ^ m) ∧ ∀ i, ∃ b : U, b ^ n = t i / δ) ↔ _
  rw [hm]
  constructor
  · rintro ⟨δ, ⟨a, ha⟩, hb⟩
    choose b hb using hb
    refine ⟨fun i => b i * a, funext fun i => ?_⟩
    rw [Pi.pow_apply, mul_pow, hb i, ha, zpow_one, div_mul_cancel]
  · rintro ⟨c, rfl⟩
    exact ⟨1, ⟨1, by rw [one_pow, one_zpow]⟩, fun i => ⟨c i, by rw [div_one, Pi.pow_apply]⟩⟩

/-- The local coordinate of an idèle in the restricted product of the completions. -/
private theorem kpNumberFieldAdeleEquiv_symm_idele_apply (a : IdeleGroup K)
    (v : NumberFieldPlace K) :
    kpNumberFieldAdeleEquiv.symm (IdeleGroup.equivAdeleRingUnits a).val v =
      (idelePlaceComponent v a : placeCompletion K v) := by
  cases v <;> rfl

/-- The local components of a lift of an idelic diagonal matrix. The proof is that of the private
lemma `kpIdelicDiagonal_right_apply` of `KPAdelicTorusCommutator`. -/
theorem right_apply_of_projection_eq_kpIdelicDiagonal
    {x : D.cocycle.Extension} {t : Fin 2 → IdeleGroup K}
    (hx : kpNumberFieldAdelicProjection D x = kpIdelicDiagonal K 2 t)
    (v : NumberFieldPlace K) :
    x.right v = dU (fun i => idelePlaceComponent v (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun g : AdelicGL K 2 => g i j) hx
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply] at hij
  have h := congrArg (fun a : Adeles K => kpNumberFieldAdeleEquiv.symm a v) hij
  rw [RingEquiv.symm_apply_apply, adelicLinearOfRestricted_apply] at h
  rw [Langlands.GeneralLinear.Iwasawa.diagonalUnits_val]
  change _ = Matrix.diagonal (fun a => (idelePlaceComponent v (t a) : placeCompletion K v)) i j
  rw [kpIdelicDiagonal, MonoidHom.comp_apply] at h
  change _ = kpNumberFieldAdeleEquiv.symm
    (Matrix.diagonal (fun a => (IdeleGroup.equivAdeleRingUnits (t a)).val) i j) v at h
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, kpNumberFieldAdeleEquiv_symm_idele_apply] at h
    rwa [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ he, map_zero] at h
    rwa [Matrix.diagonal_apply_ne _ he]

/-- Membership in `H̃_{n,𝔸} Z̃_𝔸` for `r = 2` and `c = 0`: the projection is the diagonal matrix
of the `n`-th powers of two idèles. -/
theorem mem_kpPowerCenterPreimage_iff (x : D.cocycle.Extension) :
    x ∈ kpPowerCenterPreimage D 0 ↔
      ∃ t : Fin 2 → IdeleGroup K,
        kpNumberFieldAdelicProjection D x = kpIdelicDiagonal K 2 (t ^ n) := by
  let e := IdeleGroup.equivAdeleRingUnits (K := K)
  change kpNumberFieldAdelicProjection D x ∈
      (torusScalarPowerSubgroup (U := Ideles K) (0 : ℤ) n 2).map
        (diagonalMatrixUnits (NumberField.AdeleRing (𝓞 K) K)) ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨c', hc', hx⟩
    obtain ⟨c, rfl⟩ := (mem_torusScalarPowerSubgroup_two_zero_iff c').mp hc'
    refine ⟨fun i => e.symm (c i), ?_⟩
    rw [← hx]
    change _ = diagonalMatrixUnits (NumberField.AdeleRing (𝓞 K) K)
      (fun i => e (((fun i => e.symm (c i)) ^ n) i))
    congr 1
  · rintro ⟨t, ht⟩
    refine ⟨fun i => e (t i) ^ n, (mem_torusScalarPowerSubgroup_two_zero_iff _).mpr
      ⟨fun i => e (t i), rfl⟩, ?_⟩
    rw [ht]
    change diagonalMatrixUnits (NumberField.AdeleRing (𝓞 K) K) _ =
      diagonalMatrixUnits (NumberField.AdeleRing (𝓞 K) K) (fun i => e ((t ^ n) i))
    congr 1

/-- The components of a restricted family whose image lies in `H̃_{n,𝔸}` lie in the local
    power tori. -/
theorem mem_localPowerTorus_of_mem (x : D.cocycle.Extension)
    (hx : x ∈ kpPowerCenterPreimage D 0) (y : D.RestrictedLocalCovers) (hy : D.coverMap y = x)
    (v : NumberFieldPlace K) : y v ∈ localPowerTorus D v := by
  obtain ⟨t, ht⟩ := (mem_kpPowerCenterPreimage_iff D x).mp hx
  have hr := right_apply_of_projection_eq_kpIdelicDiagonal D ht v
  refine ⟨(fun i => idelePlaceComponent v (t i)) ^ n,
    ⟨fun i => idelePlaceComponent v (t i), rfl⟩, ?_⟩
  change _ = (y v).right
  rw [← D.coverMap_right_apply, hy, hr, diagonalMatrixUnits_eq_diagonalUnits]
  congr 1
  funext i
  rw [Pi.pow_apply, Pi.pow_apply, map_pow]

/-- A local element over a diagonal matrix of `n`-th powers embeds into `H̃_{n,𝔸}`. -/
theorem localEmbedding_mem_kpPowerCenterPreimage [DecidableEq (NumberFieldPlace K)]
    (v : NumberFieldPlace K) (x : (D.localCocycle v).Extension) (hx : x ∈ localPowerTorus D v) :
    D.localEmbedding v x ∈ kpPowerCenterPreimage D 0 := by
  obtain ⟨_, ⟨a, rfl⟩, hxa⟩ := hx
  let t : Fin 2 → IdeleGroup K := fun i => singlePlaceIdele v (a i)
  apply (mem_kpPowerCenterPreimage_iff D _).mpr
  refine ⟨t, ?_⟩
  let g := (kpNumberFieldAdelicLinearHomeomorph (K := K) n 2).symm (kpIdelicDiagonal K 2 (t ^ n))
  let y := NormalizedTwoCocycle.Extension.sectionMap D.cocycle g
  have hy : kpNumberFieldAdelicProjection D y = kpIdelicDiagonal K 2 (t ^ n) := by
    rw [kpNumberFieldAdelicProjection_apply]
    exact (kpNumberFieldAdelicLinearHomeomorph (K := K) n 2).apply_symm_apply _
  have hright : (D.localEmbedding v x).right = y.right := by
    apply RestrictedProduct.ext
    intro w
    rw [right_apply_of_projection_eq_kpIdelicDiagonal D hy w, D.localEmbedding_right]
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same]
      change projection (D.localCocycle v) x = _
      rw [← hxa, diagonalMatrixUnits_eq_diagonalUnits]
      congr 1
      funext i
      change (a ^ n) i = idelePlaceComponent v ((t ^ n) i)
      rw [Pi.pow_apply, Pi.pow_apply, map_pow, idelePlaceComponent_singlePlaceIdele_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      symm
      convert map_one (dU : (Fin 2 → (placeCompletion K w)ˣ) →* _) using 2
      funext i
      rw [Pi.pow_apply, map_pow, idelePlaceComponent_singlePlaceIdele_of_ne hw, one_pow]
      rfl
  rw [kpNumberFieldAdelicProjection_apply, hright, ← kpNumberFieldAdelicProjection_apply, hy]

end PowerCenter

section InducingTorus

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)
  (S : Finset (HeightOneSpectrum (𝓞 K)))

omit [NeZero n] in
/-- The order of an `n`-th power is divisible by `n`. -/
theorem exponentMod_pow_eq_one (v : HeightOneSpectrum (𝓞 K))
    (y : (v.adicCompletion K)ˣ) : exponentMod v n (y ^ n) = 1 := by
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit [NeZero n] in
/-- The local power torus lies in the local rank-two inducing torus. -/
theorem localPowerTorus_le_localTorus (v : NumberFieldPlace K) :
    localPowerTorus D v ≤ kpRankTwoWhittakerLocalTorus D S v := by
  classical
  rintro x ⟨_, ⟨a, rfl⟩, hxa⟩
  refine ⟨a ^ n, ?_, hxa⟩
  rcases v with v | w
  · by_cases hv : v ∈ S
    · simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_left hv]
      exact ⟨Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom (a 0),
        (map_pow (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) (a 0) n).symm⟩
    · simp only [kpRankTwoWhittakerTorusCoordinates, ite_eq_right hv]
      refine (Subgroup.mem_pi _).mpr fun i _ => ?_
      exact (congrArg (exponentMod v n)
        (map_pow (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) (a i) n)).trans
          (exponentMod_pow_eq_one v _)
  · exact Subgroup.mem_top _

/-- The covered power torus `H̃_{n,𝔸}` for `c = 0` lies in the rank-two inducing torus. -/
theorem kpPowerCenterPreimage_le_adelicTorus :
    kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S := by
  intro x hx
  obtain ⟨y, hy⟩ := D.coverMap_surjective x
  exact ⟨y, fun v => localPowerTorus_le_localTorus D S v
    (mem_localPowerTorus_of_mem D x hx y hy v), hy⟩

variable {S}

/-- The local level components: the lifted finite levels inside the local torus at the finite
places and the trivial group at the infinite places. -/
def levelTorus (L : KPRankTwoWhittakerLevels D S) : ∀ v : NumberFieldPlace K,
    Subgroup (D.localCocycle v).Extension
  | .inl v => KPRankTwoWhittakerLevels.localLevel D L v ⊓ kpRankTwoWhittakerLocalTorus D S (.inl v)
  | .inr _ => ⊥

/-- The image of the restricted families with components in the levels. -/
def adelicLevelTorus (L : KPRankTwoWhittakerLevels D S) : Subgroup D.cocycle.Extension :=
  kpAdelicLocalProduct D (levelTorus D L)

omit [NeZero n] in
/-- The level components lie in the local tori. -/
theorem levelTorus_le_localTorus (L : KPRankTwoWhittakerLevels D S) (v : NumberFieldPlace K) :
    levelTorus D L v ≤ kpRankTwoWhittakerLocalTorus D S v := by
  rcases v with v | w
  · exact inf_le_right
  · exact bot_le

omit [NeZero n] in
/-- The image of the level components lies in the inducing torus. -/
theorem adelicLevelTorus_le (L : KPRankTwoWhittakerLevels D S) :
    adelicLevelTorus D L ≤ kpRankTwoWhittakerAdelicTorus D S :=
  Subgroup.map_mono fun _ hy v => levelTorus_le_localTorus D L v (hy v)

omit [NeZero n] in
/-- Outside `S` and the infinite places the level components lie in the lifted levels. -/
theorem eventually_levelTorus_le (L : KPRankTwoWhittakerLevels D S) :
    ∀ᶠ v in cofinite, levelTorus D L v ≤ D.liftedLevel v := by
  have hfin : ((S : Set (HeightOneSpectrum (𝓞 K))).image Sum.inl :
      Set (NumberFieldPlace K)).Finite := S.finite_toSet.image _
  filter_upwards [hfin.compl_mem_cofinite] with v hv
  rcases v with v | w
  · have hvS : v ∉ S := fun h => hv ⟨v, h, rfl⟩
    refine inf_le_left.trans (le_of_eq ?_)
    simp [KPRankTwoWhittakerLevels.localLevel, hvS]
  · exact bot_le

end InducingTorus

section Convergence

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)

/-- The restricted family that agrees with `y` on `F` and is one elsewhere. -/
def truncate [DecidableEq (NumberFieldPlace K)] (y : D.RestrictedLocalCovers)
    (F : Finset (NumberFieldPlace K)) : D.RestrictedLocalCovers :=
  ⟨fun v => if v ∈ F then y v else 1, by
    filter_upwards [F.finite_toSet.compl_mem_cofinite] with v hv
    change (if v ∈ F then y v else 1) ∈ D.liftedLevel v
    rw [ite_eq_right (show v ∉ F from hv)]
    exact (D.liftedLevel v).one_mem⟩

omit [NeZero n] in
/-- The components of a truncation. -/
theorem truncate_apply [DecidableEq (NumberFieldPlace K)] (y : D.RestrictedLocalCovers)
    (F : Finset (NumberFieldPlace K)) (v : NumberFieldPlace K) :
    truncate D y F v = if v ∈ F then y v else 1 := rfl

omit [NeZero n] in
/-- The truncation to the empty set is trivial. -/
theorem truncate_empty [DecidableEq (NumberFieldPlace K)] (y : D.RestrictedLocalCovers) :
    truncate D y ∅ = 1 := by
  apply RestrictedProduct.ext
  intro v
  rw [truncate_apply, ite_eq_right (Finset.notMem_empty v)]
  rfl

omit [NeZero n] in
/-- Adding a place to the truncation multiplies by the single component there. -/
theorem truncate_insert [DecidableEq (NumberFieldPlace K)] (y : D.RestrictedLocalCovers)
    {F : Finset (NumberFieldPlace K)} {v : NumberFieldPlace K} (hv : v ∉ F) :
    truncate D y (insert v F) =
      truncate D y F * RestrictedProduct.mulSingle D.liftedLevel v (y v) := by
  apply RestrictedProduct.ext
  intro w
  change truncate D y (insert v F) w = truncate D y F w *
    RestrictedProduct.mulSingle D.liftedLevel v (y v) w
  rw [truncate_apply, truncate_apply]
  by_cases hw : w = v
  · subst w
    rw [RestrictedProduct.mulSingle_eq_same, ite_eq_left (Finset.mem_insert_self _ _),
      ite_eq_right hv, one_mul]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, mul_one]
    by_cases hwF : w ∈ F
    · rw [ite_eq_left (Finset.mem_insert_of_mem hwF), ite_eq_left hwF]
    · rw [ite_eq_right (fun h => (Finset.mem_insert.mp h).elim hw hwF), ite_eq_right hwF]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {S : Finset (HeightOneSpectrum (𝓞 K))}

attribute [local instance] RestrictedProductCocycleData.adelicTopology

/-- A continuous quasicharacter of `H̃_{n,𝔸}` that is trivial on its intersection with each
lifted finite level is trivial on its intersection with the image of the whole product of the
level components. The finite truncations of a family converge to it. -/
theorem eq_one_of_mem_adelicLevelTorus
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (L : KPRankTwoWhittakerLevels D S) (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (hωc : Continuous ω) (hωL : IsTrivialOnKPRankTwoWhittakerLevels D L ω)
    (x : kpPowerCenterPreimage D 0) (hx : (x : D.cocycle.Extension) ∈ adelicLevelTorus D L) :
    ω x = 1 := by
  let := Classical.decEq (NumberFieldPlace K)
  obtain ⟨y, hy, hyx⟩ := hx
  have hyP : ∀ v, y v ∈ localPowerTorus D v := mem_localPowerTorus_of_mem D x x.2 y hyx
  have hpiece (v : NumberFieldPlace K) : D.localEmbedding v (y v) ∈ kpPowerCenterPreimage D 0 :=
    localEmbedding_mem_kpPowerCenterPreimage D v (y v) (hyP v)
  have hpiece1 (v : NumberFieldPlace K) : ω ⟨D.localEmbedding v (y v), hpiece v⟩ = 1 := by
    rcases v with v | w
    · exact hωL v ⟨y (.inl v), (hy (.inl v)).1⟩ (hpiece _)
    · have h1 : y (.inr w) = 1 := Subgroup.mem_bot.mp (hy (.inr w))
      have h2 : (⟨D.localEmbedding (.inr w) (y (.inr w)), hpiece _⟩ :
          kpPowerCenterPreimage D 0) = 1 := by
        apply Subtype.ext
        change D.localEmbedding (.inr w) (y (.inr w)) = 1
        rw [h1, map_one]
      rw [h2, map_one]
  have htrunc (F : Finset (NumberFieldPlace K)) :
      ∃ h : D.coverMap (truncate D y F) ∈ kpPowerCenterPreimage D 0, ω ⟨_, h⟩ = 1 := by
    induction F using Finset.induction_on with
    | empty =>
      have h0 : D.coverMap (truncate D y ∅) = 1 := by rw [truncate_empty, map_one]
      refine ⟨h0 ▸ (kpPowerCenterPreimage D 0).one_mem, ?_⟩
      have h2 : (⟨D.coverMap (truncate D y ∅), h0 ▸ (kpPowerCenterPreimage D 0).one_mem⟩ :
          kpPowerCenterPreimage D 0) = 1 := Subtype.ext h0
      rw [h2, map_one]
    | insert v F hv ih =>
      obtain ⟨hF, hωF⟩ := ih
      have hmul : D.coverMap (truncate D y (insert v F)) =
          D.coverMap (truncate D y F) * D.localEmbedding v (y v) := by
        rw [truncate_insert D y hv, map_mul]
        rfl
      have hmem := (kpPowerCenterPreimage D 0).mul_mem hF (hpiece v)
      refine ⟨hmul ▸ hmem, ?_⟩
      have h2 : (⟨D.coverMap (truncate D y (insert v F)), hmul ▸ hmem⟩ :
          kpPowerCenterPreimage D 0) = ⟨_, hF⟩ * ⟨_, hpiece v⟩ := Subtype.ext hmul
      rw [h2, map_mul, hωF, hpiece1, one_mul]
  let U : ∀ v, Set (D.localCocycle v).Extension := fun v => (levelTorus D L v : Set _)
  have hA : ∀ᶠ v in cofinite, U v ⊆ (D.liftedLevel v : Set (D.localCocycle v).Extension) :=
    (eventually_levelTorus_le D L).mono fun v hv => SetLike.coe_subset_coe.mpr hv
  let Φ := RestrictedProduct.coordinateBoxHomeomorph
    (A := fun v => (D.liftedLevel v : Set (D.localCocycle v).Extension)) U hA
  let u : ∀ v, U v := fun v => ⟨y v, hy v⟩
  let uF (F : Finset (NumberFieldPlace K)) : ∀ v, U v := fun v =>
    if v ∈ F then u v else ⟨1, (levelTorus D L v).one_mem⟩
  have hu : Tendsto uF atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun v => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop {v}] with F hF
    exact ite_eq_left (hF (Finset.mem_singleton_self v))
  have hΦ (F : Finset (NumberFieldPlace K)) :
      ((Φ (uF F) : RestrictedProduct.coordinateBox U) : D.RestrictedLocalCovers) =
        truncate D y F := by
    apply RestrictedProduct.ext
    intro v
    rw [RestrictedProduct.coordinateBoxHomeomorph_apply, truncate_apply]
    by_cases hv : v ∈ F
    · simp only [uF, ite_eq_left hv]
      rfl
    · simp only [uF, ite_eq_right hv]
  have hΦu : ((Φ u : RestrictedProduct.coordinateBox U) : D.RestrictedLocalCovers) = y := by
    apply RestrictedProduct.ext
    intro v
    rfl
  have hcont : Continuous fun z => D.coverMap
      ((Φ z : RestrictedProduct.coordinateBox U) : D.RestrictedLocalCovers) :=
    (D.coverMap_isOpenQuotientMap hOpen).continuous.comp
      (continuous_subtype_val.comp Φ.continuous)
  have hlim : Tendsto (fun F => D.coverMap (truncate D y F)) atTop
      (𝓝 (x : D.cocycle.Extension)) := by
    have h := (hcont.tendsto u).comp hu
    simp only [Function.comp_def, hΦ, hΦu, hyx] at h
    exact h
  have hlimP : Tendsto (fun F => (⟨D.coverMap (truncate D y F), (htrunc F).1⟩ :
      kpPowerCenterPreimage D 0)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hlim
  have hω := (hωc.tendsto x).comp hlimP
  have h1 : (ω ∘ fun F => (⟨D.coverMap (truncate D y F), (htrunc F).1⟩ :
      kpPowerCenterPreimage D 0)) = fun _ => 1 :=
    funext fun F => (htrunc F).2
  rw [h1] at hω
  exact tendsto_nhds_unique hω tendsto_const_nhds

end Convergence

section Rational

open Langlands.ClassFieldTheory.Global (ideleCoordinate ideleCoordinate_unitEmbedding)
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)

omit [NeZero n] in
/-- A rational diagonal matrix is the idelic diagonal matrix of its principal idèles. A private
lemma of `KPAdelicTorusMaximalAbelianProof` states the same for every rank. -/
private theorem rational_diagonal_eq_kpIdelicDiagonal (t : Fin 2 → Kˣ) :
    AdelicGL.rational K 2 (diagonalMatrixUnits K t) =
      kpIdelicDiagonal K 2 (fun i => IdeleGroup.principalIdele K (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change algebraMap K (NumberField.AdeleRing (𝓞 K) K) (Matrix.diagonal (fun a => (t a : K)) i j) =
    Matrix.diagonal (fun a =>
      (IdeleGroup.equivAdeleRingUnits (IdeleGroup.principalIdele K (t a))).val) i j
  simp only [IdeleGroup.equivAdeleRingUnits_principalIdele]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

/-- The local components of the lift of a rational diagonal matrix. -/
theorem rational_right_apply (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (t : Fin 2 → Kˣ) (v : NumberFieldPlace K) :
    (σ (diagonalMatrixUnits K t)).right v =
      dU (fun i => Units.map (algebraMap K (placeCompletion K v)).toMonoidHom (t i)) := by
  rw [right_apply_of_projection_eq_kpIdelicDiagonal D
    ((hσ _).trans (rational_diagonal_eq_kpIdelicDiagonal t)) v]
  simp only [idelePlaceComponent_principalIdele]

/-- The local components of an element of `H̃_{n,𝔸}` are diagonal with `n`-th power entries. -/
theorem right_apply_of_mem_kpPowerCenterPreimage {x : D.cocycle.Extension}
    (hx : x ∈ kpPowerCenterPreimage D 0) (v : NumberFieldPlace K) :
    ∃ a : Fin 2 → (placeCompletion K v)ˣ, x.right v = dU (a ^ n) := by
  obtain ⟨t, ht⟩ := (mem_kpPowerCenterPreimage_iff D x).mp hx
  refine ⟨fun i => idelePlaceComponent v (t i), ?_⟩
  rw [right_apply_of_projection_eq_kpIdelicDiagonal D ht v]
  congr 1
  funext i
  rw [Pi.pow_apply, Pi.pow_apply, map_pow]

omit [NeZero n] in
/-- The two local coordinates of a rational element at a finite place agree. A private lemma of
`KPRankTwoWhittakerRationalIntersectionProof` states the same. -/
private theorem compare_finitePrincipalCoordinate (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
      (Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom a) =
        ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a) := by
  apply Units.ext
  change finitePlaceCompletionRingEquiv v
      (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion (a : K)) =
    (ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a) : FiniteCompletion K v)
  rw [ideleCoordinate_unitEmbedding, finitePlaceCompletionRingEquiv_toCompletion,
    NumberField.FinitePlace.embedding_apply]
  rfl

variable [NumberField.IsTotallyComplex K] (hζ : (primitiveRoots n K).Nonempty)
  (E : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))
  {S : Finset (HeightOneSpectrum (𝓞 K))}

include hζ in
/-- A lifted rational diagonal matrix in the product of `H̃_{n,𝔸}` and the image of the level
components lies in `H̃_{n,𝔸}`: both rational entries are global `n`-th powers. -/
theorem rational_mem_kpPowerCenterPreimage
    (hS : IsPrincipalIdealRing (Set.integer (R := 𝓞 K) (S : Set (HeightOneSpectrum (𝓞 K))) K))
    (L : KPRankTwoWhittakerLevels E S) (hPow : IsKPRankTwoWhittakerPowerLevel E S L)
    (σ : RationalGL K 2 →* E.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection E (σ γ) = AdelicGL.rational K 2 γ)
    (t : Fin 2 → Kˣ) {p ℓ : E.cocycle.Extension} (hp : p ∈ kpPowerCenterPreimage E 0)
    (hℓ : ℓ ∈ adelicLevelTorus E L) (h : σ (diagonalMatrixUnits K t) = p * ℓ) :
    σ (diagonalMatrixUnits K t) ∈ kpPowerCenterPreimage E 0 := by
  classical
  have hH : σ (diagonalMatrixUnits K t) ∈ kpRankTwoWhittakerAdelicTorus E S :=
    h ▸ (kpRankTwoWhittakerAdelicTorus E S).mul_mem
      (kpPowerCenterPreimage_le_adelicTorus E S hp) (adelicLevelTorus_le E L hℓ)
  obtain ⟨b, e, hbe, -⟩ :=
    (kpRankTwoWhittakerRationalIntersection K n (rootsOfUnity n K) E S hS σ hσ t).mp hH
  obtain ⟨yℓ, hyℓ, hyℓx⟩ := hℓ
  -- the rational entries are local `n`-th powers at the places of `S`
  have hlocal (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) (i : Fin 2) :
      ∃ c : (placeCompletion K (.inl v))ˣ,
        c ^ n = Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i) := by
    obtain ⟨a, ha⟩ := right_apply_of_mem_kpPowerCenterPreimage E hp (.inl v)
    obtain ⟨hlev, β, hβ, hβy⟩ := hyℓ (.inl v)
    have hlev' : yℓ (.inl v) ∈ (L.splitAt ⟨v, hv⟩).range := by
      simp only [KPRankTwoWhittakerLevels.localLevel, dite_eq_left hv] at hlev
      exact hlev
    obtain ⟨z, hz⟩ := hlev'
    have hβz : diagonalMatrixUnits (placeCompletion K (.inl v)) β = z.val := by
      rw [hβy, ← hz]
      exact L.projection_splitAt ⟨v, hv⟩ z
    have hβpow := hPow ⟨v, hv⟩ β (hβz ▸ z.property) i
    obtain ⟨c, hc⟩ := hβpow
    have hmat : dU (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom
        (t i)) = dU (a ^ n * β) := by
      rw [← rational_right_apply E σ hσ t, h, NormalizedTwoCocycle.Extension.mul_right]
      change p.right (.inl v) * ℓ.right (.inl v) = _
      rw [ha, ← hyℓx, E.coverMap_right_apply, map_mul]
      congr 1
      rw [← diagonalMatrixUnits_eq_diagonalUnits]
      exact hβy.symm
    have hentry := congrFun (diagonalUnits_injective hmat) i
    refine ⟨a i * c, ?_⟩
    rw [mul_pow, hc]
    exact hentry.symm
  have hcoord (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ S) (i : Fin 2) :
      ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (t i)) ∈ localPowers v n := by
    obtain ⟨c, hc⟩ := hlocal v hv i
    exact ⟨Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom c,
      (map_pow (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) c n).symm.trans
        ((congrArg (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom) hc).trans
          (compare_finitePrincipalCoordinate v (t i)))⟩
  have he (i : Fin 2) : ∃ f : sUnits K S, f ^ n = e i := by
    refine (kpSUnitPowerDetection K n hζ S hS L.tameAway (e i)).mp fun v hv => ?_
    have h1 := hcoord v hv i
    rw [hbe i, map_mul, map_mul, map_pow, map_pow] at h1
    exact ((localPowers v n).mul_mem_cancel_left ((mem_localPowers_iff v n _).2
      ⟨ideleCoordinate v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (b i)), rfl⟩)).mp h1
  choose f hf using he
  apply (mem_kpPowerCenterPreimage_iff E _).mpr
  refine ⟨fun i => IdeleGroup.principalIdele K (b i * (f i : Kˣ)), ?_⟩
  rw [hσ, rational_diagonal_eq_kpIdelicDiagonal]
  congr 1
  funext i
  rw [Pi.pow_apply, ← map_pow, hbe i, mul_pow, ← hf i, Subgroup.coe_pow]

end Rational

section Topology

/-- The diagonal embedding of tuples of units into the general linear group is inducing. -/
theorem isInducing_diagonalMatrixUnits {F : Type*} [Field F] [TopologicalSpace F] {m : ℕ} :
    Topology.IsInducing
      (diagonalMatrixUnits F : (Fin m → Fˣ) → Matrix.GeneralLinearGroup (Fin m) F) := by
  let ι := (diagonalMatrixUnits F : (Fin m → Fˣ) →* Matrix.GeneralLinearGroup (Fin m) F)
  let g : Matrix.GeneralLinearGroup (Fin m) F → (Fin m → F × Fᵐᵒᵖ) := fun M i =>
    ((M : Matrix (Fin m) (Fin m) F) i i,
      MulOpposite.op (((M⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) i i))
  have hg : Continuous g := continuous_pi fun i =>
    (Units.continuous_val.matrix_elem i i).prodMk
      (MulOpposite.continuous_op.comp (Units.continuous_coe_inv.matrix_elem i i))
  have hinv (t : Fin m → Fˣ) : (ι t)⁻¹ = ι t⁻¹ := (map_inv ι t).symm
  have hι : Continuous ι := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous fun t : Fin m → Fˣ => Matrix.diagonal fun i => ((t i : Fˣ) : F)
      exact Continuous.matrix_diagonal (continuous_pi fun i =>
        Units.continuous_val.comp (continuous_apply i))
    · change Continuous fun t : Fin m → Fˣ => (((ι t)⁻¹ : Matrix.GeneralLinearGroup (Fin m) F) :
        Matrix (Fin m) (Fin m) F)
      simp_rw [hinv]
      change Continuous fun t : Fin m → Fˣ => Matrix.diagonal fun i => (((t⁻¹) i : Fˣ) : F)
      exact Continuous.matrix_diagonal (continuous_pi fun i =>
        Units.continuous_coe_inv.comp (continuous_apply i))
  have hgι : g ∘ ι = Pi.map fun _ => Units.embedProduct F := by
    funext t i
    simp only [Function.comp_apply, Pi.map_apply, g, hinv]
    change ((Matrix.diagonal fun j => ((t j : Fˣ) : F)) i i,
      MulOpposite.op ((Matrix.diagonal fun j => (((t⁻¹) j : Fˣ) : F)) i i)) = _
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  exact Topology.IsInducing.of_comp hι hg
    (hgι ▸ Topology.IsInducing.piMap fun _ => Units.isInducing_embedProduct)

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]

/-- The `n`-th powers are open in the units of every completion of a totally complex field. -/
theorem isOpen_range_powMonoidHom_placeCompletion (v : NumberFieldPlace K) :
    IsOpen ((powMonoidHom n : (placeCompletion K v)ˣ →* _).range : Set (placeCompletion K v)ˣ) := by
  rcases v with v | w
  · have hn : (n : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) ≠ 0 := by
      simpa only [map_natCast, map_zero] using
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion).injective.ne
          (show (n : K) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))
    exact GaloisCohomology.Local.isOpen_range_powMonoidHom
      (K := (NumberField.HeightOneSpectrum.adicAbv K v).Completion) hn
  · have h : ((powMonoidHom n : (placeCompletion K (.inr w))ˣ →* _).range :
        Set (placeCompletion K (.inr w))ˣ) = Set.univ :=
      Set.eq_univ_of_forall fun x => mem_powMonoidHom_range_of_isTotallyComplex n w x
    rw [h]
    exact isOpen_univ

variable (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The local power torus is open in the local rank-two inducing torus. -/
theorem isOpen_localPowerTorus_subgroupOf
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (v : NumberFieldPlace K) :
    IsOpen ((localPowerTorus D v).subgroupOf (kpRankTwoWhittakerLocalTorus D S v) :
      Set (kpRankTwoWhittakerLocalTorus D S v)) := by
  let F := placeCompletion K v
  let W : Subgroup (Fin 2 → Fˣ) := (powMonoidHom n : (Fin 2 → Fˣ) →* _).range
  have hW : IsOpen (W : Set (Fin 2 → Fˣ)) := by
    have hset : (W : Set (Fin 2 → Fˣ)) = Set.pi Set.univ
        (fun _ => ((powMonoidHom n : Fˣ →* Fˣ).range : Set Fˣ)) := by
      ext c
      constructor
      · rintro ⟨a, rfl⟩ i _
        exact ⟨a i, rfl⟩
      · intro h
        choose a ha using fun i => h i (Set.mem_univ i)
        exact ⟨a, funext ha⟩
    rw [hset]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_range_powMonoidHom_placeCompletion v
  obtain ⟨O, hO, hOW⟩ :=
    (isInducing_diagonalMatrixUnits (F := F) (m := 2)).isOpen_iff.mp hW
  have hset : ((localPowerTorus D v).subgroupOf (kpRankTwoWhittakerLocalTorus D S v) :
      Set (kpRankTwoWhittakerLocalTorus D S v)) =
      (fun x : kpRankTwoWhittakerLocalTorus D S v => projection (D.localCocycle v) x) ⁻¹' O := by
    ext ⟨x, hx⟩
    obtain ⟨t, -, hxt⟩ := hx
    simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_subgroupOf]
    change projection (D.localCocycle v) x ∈ W.map (diagonalMatrixUnits F) ↔
      projection (D.localCocycle v) x ∈ O
    rw [← hxt, Subgroup.mem_map_iff_mem (fun a b h => diagonalUnits_injective (by
      rwa [← diagonalMatrixUnits_eq_diagonalUnits, ← diagonalMatrixUnits_eq_diagonalUnits])),
      ← SetLike.mem_coe, ← hOW]
    rfl
  rw [hset]
  exact hO.preimage ((hπ v).continuous.comp continuous_subtype_val)

end Topology

section Algebra

/-- In a commutative group, a homomorphism to `ℂˣ` on a subgroup `P` that is trivial on
`P ∩ N` extends to the whole group, trivially on `N`. -/
theorem exists_character_extension {H : Type*} [Group H] (hcomm : ∀ a b : H, a * b = b * a)
    (P N : Subgroup H) (ω : P →* ℂˣ) (hω : ∀ p : P, (p : H) ∈ N → ω p = 1) :
    ∃ χ : H →* ℂˣ, (∀ p : P, χ p = ω p) ∧ ∀ x ∈ N, χ x = 1 := by
  let _ : CommGroup H := { ‹Group H› with mul_comm := hcomm }
  let φ : P →* H ⧸ N := (QuotientGroup.mk' N).comp P.subtype
  have hker : φ.ker ≤ ω.ker := fun p hp =>
    hω p ((QuotientGroup.eq_one_iff (p : H)).mp hp)
  let ω' : P ⧸ φ.ker →* ℂˣ := QuotientGroup.lift φ.ker ω hker
  obtain ⟨χ', hχ'⟩ := Langlands.Topology.exists_complex_character_extension
    (QuotientGroup.kerLift φ) (QuotientGroup.kerLift_injective φ) ω'
  refine ⟨χ'.comp (QuotientGroup.mk' N), fun p => ?_, fun x hx => ?_⟩
  · have h := DFunLike.congr_fun hχ' (QuotientGroup.mk p)
    exact h
  · change χ' (QuotientGroup.mk x) = 1
    rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]

end Algebra

section Continuity

attribute [local instance] RestrictedProductCocycleData.adelicTopology

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)
  (S : Finset (HeightOneSpectrum (𝓞 K)))

omit [NeZero n] in
/-- A restricted family whose image lies in the inducing torus has its components in the local
tori: the kernel of the cover map is central and lies over the identity. -/
theorem mem_localTorus_of_coverMap_mem (y : D.RestrictedLocalCovers)
    (hy : D.coverMap y ∈ kpRankTwoWhittakerAdelicTorus D S) (v : NumberFieldPlace K) :
    y v ∈ kpRankTwoWhittakerLocalTorus D S v := by
  obtain ⟨y', hy', hyy'⟩ := hy
  have h := congrArg (fun z : D.cocycle.Extension => z.right v) hyy'
  simp only [D.coverMap_right_apply] at h
  show (y v).right ∈ (kpRankTwoWhittakerTorusCoordinates n S v).map
    (diagonalMatrixUnits (placeCompletion K v))
  rw [← h]
  exact hy' v

omit [NeZero n] in
/-- An element of a local torus embeds into the inducing torus. -/
theorem localEmbedding_mem_adelicTorus [DecidableEq (NumberFieldPlace K)] (v : NumberFieldPlace K)
    (x : (D.localCocycle v).Extension) (hx : x ∈ kpRankTwoWhittakerLocalTorus D S v) :
    D.localEmbedding v x ∈ kpRankTwoWhittakerAdelicTorus D S := by
  refine ⟨RestrictedProduct.mulSingle D.liftedLevel v x, fun w => ?_, rfl⟩
  by_cases hw : w = v
  · subst hw
    rw [RestrictedProduct.mulSingle_eq_same]
    exact hx
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact one_mem _

omit [NeZero n] in
/-- The truncations of a family in the local tori map into the inducing torus. -/
theorem coverMap_truncate_mem [DecidableEq (NumberFieldPlace K)] (y : D.RestrictedLocalCovers)
    (hy : ∀ v, y v ∈ kpRankTwoWhittakerLocalTorus D S v) (F : Finset (NumberFieldPlace K)) :
    D.coverMap (truncate D y F) ∈ kpRankTwoWhittakerAdelicTorus D S := by
  refine ⟨truncate D y F, fun v => ?_, rfl⟩
  rw [truncate_apply]
  split_ifs
  · exact hy v
  · exact one_mem _

variable [NumberField.IsTotallyComplex K]
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

/-- A homomorphism on the inducing torus that agrees with a continuous `ω` on `H̃_{n,𝔸}` and is
trivial on the image of the level components is continuous. Near the identity it is the product
of its continuous local restrictions at finitely many places. -/
theorem continuous_of_eq_on_powerCenter_level
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (L : KPRankTwoWhittakerLevels D S) (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (hωc : Continuous ω)
    (χ : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (hχω : ∀ m : kpPowerCenterPreimage D 0,
      χ ⟨m, kpPowerCenterPreimage_le_adelicTorus D S m.2⟩ = ω m)
    (hχL : ∀ x (hx : x ∈ kpRankTwoWhittakerAdelicTorus D S), x ∈ adelicLevelTorus D L →
      χ ⟨x, hx⟩ = 1) :
    Continuous χ := by
  classical
  have : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  let H := kpRankTwoWhittakerAdelicTorus D S
  let Hl := kpRankTwoWhittakerLocalTorus D S
  -- the local restrictions are continuous
  let ι (v : NumberFieldPlace K) : Hl v →* H :=
    MonoidHom.codRestrict ((D.localEmbedding v).comp (Hl v).subtype) H
      (fun x => localEmbedding_mem_adelicTorus D S v x x.2)
  let χl (v : NumberFieldPlace K) : Hl v →* ℂˣ := χ.comp (ι v)
  have hχl (v : NumberFieldPlace K) : Continuous (χl v) := by
    apply Langlands.Topology.continuous_monoidHom_of_open_subgroup
      ((localPowerTorus D v).subgroupOf (Hl v)) (isOpen_localPowerTorus_subgroupOf D S hπ v)
    have heq (z : (localPowerTorus D v).subgroupOf (Hl v)) :
        ((χl v).comp ((localPowerTorus D v).subgroupOf (Hl v)).subtype) z =
          ω ⟨D.localEmbedding v ((z : Hl v) : (D.localCocycle v).Extension),
            localEmbedding_mem_kpPowerCenterPreimage D v _ z.2⟩ :=
      hχω ⟨D.localEmbedding v ((z : Hl v) : (D.localCocycle v).Extension),
        localEmbedding_mem_kpPowerCenterPreimage D v _ z.2⟩
    exact (continuous_congr heq).mpr (hωc.comp
      (((D.continuous_localEmbedding hOpen v).comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
  -- the finite set of places
  have hgood : ∀ᶠ v in cofinite, (∃ w, v = Sum.inl w ∧ w ∉ S) ∧
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) := by
    refine Filter.Eventually.and ?_ hOpen
    apply eventually_cofinite.mpr
    refine (((S : Set (HeightOneSpectrum (𝓞 K))).toFinite.image Sum.inl).union
      (Set.finite_range Sum.inr)).subset ?_
    rintro (w | w) hw
    · by_cases hwS : w ∈ S
      · exact Or.inl ⟨w, hwS, rfl⟩
      · exact (hw ⟨w, rfl, hwS⟩).elim
    · exact Or.inr ⟨w, rfl⟩
  let T : Finset (NumberFieldPlace K) := (eventually_cofinite.mp hgood).toFinset
  have hT (v : NumberFieldPlace K) (hv : v ∉ T) : (∃ w, v = Sum.inl w ∧ w ∉ S) ∧
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) := by
    by_contra h
    exact hv ((Set.Finite.mem_toFinset _).mpr h)
  let U : ∀ v, Set (D.localCocycle v).Extension := fun v =>
    if v ∈ T then Set.univ else (D.liftedLevel v : Set (D.localCocycle v).Extension)
  let box := RestrictedProduct.coordinateBox
    (A := fun v => (D.liftedLevel v : Set (D.localCocycle v).Extension)) U
  have hbox : IsOpen box := by
    refine RestrictedProduct.isOpen_coordinateBox U (fun v => ?_)
      (Eventually.of_forall fun v => ?_)
    · by_cases hv : v ∈ T
      · simp only [U, ite_eq_left hv]
        exact isOpen_univ
      · simp only [U, ite_eq_right hv]
        exact (hT v hv).2
    · by_cases hv : v ∈ T
      · simp only [U, ite_eq_left hv]
        exact Set.subset_univ _
      · simp only [U, ite_eq_right hv]
        exact subset_rfl
  have hbox1 : (1 : D.RestrictedLocalCovers) ∈ box := fun v => by
    by_cases hv : v ∈ T
    · simp only [U, ite_eq_left hv]
      exact Set.mem_univ _
    · simp only [U, ite_eq_right hv]
      exact (D.liftedLevel v).one_mem
  -- the product formula on the box
  have htrunc (y : D.RestrictedLocalCovers) (hy : ∀ v, y v ∈ Hl v)
      (F : Finset (NumberFieldPlace K)) :
      χ ⟨D.coverMap (truncate D y F), coverMap_truncate_mem D S y hy F⟩ =
        ∏ v ∈ F, χl v ⟨y v, hy v⟩ := by
    induction F using Finset.induction_on with
    | empty =>
      have h0 : (⟨D.coverMap (truncate D y ∅), coverMap_truncate_mem D S y hy ∅⟩ : H) = 1 :=
        Subtype.ext (by
          change D.coverMap (truncate D y ∅) = 1
          rw [truncate_empty, map_one])
      rw [h0, map_one, Finset.prod_empty]
    | insert v F hv ih =>
      have h2 : (⟨D.coverMap (truncate D y (insert v F)), coverMap_truncate_mem D S y hy _⟩ : H) =
          ⟨_, coverMap_truncate_mem D S y hy F⟩ * ι v ⟨y v, hy v⟩ := by
        apply Subtype.ext
        change D.coverMap (truncate D y (insert v F)) =
          D.coverMap (truncate D y F) * D.localEmbedding v (y v)
        rw [truncate_insert D y hv, map_mul]
        rfl
      rw [h2, map_mul, ih, Finset.prod_insert hv, mul_comm]
      rfl
  have hformula (y : D.RestrictedLocalCovers) (hyb : y ∈ box) (hy : ∀ v, y v ∈ Hl v)
      (hyH : D.coverMap y ∈ H) :
      χ ⟨D.coverMap y, hyH⟩ = ∏ v ∈ T, χl v ⟨y v, hy v⟩ := by
    let y' := (truncate D y T)⁻¹ * y
    have hy'L : D.coverMap y' ∈ adelicLevelTorus D L := by
      refine ⟨y', fun v => ?_, rfl⟩
      change (truncate D y T v)⁻¹ * y v ∈ levelTorus D L v
      rw [truncate_apply]
      by_cases hv : v ∈ T
      · rw [ite_eq_left hv, inv_mul_cancel]
        exact one_mem _
      · rw [ite_eq_right hv, inv_one, one_mul]
        obtain ⟨⟨w, rfl, hwS⟩, -⟩ := hT v hv
        have hlev : y (.inl w) ∈ D.liftedLevel (.inl w) := by
          have := hyb (.inl w)
          simp only [U, ite_eq_right hv] at this
          exact this
        refine ⟨?_, hy (.inl w)⟩
        simp only [KPRankTwoWhittakerLevels.localLevel, dite_eq_right hwS]
        exact hlev
    have hy'H : D.coverMap y' ∈ H := adelicLevelTorus_le D L hy'L
    have h2 : (⟨D.coverMap y, hyH⟩ : H) =
        ⟨_, coverMap_truncate_mem D S y hy T⟩ * ⟨D.coverMap y', hy'H⟩ := by
      apply Subtype.ext
      change D.coverMap y = D.coverMap (truncate D y T) * D.coverMap y'
      rw [← map_mul, mul_inv_cancel_left]
    rw [h2, map_mul, htrunc y hy T, hχL _ hy'H hy'L, mul_one]
  -- continuity at the identity
  apply continuous_of_continuousAt_one χ
  let Ŷ := kpRestrictedLocalSubgroup D Hl
  let G : Ŷ → ℂˣ := fun z => ∏ v ∈ T, χl v ⟨(z : D.RestrictedLocalCovers) v, z.2 v⟩
  have hG : Continuous G := continuous_finsetProd T fun v _ => (hχl v).comp
    (((RestrictedProduct.continuous_eval v).comp continuous_subtype_val).subtype_mk _)
  have hG1 : G 1 = 1 := Finset.prod_eq_one fun v _ => by
    have h1 : (⟨((1 : Ŷ) : D.RestrictedLocalCovers) v, (1 : Ŷ).2 v⟩ : Hl v) = 1 := rfl
    rw [h1, map_one]
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.mpr fun W hW => ?_
  have hGW : G ⁻¹' W ∈ 𝓝 (1 : Ŷ) := hG.continuousAt.preimage_mem_nhds (by rwa [hG1])
  obtain ⟨O', hO', hO'W⟩ := (mem_nhds_subtype _ _ _).mp hGW
  obtain ⟨O, hOsub, hOopen, h1O⟩ := mem_nhds_iff.mp (Filter.inter_mem hO' (hbox.mem_nhds hbox1))
  have hqO : IsOpen (D.coverMap '' O) := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap O hOopen
  refine Filter.mem_of_superset ((hqO.preimage continuous_subtype_val).mem_nhds
    ⟨1, h1O, map_one _⟩) ?_
  rintro ⟨x, hxH⟩ ⟨y, hyO, rfl⟩
  have hyl : ∀ v, y v ∈ Hl v := mem_localTorus_of_coverMap_mem D S y hxH
  have hGy : G ⟨y, hyl⟩ ∈ W := hO'W (hOsub hyO).1
  change χ ⟨D.coverMap y, hxH⟩ ∈ W
  rw [hformula y (hOsub hyO).2 hyl hxH]
  exact hGy

end Continuity

section Assembly

attribute [local instance] RestrictedProductCocycleData.adelicTopology

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))

include hζ in
/-- The extension assertion for a cover whose local rank-two inducing tori are commutative and
whose rational lift projects to the rational points. -/
theorem kpRankTwoWhittakerExtensionAt_of_commute (σ : RationalGL K 2 →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    (hcomm : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) → ∀ v,
        ∀ x ∈ kpRankTwoWhittakerLocalTorus D S v, ∀ y ∈ kpRankTwoWhittakerLocalTorus D S v,
          x * y = y * x) :
    KPRankTwoWhittakerExtensionAt D σ := by
  intro _ _ hOpen hπ S hS L hPow ε ω hω
  obtain ⟨-, ⟨hωc, -, hωR⟩, hωL⟩ := hω
  let H := kpRankTwoWhittakerAdelicTorus D S
  have hPH : kpPowerCenterPreimage D 0 ≤ H := kpPowerCenterPreimage_le_adelicTorus D S
  have hHcomm : ∀ a b : H, a * b = b * a := by
    rintro ⟨_, y, hy, rfl⟩ ⟨_, y', hy', rfl⟩
    apply Subtype.ext
    change D.coverMap y * D.coverMap y' = D.coverMap y' * D.coverMap y
    rw [← map_mul, ← map_mul]
    congr 1
    apply RestrictedProduct.ext
    intro v
    exact hcomm S L.tameAway v _ (hy v) _ (hy' v)
  let P' : Subgroup H := (kpPowerCenterPreimage D 0).subgroupOf H
  let N : Subgroup H := ((σ.comp (diagonalMatrixUnits K)).range).subgroupOf H ⊔
    (adelicLevelTorus D L).subgroupOf H
  let ω' : P' →* ℂˣ := ω.comp (Subgroup.subgroupOfEquivOfLe hPH).toMonoidHom
  have hω' : ∀ p : P', (p : H) ∈ N → ω' p = 1 := by
    intro p hp
    let _ : CommGroup H := { (inferInstance : Group H) with mul_comm := hHcomm }
    obtain ⟨r, hr, ℓ, hℓ, hrℓ⟩ := Subgroup.mem_sup.mp hp
    obtain ⟨t, ht⟩ := Subgroup.mem_subgroupOf.mp hr
    have hℓ' : ((ℓ : H) : D.cocycle.Extension) ∈ adelicLevelTorus D L :=
      Subgroup.mem_subgroupOf.mp hℓ
    have hp' : ((p : H) : D.cocycle.Extension) ∈ kpPowerCenterPreimage D 0 :=
      Subgroup.mem_subgroupOf.mp p.2
    have hrℓ' : ((r : H) : D.cocycle.Extension) * (ℓ : H) = (p : H) := congrArg Subtype.val hrℓ
    have hσt : σ (diagonalMatrixUnits K t) =
        ((p : H) : D.cocycle.Extension) * ((ℓ : H) : D.cocycle.Extension)⁻¹ := by
      rw [← hrℓ', mul_inv_cancel_right]
      exact ht
    have hrP : σ (diagonalMatrixUnits K t) ∈ kpPowerCenterPreimage D 0 :=
      rational_mem_kpPowerCenterPreimage hζ D hS L hPow σ hσ t hp' (inv_mem hℓ') hσt
    have hℓeq : ((ℓ : H) : D.cocycle.Extension) =
        (σ (diagonalMatrixUnits K t))⁻¹ * (p : H) := by
      rw [hσt, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have hℓP : ((ℓ : H) : D.cocycle.Extension) ∈ kpPowerCenterPreimage D 0 :=
      hℓeq ▸ mul_mem (inv_mem hrP) hp'
    have hsplit : ω' p = ω ⟨σ (diagonalMatrixUnits K t), hrP⟩ * ω ⟨_, hℓP⟩ := by
      rw [← map_mul]
      change ω _ = ω _
      congr 1
      apply Subtype.ext
      change ((p : H) : D.cocycle.Extension) = σ (diagonalMatrixUnits K t) * (ℓ : H)
      rw [hσt, inv_mul_cancel_right]
    rw [hsplit, hωR t _ rfl,
      eq_one_of_mem_adelicLevelTorus D hOpen L ω hωc hωL ⟨_, hℓP⟩ hℓ', one_mul]
  obtain ⟨χ, hχP, hχN⟩ := exists_character_extension hHcomm P' N ω' hω'
  have hχL : ∀ x (hx : x ∈ H), x ∈ adelicLevelTorus D L → χ ⟨x, hx⟩ = 1 := fun x hx hxL =>
    hχN _ (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr hxL))
  have hχω : ∀ m : kpPowerCenterPreimage D 0, χ ⟨m, hPH m.2⟩ = ω m := fun m =>
    hχP ⟨⟨m, hPH m.2⟩, m.2⟩
  refine ⟨χ, ⟨hPH, continuous_of_eq_on_powerCenter_level D S hOpen hπ L ω hωc χ hχω hχL,
    hχω, fun t h hht => hχN h (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mpr ⟨t, hht.symm⟩))⟩,
    ?_⟩
  let := Classical.decEq (NumberFieldPlace K)
  intro v x hx
  apply hχL _ hx
  have hloc := mem_localTorus_of_coverMap_mem D S
    (RestrictedProduct.mulSingle D.liftedLevel (.inl v) x.val) hx (.inl v)
  rw [RestrictedProduct.mulSingle_eq_same] at hloc
  refine ⟨RestrictedProduct.mulSingle D.liftedLevel (.inl v) x.val, fun w => ?_, rfl⟩
  by_cases hw : w = .inl v
  · subst hw
    rw [RestrictedProduct.mulSingle_eq_same]
    exact ⟨x.2, hloc⟩
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact one_mem _

end Assembly

end Langlands.KazhdanPatterson.KPRankTwoWhittakerExtension

namespace Langlands.KazhdanPatterson

universe u

/-- **Kazhdan–Patterson, §II.3, pp. 128–129.** In the rank-two Weil-symbol cover with `c = 0`,
every quasicharacter in `Ω_ε(𝔄) ∩ Ω` extends to the rank-two inducing torus with the same
finite-level restrictions and trivially on the lifted rational intersection. -/
theorem kpRankTwoWhittakerExtension : KPRankTwoWhittakerExtensionStatement.{u} := by
  intro K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor
  exact KPRankTwoWhittakerExtension.kpRankTwoWhittakerExtensionAt_of_commute hζ
    (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
    (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)
    (fun S htame v _ hx _ hy =>
      KPRankTwoWhittakerExtension.localTorus_commute hζ hc ρ hJ s hs hcoeff S htame v hx hy)

end Langlands.KazhdanPatterson
