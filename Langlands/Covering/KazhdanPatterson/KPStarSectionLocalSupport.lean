import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Global.Arithmetic.PowerSelmerFinite
import Langlands.Global.Arithmetic.SUnitIdeleTopology

/-!
# Local support of spherical vectors on the covered torus and power Selmer conditions

At a tame place, the function `kpLocalSphericalVector` of a subgroup `H` of the covered torus and
a character `χ` of `H` (defined by choosing a factorization in `H U_v K̃_v` and extended by zero;
it is the normalized spherical vector when `χ` is trivial on `H ∩ K̃_v`) vanishes on `x K̃_v` for
`x` in the covered torus unless `x ∈ H K̃_v`; this holds for every `χ`. On the
number field cover of Kazhdan and Patterson, when `K̃_v ∩ H̃_v ≤ H` and `H` is commutative, every
element of `H` commutes with `K̃_v ∩ H̃_v` and so lies in the local power center times
`K̃_v ∩ H̃_v` (`kpLocalTameTorus_decomposition_of_commutes`); hence the diagonal entries of `x` are
a `torusScalarPowerSubgroup` tuple times integral units. For the image of a rational tuple
`t ∈ (Kˣ)ʳ` this gives the local conditions defining `powerSelmer K n S` for `tᵢ / tⱼ` and
`tᵢᵐ`, `m = r - 1 + 2rc`. The exponent of `K_v^×` used for this is `kpLocalExponent`.

The module also shows that a compact set of ideles consists of `S`-unit ideles for a finite `S`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField KTheory Langlands.Global IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.Arithmetic.IdeleSUnits Langlands.Global.Arithmetic.SUnitIdeleTopology
open Langlands.ClassFieldTheory.Global

attribute [local instance] trivialCoefficientAction

universe u w

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)

/-- At a tame place, for any character `χ` of `H`, if `kpLocalSphericalVector D hA v H χ` does not
vanish at `x k` with `x` in the covered torus and `k` in the lifted level, then `x ∈ H K̃_v`. -/
theorem exists_inv_mul_mem_liftedLevel_of_kpLocalSphericalVector_ne_zero
    (v : NumberFieldPlace K) (hv : v ∈ kpNumberFieldTamePlaces n) {H : Subgroup (E v)}
    (hH : H ≤ kpLocalTorusPreimage D v) (χ : H →* ℂˣ) {x k : E v}
    (hx : x ∈ kpLocalTorusPreimage D v) (hk : k ∈ D.liftedLevel v)
    (hne : kpLocalSphericalVector D hA v H χ (x * k) ≠ 0) :
    ∃ m ∈ H, m⁻¹ * x ∈ D.liftedLevel v := by
  by_contra hcon
  apply hne
  apply kpLocalSphericalVector_eq_zero
  rintro ⟨m, u, k', he⟩
  apply hcon
  refine ⟨m, m.2, ?_⟩
  have ht : (m : E v)⁻¹ * x ∈ kpLocalTorusPreimage D v := mul_mem (inv_mem (hH m.2)) hx
  have hcj : ((m : E v)⁻¹ * x)⁻¹ * (u : E v)⁻¹ * ((m : E v)⁻¹ * x) ∈
      kpLocalLiftedUnipotent D hA v := by
    simpa only [inv_inv] using
      conj_mem_kpLocalLiftedUnipotent D hA v (inv_mem ht) (inv_mem u.2)
  refine kpLocalTorus_mem_liftedLevel_of_mul D hA v hv ht hcj ?_
  have hx' : x = (m : E v) * u * k' * k⁻¹ := by rw [← he, mul_inv_cancel_right]
  have heq : (m : E v)⁻¹ * x * (((m : E v)⁻¹ * x)⁻¹ * (u : E v)⁻¹ * ((m : E v)⁻¹ * x)) =
      (k' : E v) * k⁻¹ := by
    rw [hx']
    group
  rw [heq]
  exact mul_mem k'.2 (inv_mem hk)

end General

/-- The exponent `K_v^× → ℤ` (multiplicatively) at a finite place, through the comparison of the
completion `placeCompletion K (.inl v)` with `v.adicCompletion K`. -/
def kpLocalExponent {K : Type u} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (placeCompletion K (.inl v))ˣ →* Multiplicative ℤ :=
  (unitsExponent v).comp (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom)

section Exponent

variable {K : Type u} [Field K] [NumberField K]

/-- On `Kˣ`, the local exponent is the exponent `unitExponent K v`. -/
theorem kpLocalExponent_algebraMap (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    kpLocalExponent v (Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom a) =
      unitExponent K v a := by
  apply Multiplicative.toAdd.injective
  apply WithZero.exp_injective
  change WithZero.exp (Multiplicative.toAdd (unitsExponent v _)) =
    WithZero.exp (Multiplicative.toAdd (ideleExponent v (IdeleGroup.unitEmbedding (𝓞 K) K a)))
  rw [exp_ideleExponent_unitEmbedding, ← valued_units]
  change Valued.v (finitePlaceCompletionRingEquiv v
    (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (a : K))) = _
  rw [finitePlaceCompletionRingEquiv_toCompletion, FinitePlace.embedding_apply]
  exact valuedAdicCompletion_eq_valuation' v (a : K)

private theorem valued_eq_one_of_mul_eq_one {v : HeightOneSpectrum (𝓞 K)} {R : Type*} [Field R]
    (e : R ≃+* v.adicCompletion K) {x y : R} (hxy : x * y = 1) (h1 : Valued.v (e x) ≤ 1)
    (h2 : Valued.v (e y) ≤ 1) : Valued.v (e x) = 1 := by
  have hmul : Valued.v (e x) * Valued.v (e y) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, hxy, map_one, Valuation.map_one]
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := hmul.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

/-- A unit `u` of `K_v` with `u` and `u⁻¹` in the ring of integers has exponent zero. -/
theorem kpLocalExponent_eq_one_of_mem (v : HeightOneSpectrum (𝓞 K))
    (u : (placeCompletion K (.inl v))ˣ) (hu : (u : placeCompletion K (.inl v)) ∈
      kpNumberFieldIntegralRings (.inl v))
    (hu' : ((u⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
      kpNumberFieldIntegralRings (.inl v)) :
    kpLocalExponent v u = 1 := by
  have hint (x : (HeightOneSpectrum.adicAbv K v).Completion)
      (hx : x ∈ kpNumberFieldIntegralRings (.inl v)) :
      Valued.v (finitePlaceCompletionRingEquiv v x) ≤ 1 :=
    (finitePlaceCompletionRingEquiv_mem_integers_iff v x).mpr
      ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).mpr
        ((mem_kpNumberFieldIntegralRings_iff_norm v x).mp hx))
  change unitsExponent v _ = 1
  rw [unitsExponent_eq_one_iff]
  have h1 := hint _ hu
  have h2 := hint _ hu'
  change Valued.v (finitePlaceCompletionRingEquiv v (u : placeCompletion K (.inl v))) = 1
  exact valued_eq_one_of_mul_eq_one (finitePlaceCompletionRingEquiv v) (Units.mul_inv u) h1 h2

end Exponent

/-- A compact set of ideles consists of `S`-unit ideles for some finite set `S` of finite
places. -/
theorem exists_subset_sUnitIdeles_of_isCompact {K : Type u} [Field K] [NumberField K]
    {C : Set (Ideles K)} (hC : IsCompact C) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), C ⊆ sUnitIdeles K S := by
  classical
  refine hC.elim_directed_cover (fun S => (sUnitIdeles K S : Set (Ideles K)))
    (fun S => isOpen_sUnitIdeles K S) (fun y _ => ?_) (fun S T => ⟨S ∪ T, ?_, ?_⟩)
  · have hsupp : (Function.mulSupport fun v => ideleExponent v y).Finite := by
      apply (ideleOrder_finite_support y).subset
      intro v hv h0
      apply hv
      change -Multiplicative.toAdd (ideleExponent v y) = 0 at h0
      rw [neg_eq_zero] at h0
      exact h0
    refine Set.mem_iUnion.mpr ⟨hsupp.toFinset, ?_⟩
    rw [SetLike.mem_coe, mem_sUnitIdeles_iff]
    intro v hv
    by_contra h
    exact hv (hsupp.mem_toFinset.mpr h)
  · exact sUnitIdeles_mono Finset.subset_union_left
  · exact sUnitIdeles_mono Finset.subset_union_right


section Exponent

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

/-- If the image of `a ∈ Kˣ` in `K_v^×` is an `n`-th power times an integral unit, the exponent of
`a` at `v` is divisible by `n`. -/
theorem exists_pow_eq_unitExponent_of_local (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ)
    (b w : (placeCompletion K (.inl v))ˣ)
    (hw : (w : placeCompletion K (.inl v)) ∈ kpNumberFieldIntegralRings (.inl v))
    (hw' : ((w⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
      kpNumberFieldIntegralRings (.inl v))
    (ha : Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom a = b ^ n * w) :
    ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v a := by
  refine ⟨kpLocalExponent v b, ?_⟩
  rw [← kpLocalExponent_algebraMap, ha, map_mul, kpLocalExponent_eq_one_of_mem v w hw hw',
    mul_one, map_pow]

/-- Local power Selmer conditions for a rational tuple: if the image of `t ∈ (Kˣ)ʳ` in `(K_v^×)ʳ`
is `p w` with `p` in `torusScalarPowerSubgroup c n r` and `w` a tuple of integral units, then the
exponents at `v` of `tᵢ / tⱼ` and of `tᵢᵐ`, `m = r - 1 + 2rc`, are divisible by `n`. -/
theorem exists_pow_eq_unitExponent_of_torusScalarPower {r : ℕ} (c : ℤ)
    (v : HeightOneSpectrum (𝓞 K)) (t : Fin r → Kˣ)
    (p w : Fin r → (placeCompletion K (.inl v))ˣ)
    (hp : p ∈ torusScalarPowerSubgroup (U := (placeCompletion K (.inl v))ˣ) c n r)
    (hw : ∀ i, (w i : placeCompletion K (.inl v)) ∈ kpNumberFieldIntegralRings (.inl v) ∧
      (((w i)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
        kpNumberFieldIntegralRings (.inl v))
    (ht : (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)) =
      p * w) :
    (∀ i j, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i / t j)) ∧
      ∀ i, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i ^ ((r : ℤ) - 1 + 2 * r * c)) := by
  let φ := kpLocalExponent v
  let ι := Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom
  let P := (powMonoidHom n : (placeCompletion K (.inl v))ˣ →* _).range
  have hφP {z} (hz : z ∈ P) : ∃ y : Multiplicative ℤ, y ^ n = φ z := by
    obtain ⟨b, rfl⟩ := hz
    exact ⟨φ b, (map_pow φ b n).symm⟩
  have hψ (a : Kˣ) : unitExponent K v a = φ (ι a) := (kpLocalExponent_algebraMap v a).symm
  have hti (i : Fin r) : φ (ι (t i)) = φ (p i) := by
    have h := congrFun ht i
    change ι (t i) = p i * w i at h
    rw [h, map_mul, kpLocalExponent_eq_one_of_mem v (w i) (hw i).1 (hw i).2, mul_one]
  obtain ⟨δ, hδ, hpδ⟩ := hp
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [hψ, map_div, map_div, hti, hti, ← map_div]
    apply hφP
    have h := P.div_mem (hpδ i) (hpδ j)
    rwa [div_div_div_cancel_right] at h
  · rw [hψ, map_zpow, map_zpow, hti, ← map_zpow]
    apply hφP
    have h := P.mul_mem (P.zpow_mem (hpδ i) ((r : ℤ) - 1 + 2 * r * c)) hδ
    rwa [zpowGroupHom_apply, ← mul_zpow, div_mul_cancel] at h

end Exponent

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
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
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
/-- **Support of the spherical vector on the covered torus.** At a tame finite place `v` where
`K̃_v ∩ H̃_v ≤ H v`, for a family `H` of local maximal commutative subgroups of the covered tori: if
`kpLocalSphericalVector` of `H v` and any character does not vanish at `x k`, with `k` in the
lifted level and `x` over the diagonal matrix of `t`, then `t` is a tuple in `torusScalarPowerSubgroup c n r` times a tuple of
units of the ring of integers of `K_v`. -/
theorem exists_torusScalarPower_mul_integral_of_kpLocalSphericalVector_ne_zero
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) ≤ H (.inl v))
    (χ : H (.inl v) →* ℂˣ) {x k : ((D₀).localCocycle (.inl v)).Extension}
    {t : Fin r → (placeCompletion K (.inl v))ˣ}
    (hx : projection ((D₀).localCocycle (.inl v)) x =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v)) t)
    (hk : k ∈ (D₀).liftedLevel (.inl v))
    (hne : kpLocalSphericalVector D₀ hA (.inl v) (H (.inl v)) χ (x * k) ≠ 0) :
    ∃ p ∈ torusScalarPowerSubgroup (U := (placeCompletion K (.inl v))ˣ) c n r,
      ∃ w : Fin r → (placeCompletion K (.inl v))ˣ,
        (∀ i, (w i : placeCompletion K (.inl v)) ∈ kpNumberFieldIntegralRings (.inl v) ∧
          (((w i)⁻¹ : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
            kpNumberFieldIntegralRings (.inl v)) ∧
        t = p * w := by
  have hxQ : x ∈ kpLocalTorusPreimage D₀ (.inl v) := ⟨t, hx.symm⟩
  obtain ⟨m, hm, hmx⟩ := exists_inv_mul_mem_liftedLevel_of_kpLocalSphericalVector_ne_zero D₀ hA
    (.inl v) hv (hH.1 _) χ hxQ hk hne
  obtain ⟨z, hz, k₁, hk₁, rfl⟩ := kpLocalTameTorus_decomposition_of_commutes hζ c hc ρ hJ s hs
    hcoeff v hv (hH.1 _ hm) (fun y hy => hH.2.1 _ _ hm _ (hLH hy))
  obtain ⟨p, hp, hpz⟩ := hz
  have hzx : z⁻¹ * x ∈ (D₀).liftedLevel (.inl v) := by
    have h := mul_mem hk₁.1 hmx
    rwa [mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
  have hproj : projection ((D₀).localCocycle (.inl v)) (z⁻¹ * x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v)) (p⁻¹ * t) := by
    rw [map_mul, map_inv, hx, ← hpz, map_mul, map_inv]
  have hI : projection ((D₀).localCocycle (.inl v)) (z⁻¹ * x) ∈ adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r (.inl v) :=
    (((D₀).mem_liftedLevel_iff _ _).mp hzx).2
  rw [hproj, adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup] at hI
  refine ⟨p, hp, p⁻¹ * t, fun i => ⟨?_, ?_⟩, (mul_inv_cancel_left p t).symm⟩
  · have h := hI.1 i i
    rwa [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] at h
  · have h := hI.2 i i
    rwa [← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_apply_eq] at h

include hcoeff in
/-- **Local power Selmer conditions from the spherical vector.** At a tame finite place `v` where
`K̃_v ∩ H̃_v ≤ H v`: if `kpLocalSphericalVector` of `H v` and any character does not vanish at
`x k`, with `k` in the lifted level and `x` over the diagonal matrix of the image of a rational
tuple `t ∈ (Kˣ)ʳ`, then the exponents at `v` of `tᵢ / tⱼ` and of `tᵢᵐ`, `m = r - 1 + 2rc`, are divisible by `n`. -/
theorem exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) ≤ H (.inl v))
    (χ : H (.inl v) →* ℂˣ) {x k : ((D₀).localCocycle (.inl v)).Extension} (t : Fin r → Kˣ)
    (hx : projection ((D₀).localCocycle (.inl v)) x =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v))
        (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)))
    (hk : k ∈ (D₀).liftedLevel (.inl v))
    (hne : kpLocalSphericalVector D₀ hA (.inl v) (H (.inl v)) χ (x * k) ≠ 0) :
    (∀ i j, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i / t j)) ∧
      ∀ i, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i ^ ((r : ℤ) - 1 + 2 * r * c)) := by
  obtain ⟨p, hp, w, hw, ht⟩ :=
    exists_torusScalarPower_mul_integral_of_kpLocalSphericalVector_ne_zero hζ c hc ρ hJ s hs
      hcoeff hA hH v hv hLH χ hx hk hne
  exact exists_pow_eq_unitExponent_of_torusScalarPower c v t p w hp hw ht

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
