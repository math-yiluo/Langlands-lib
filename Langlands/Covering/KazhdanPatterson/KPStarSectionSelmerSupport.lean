import Langlands.Covering.KazhdanPatterson.KPStarSectionLocalSupport
import Langlands.Covering.KazhdanPatterson.TorusPowerSelmerFinite
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumannCenter
import Langlands.Global.AdelicGLBorelWeights
import Langlands.Global.AdelicGLStandardCompact

/-!
# Finiteness of the rational torus classes on which a pure tensor does not vanish

On the number field cover of Kazhdan and Patterson, let `f` be a pure tensor whose local factors
are the spherical vectors `kpLocalSphericalVector` outside a finite set `S` of places. Let `T` be
a finite set of finite places such that every finite place `v ∉ T` lies outside `S` and the local
matrix of `e` at `v` lies in the tame level. If `f (σ(t) e) ≠ 0` for the rational diagonal matrix of
`t ∈ (Kˣ)ʳ`, then at every finite place `v ∉ T` the exponents at `v` of `tᵢ / tⱼ` and `tᵢᵐ`,
`m = r - 1 + 2rc`, are divisible by `n` (`mem_powerSelmer_of_pureTensor_ne_zero`). Consequently,
when `e` runs over the lifts of `diag(q) k` with `q` in a compact set of ideles and `k` in the
standard maximal compact subgroup, the contributing `t` have finite image modulo
`kpRationalPowerCenterTorus` (`finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor`).

The module also computes the local matrices `kpAdelicGLEval` of rational matrices, of the standard
maximal compact subgroup and of diagonal matrices of `S`-unit ideles.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField KTheory Langlands.Global IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.ClassFieldTheory.Global

attribute [local instance] trivialCoefficientAction

universe u

section AdeleEval

variable {K : Type u} [Field K] [NumberField K]

/-- The component at a place of a principal adele is the image in the completion. -/
theorem kpAdeleEval_algebraMap (v : NumberFieldPlace K) (a : K) :
    kpAdeleEval v (algebraMap K (Adeles K) a) = algebraMap K (placeCompletion K v) a := by
  have h : (kpNumberFieldAdeleEquiv (K := K)).symm (algebraMap K (Adeles K) a) =
      kpNumberFieldAdeleDiagonal a := by
    rw [RingEquiv.symm_apply_eq]
    exact (kpNumberFieldAdeleEquiv_diagonal a).symm
  change ((kpNumberFieldAdeleEquiv (K := K)).symm (algebraMap K (Adeles K) a)) v = _
  rw [h]
  rfl

/-- The local matrix of a rational matrix is its image over the completion. -/
theorem kpAdelicGLEval_rational (r : ℕ) (v : NumberFieldPlace K) (γ : RationalGL K r) :
    kpAdelicGLEval r v (AdelicGL.rational K r γ) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K v)) γ := by
  apply Units.ext
  ext i j
  rw [kpAdelicGLEval_apply_val, AdelicGL.rational_apply, kpAdeleEval_algebraMap]
  rfl

/-- The local matrix of a rational diagonal matrix. -/
theorem kpAdelicGLEval_rational_diagonalMatrixUnits (r : ℕ) (v : NumberFieldPlace K)
    (t : Fin r → Kˣ) :
    kpAdelicGLEval r v (AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K t)) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v)
        (fun i => Units.map (algebraMap K (placeCompletion K v)).toMonoidHom (t i)) := by
  rw [kpAdelicGLEval_rational]
  apply Units.ext
  ext i j
  change algebraMap K (placeCompletion K v) (Matrix.diagonal (fun i => (t i : K)) i j) =
    Matrix.diagonal (fun i => algebraMap K (placeCompletion K v) (t i : K)) i j
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact map_zero _

/-- At a finite place, the component of an adele is integral in the coordinates of the completions
exactly when its finite-adele component is integral. -/
theorem kpAdeleEval_inl_mem_iff (v : HeightOneSpectrum (𝓞 K)) (x : Adeles K) :
    kpAdeleEval (.inl v) x ∈ kpNumberFieldIntegralRings (.inl v) ↔
      x.2 v ∈ v.adicCompletionIntegers K := by
  have hx : finitePlaceCompletionRingEquiv v (kpAdeleEval (.inl v) x) = x.2 v :=
    RingEquiv.apply_symm_apply (finitePlaceCompletionRingEquiv v) (x.2 v)
  rw [← hx]
  exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v _).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v) _).trans
        (mem_kpNumberFieldIntegralRings_iff_norm v _).symm)).symm

variable {n : ℕ} {r : ℕ}

/-- At a tame finite place, the local matrix of an adelic matrix lies in the tame level exactly
when the finite-adele components at `v` of its entries and of the entries of its inverse are
integral. -/
theorem kpAdelicGLEval_mem_adelicTameLinearLevel_iff (v : HeightOneSpectrum (𝓞 K))
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (g : AdelicGL K r) :
    kpAdelicGLEval r (.inl v) g ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
        (kpNumberFieldTamePlaces (K := K) n) r (.inl v) ↔
      (∀ i j, (g i j).2 v ∈ v.adicCompletionIntegers K) ∧
        ∀ i j, ((g⁻¹ : AdelicGL K r) i j).2 v ∈ v.adicCompletionIntegers K := by
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
  simp only [kpAdelicGLEval_apply_val, kpAdeleEval_inl_mem_iff]

/-- At a tame finite place, the local matrix of an element of the standard maximal compact
subgroup lies in the tame level. -/
theorem kpAdelicGLEval_mem_adelicTameLinearLevel_of_mem_standardCompact
    (v : HeightOneSpectrum (𝓞 K)) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {g : AdelicGL K r} (hg : g ∈ PrimitiveAdelicHeight.standardCompact K r) :
    kpAdelicGLEval r (.inl v) g ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
        (kpNumberFieldTamePlaces (K := K) n) r (.inl v) := by
  rw [kpAdelicGLEval_mem_adelicTameLinearLevel_iff v hv]
  have h := ((PrimitiveAdelicHeight.mem_standardCompact_iff K r g).mp hg).2
  rw [FiniteAdelicGL.mem_standardIntegral] at h
  exact ⟨fun i j => h.1 i j v, fun i j => h.2 i j v⟩

/-- An idele with trivial exponent at `v` has integral component at `v`. -/
theorem ideleCoordinate_mem_adicCompletionIntegers_of_ideleExponent_eq_one
    (v : HeightOneSpectrum (𝓞 K)) {x : Ideles K} (hx : ideleExponent v x = 1) :
    (x : Adeles K).2 v ∈ v.adicCompletionIntegers K := by
  rw [ideleExponent_eq_one_iff] at hx
  exact le_of_eq hx

/-- At a tame finite place outside `S`, the local matrix of the diagonal matrix of a tuple of
`S`-unit ideles lies in the tame level. -/
theorem kpAdelicGLEval_diagonalMatrixUnits_mem_adelicTameLinearLevel
    {S : Finset (HeightOneSpectrum (𝓞 K))} (v : HeightOneSpectrum (𝓞 K))
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (hvS : v ∉ S)
    (q : Fin r → Ideles K) (hq : ∀ i, q i ∈ sUnitIdeles K S) :
    kpAdelicGLEval r (.inl v) (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) q) ∈
      adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
        (kpNumberFieldTamePlaces (K := K) n) r (.inl v) := by
  rw [kpAdelicGLEval_mem_adelicTameLinearLevel_iff v hv, ← map_inv]
  have hent (p : Fin r → Ideles K) (hp : ∀ i, p i ∈ sUnitIdeles K S) (i j : Fin r) :
      (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) p i j).2 v ∈
        v.adicCompletionIntegers K := by
    rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply]
    split_ifs
    · exact ideleCoordinate_mem_adicCompletionIntegers_of_ideleExponent_eq_one v
        (mem_sUnitIdeles_iff.mp (hp i) v hvS)
    · exact zero_mem _
  exact ⟨hent q hq, hent q⁻¹ fun i => inv_mem (hq i)⟩

end AdeleEval

section Contributing

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The rational tuples `t ∈ (Kˣ)ʳ` for which `f (σ(t) e) ≠ 0` for some `e` over `diag(q) k`, with
`q ∈ Cʳ` and `k` in the standard maximal compact subgroup `K_𝔸`. -/
def kpContributingRationalTuples (σ : RationalGL K r →* D.cocycle.Extension)
    (f : D.cocycle.Extension → ℂ) (C : Set (Ideles K)) : Set (Fin r → Kˣ) :=
  {t | ∃ q ∈ Set.univ.pi (fun _ => C), ∃ k ∈ PrimitiveAdelicHeight.standardCompact K r,
    ∃ e : D.cocycle.Extension,
      kpNumberFieldAdelicProjection D e =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) q * k ∧
      f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e) ≠ 0}

end Contributing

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
/-- Local power Selmer conditions at a tame finite place, for an element whose base matrix is the
diagonal matrix of a rational tuple times an element of the tame level. -/
theorem exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero_of_mem_level
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : (D₀).liftedLevel (.inl v) ⊓ kpLocalTorusPreimage D₀ (.inl v) ≤ H (.inl v))
    (χ : H (.inl v) →* ℂˣ) (t : Fin r → Kˣ) {e : ((D₀).localCocycle (.inl v)).Extension}
    (he : (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v))
        (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)))⁻¹ *
          e.right ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
            (kpNumberFieldTamePlaces (K := K) n) r (.inl v))
    (hne : kpLocalSphericalVector D₀ hA (.inl v) (H (.inl v)) χ e ≠ 0) :
    (∀ i j, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i / t j)) ∧
      ∀ i, ∃ y : Multiplicative ℤ, y ^ n = unitExponent K v (t i ^ ((r : ℤ) - 1 + 2 * r * c)) := by
  let k := (D₀).levelLift (.inl v) ⟨_, he⟩
  have hk : k ∈ (D₀).liftedLevel (.inl v) := ⟨_, rfl⟩
  have hx : projection ((D₀).localCocycle (.inl v)) (e * k⁻¹) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v))
        (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)) := by
    rw [map_mul, map_inv]
    change e.right * ((GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v))
        (fun i => Units.map (algebraMap K (placeCompletion K (.inl v))).toMonoidHom (t i)))⁻¹ *
          e.right)⁻¹ = _
    group
  refine exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero hζ c hc ρ hJ s hs hcoeff hA
    hH v hv hLH χ t hx hk ?_
  rwa [inv_mul_cancel_right]

include hcoeff in
/-- **Power Selmer conditions from a nonvanishing pure tensor.** Let `F` be local factors that are
`1` on the lifted levels and equal to the spherical vectors `kpLocalSphericalVector` at every place
outside a finite set `S` of places, where each place outside `S` is also tame and satisfies
`K̃_v ∩ H̃_v ≤ H v`. If `∏ᶠ v, F v (y v) ≠ 0` and, at every finite
place outside `T` (whose places lie outside `S`), the base matrix of `y v` is the diagonal matrix of
`t ∈ (Kˣ)ʳ` times an element of the tame level, then `tᵢ / tⱼ` and `tᵢᵐ`, `m = r - 1 + 2rc`, lie in
`powerSelmer K n T`. -/
theorem mem_powerSelmer_of_finprod_ne_zero
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (χ : ∀ v, H v →* ℂˣ)
    (S : Finset (NumberFieldPlace K))
    (htame : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : ∀ v ∉ S, (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v)
    (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hF : ∀ v ∉ S, F v = kpLocalSphericalVector D₀ hA v (H v) (χ v))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ w ∉ T, (Sum.inl w : NumberFieldPlace K) ∉ S)
    (t : Fin r → Kˣ) (y : (D₀).RestrictedLocalCovers)
    (hy : ∀ w ∉ T, (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl w))
        (fun i => Units.map (algebraMap K (placeCompletion K (.inl w))).toMonoidHom (t i)))⁻¹ *
          (y (.inl w)).right ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
            (kpNumberFieldTamePlaces (K := K) n) r (.inl w))
    (hne : ∏ᶠ v, F v (y v) ≠ 0) :
    (∀ i j, t i / t j ∈ powerSelmer K n T) ∧
      ∀ i, t i ^ ((r : ℤ) - 1 + 2 * r * c) ∈ powerSelmer K n T := by
  have hfin : (Function.mulSupport fun v => F v (y v)).Finite := by
    refine (S.finite_toSet.union (eventually_cofinite.mp y.eventually)).subset ?_
    intro v hv
    by_contra h
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv (hF1 v h.1 _ h.2)
  have hloc (v : NumberFieldPlace K) : F v (y v) ≠ 0 := fun h0 =>
    hne (finprod_eq_zero _ v h0 hfin)
  have hsel (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ T) :=
    exists_pow_eq_unitExponent_of_kpLocalSphericalVector_ne_zero_of_mem_level hζ c hc ρ hJ s hs
      hcoeff hA hH w (htame _ (hT w hw)) (hLH _ (hT w hw)) (χ _) t (hy w hw)
      (by rw [← hF _ (hT w hw)]; exact hloc _)
  exact ⟨fun i j => mem_powerSelmer_iff.mpr fun w hw => (hsel w hw).1 i j,
    fun i => mem_powerSelmer_iff.mpr fun w hw => (hsel w hw).2 i⟩

include hcoeff in
/-- **Power Selmer conditions for the rational torus.** For `f` a pure tensor of local factors as
in `mem_powerSelmer_of_finprod_ne_zero`, if `f (σ(t) e) ≠ 0` for the rational diagonal matrix of
`t ∈ (Kˣ)ʳ` and an element `e` whose local matrices at the finite places outside `T` lie in the tame
level, then `tᵢ / tⱼ` and `tᵢᵐ`, `m = r - 1 + 2rc`, lie in `powerSelmer K n T`. -/
theorem mem_powerSelmer_of_pureTensor_ne_zero
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (χ : ∀ v, H v →* ℂˣ)
    (S : Finset (NumberFieldPlace K))
    (htame : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : ∀ v ∉ S, (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v)
    (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hF : ∀ v ∉ S, F v = kpLocalSphericalVector D₀ hA v (H v) (χ v))
    {f : (D₀).cocycle.Extension → ℂ} (hf : ∀ x, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ w ∉ T, (Sum.inl w : NumberFieldPlace K) ∉ S)
    (t : Fin r → Kˣ) (e : (D₀).cocycle.Extension)
    (he : ∀ w ∉ T, kpAdelicGLEval r (.inl w) (kpNumberFieldAdelicProjection D₀ e) ∈
      adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
        (kpNumberFieldTamePlaces (K := K) n) r (.inl w))
    (hne : f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e) ≠ 0) :
    (∀ i j, t i / t j ∈ powerSelmer K n T) ∧
      ∀ i, t i ^ ((r : ℤ) - 1 + 2 * r * c) ∈ powerSelmer K n T := by
  obtain ⟨y, hy⟩ := (D₀).coverMap_surjective (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e)
  refine mem_powerSelmer_of_finprod_ne_zero hζ c hc ρ hJ s hs hcoeff hA hH χ S htame hLH F hF1 hF
    T hT t y (fun w hw => ?_) (by rw [← hf, hy]; exact hne)
  have h : (y (.inl w)).right = kpAdelicGLEval r (.inl w)
      (kpNumberFieldAdelicProjection D₀ ((D₀).coverMap y)) := by
    rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    rfl
  rw [h, hy, map_mul, hσ, map_mul, kpAdelicGLEval_rational_diagonalMatrixUnits,
    inv_mul_cancel_left]
  exact he w hw

/-- Rational tuples in `torusScalarPowerSubgroup` lie in `kpRationalPowerCenterTorus`. -/
theorem torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ) :
    torusScalarPowerSubgroup (U := Kˣ) c n r ≤ kpRationalPowerCenterTorus D₀ c σ := by
  intro t ht
  refine ⟨fun i => diagonalUnits K (t i), piMap_mem_torusScalarPowerSubgroup _ c n ht, ?_⟩
  change _ = kpNumberFieldAdelicProjection D₀ (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t))
  rw [hσ]
  apply Units.ext
  ext i j
  simp only [AdelicGL.rational_apply, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
    Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact (map_zero _).symm

include hcoeff in
/-- **Finiteness of the contributing rational torus classes.** For `f` a pure tensor as in
`mem_powerSelmer_of_finprod_ne_zero` and a compact set `C` of ideles, the tuples `t ∈ (Kˣ)ʳ` with
`f (σ(t) e) ≠ 0` for some `e` over `diag(q) k`, `q ∈ Cʳ` and `k` in the standard maximal compact
subgroup (`kpContributingRationalTuples`), have finite image in
`(Kˣ)ʳ / kpRationalPowerCenterTorus`. -/
theorem finite_image_mk_kpRationalPowerCenterTorus_of_pureTensor
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (χ : ∀ v, H v →* ℂˣ)
    (S : Finset (NumberFieldPlace K))
    (htame : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : ∀ v ∉ S, (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v)
    (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hF : ∀ v ∉ S, F v = kpLocalSphericalVector D₀ hA v (H v) (χ v))
    {f : (D₀).cocycle.Extension → ℂ} (hf : ∀ x, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {C : Set (Ideles K)} (hC : IsCompact C) :
    (QuotientGroup.mk' (kpRationalPowerCenterTorus D₀ c σ) ''
      kpContributingRationalTuples D₀ σ f C).Finite := by
  classical
  obtain ⟨SC, hSC⟩ := exists_subset_sUnitIdeles_of_isCompact hC
  let T := S.preimage Sum.inl Sum.inl_injective.injOn ∪ SC
  have hT (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ T) : (Sum.inl w : NumberFieldPlace K) ∉ S :=
    fun h => hw (Finset.mem_union_left _ (Finset.mem_preimage.mpr h))
  have hsub : kpContributingRationalTuples D₀ σ f C ⊆
      {t | (∀ i j, t i / t j ∈ powerSelmer K n T) ∧
        ∀ i, t i ^ ((r : ℤ) - 1 + 2 * r * c) ∈ powerSelmer K n T} := by
    rintro t ⟨q, hq, k, hk, e, hpe, hne⟩
    refine mem_powerSelmer_of_pureTensor_ne_zero hζ c hc ρ hJ s hs hcoeff hA hH χ S htame hLH F
      hF1 hF hf hσ T hT t e (fun w hw => ?_) hne
    have hwS : w ∉ SC := fun h => hw (Finset.mem_union_right _ h)
    rw [hpe, map_mul]
    exact mul_mem
      (kpAdelicGLEval_diagonalMatrixUnits_mem_adelicTameLinearLevel w (htame _ (hT w hw)) hwS q
        fun i => hSC (hq i (Set.mem_univ i)))
      (kpAdelicGLEval_mem_adelicTameLinearLevel_of_mem_standardCompact w (htame _ (hT w hw)) hk)
  have hle := torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus hζ c hc ρ hJ s hs hσ
  refine (((finite_image_mk_torusScalarPowerSubgroup (NeZero.ne n) T c r).image
    (QuotientGroup.map _ _ (MonoidHom.id _) hle)).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨QuotientGroup.mk t, ⟨t, hsub ht, rfl⟩, rfl⟩

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
