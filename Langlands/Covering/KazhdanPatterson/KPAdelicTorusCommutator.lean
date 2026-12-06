import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL
import Langlands.Covering.KazhdanPatterson.CoverCenter
import Langlands.Covering.KazhdanPatterson.TorusCover
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices
import Langlands.KTheory.NumberFieldIdelicHilbert

/-! # The commutator of diagonal lifts in the adelic Kazhdan–Patterson cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function KTheory NumberField
open Langlands.Global (AdelicGL Adeles)
open GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl inl_injective)
open scoped RestrictedProduct commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Diagonal matrices over the adeles, parametrized by tuples in the idèle group. -/
def kpIdelicDiagonal (K : Type u) [Field K] [NumberField K] (r : ℕ) :
    (Fin r → IdeleGroup K) →* AdelicGL K r :=
  (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)).comp
    (MonoidHom.piMap fun _ : Fin r => IdeleGroup.equivAdeleRingUnits.toMonoidHom)

private theorem kpNumberFieldAdeleEquiv_symm_idele_apply (a : IdeleGroup K)
    (v : NumberFieldPlace K) :
    kpNumberFieldAdeleEquiv.symm (IdeleGroup.equivAdeleRingUnits a).val v =
      (idelePlaceComponent v a : placeCompletion K v) := by
  cases v <;> rfl

private theorem kpIdelicDiagonal_right_apply {n r : ℕ} [NeZero n] {A : Type*} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r) A}
    {x : D.cocycle.Extension} {t : Fin r → IdeleGroup K}
    (hx : kpNumberFieldAdelicProjection D x = kpIdelicDiagonal K r t)
    (v : NumberFieldPlace K) :
    x.right v = diagonalUnits (fun i => idelePlaceComponent v (t i)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun g : AdelicGL K r => g i j) hx
  rw [kpNumberFieldAdelicProjection_apply, kpNumberFieldAdelicLinearHomeomorph_apply] at hij
  have h := congrArg (fun a : Adeles K => kpNumberFieldAdeleEquiv.symm a v) hij
  rw [RingEquiv.symm_apply_apply, adelicLinearOfRestricted_apply] at h
  rw [diagonalUnits_val]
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

private theorem kpLocalLevel_diagonal_ratio {F A : Type u} [Field F] [CommGroup A]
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
    σ (diagonalUnits t, diagonalUnits w) / σ (diagonalUnits w, diagonalUnits t) =
      torusCommutatorPairing H c t w := by
  let g := diagonalUnits t
  let h := diagonalUnits w
  let τ := steinbergPushoutCocycle hc ρ
  have hgh : g * h = h * g := (Commute.all t w).map diagonalUnits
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
  change steinbergKPCocycle hc ρ n hn hA H c (diagonalUnits t, diagonalUnits w) /
    steinbergKPCocycle hc ρ n hn hA H c (diagonalUnits w, diagonalUnits t) = _
  rw [steinbergKPCocycle_diagonal _ _ _ _ _ _ _ hcoeff hinv,
    steinbergKPCocycle_diagonal _ _ _ _ _ _ _ hcoeff hinv, torusCommutatorPairing_apply]

private theorem finprod_torusPairing {n r : ℕ}
    (L : ∀ v : NumberFieldPlace K, (placeCompletion K v)ˣ →* (placeCompletion K v)ˣ →*
      rootsOfUnity n K)
    (H : IdeleGroup K →* IdeleGroup K →* rootsOfUnity n K)
    (hH : ∀ a b, H a b = ∏ᶠ v, L v (idelePlaceComponent v a) (idelePlaceComponent v b))
    (hL : ∀ a b, HasFiniteMulSupport
      (fun v => L v (idelePlaceComponent v a) (idelePlaceComponent v b)))
    (c : ℤ) (t w : Fin r → IdeleGroup K) :
    let f v := torusPairing (L v) c
      (fun i => idelePlaceComponent v (t i)) (fun i => idelePlaceComponent v (w i))
    (∏ᶠ v, f v) = torusPairing H c t w ∧ HasFiniteMulSupport f := by
  let P := (Finset.univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2)
  let a (ij : Fin r × Fin r) (v : NumberFieldPlace K) :=
    L v (idelePlaceComponent v (t ij.1)) (idelePlaceComponent v (w ij.2))
  let b (v : NumberFieldPlace K) :=
    L v (idelePlaceComponent v (∏ i, t i)) (idelePlaceComponent v (∏ i, w i))
  have ha (ij) : HasFiniteMulSupport (a ij) := hL _ _
  have hb : HasFiniteMulSupport b := hL _ _
  have heval (v : NumberFieldPlace K) (z : Fin r → IdeleGroup K) :
      (∏ i, idelePlaceComponent v (z i)) = idelePlaceComponent v (∏ i, z i) :=
    (map_prod (idelePlaceComponent v) z Finset.univ).symm
  simp only [torusPairing_apply, heval]
  change (∏ᶠ v, (∏ ij ∈ P, a ij v) * b v ^ c) =
      (∏ ij ∈ P, H (t ij.1) (w ij.2)) * H (∏ i, t i) (∏ i, w i) ^ c ∧
    HasFiniteMulSupport (fun v => (∏ ij ∈ P, a ij v) * b v ^ c)
  have hb' : HasFiniteMulSupport (fun v => b v ^ c) := hb.zpow c
  refine ⟨?_, (HasFiniteMulSupport.prod ha P).mul hb'⟩
  rw [finprod_mul_distrib (HasFiniteMulSupport.prod ha P) hb',
    finprod_prod_comm P (fun v ij => a ij v) (fun ij _ => ha ij)]
  change (∏ ij ∈ P, ∏ᶠ v, a ij v) * (∏ᶠ v, zpowGroupHom c (b v)) = _
  rw [← (zpowGroupHom c).map_finprod hb]
  change (∏ ij ∈ P, ∏ᶠ v, L v (idelePlaceComponent v (t ij.1))
    (idelePlaceComponent v (w ij.2))) * (∏ᶠ v, L v (idelePlaceComponent v (∏ i, t i))
      (idelePlaceComponent v (∏ i, w i))) ^ c = _
  simp_rw [← hH]

/-- For either convention, two lifts of adelic diagonal matrices commute exactly when the
idelic Hilbert commutator pairing is trivial on the underlying diagonal tuples. -/
theorem kpIdelicDiagonal_commute_iff {n r : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r) (rootsOfUnity n K))
    (hc : ∀ v : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1))
      (placeCompletion K v))}
    (s : ∀ v, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (L : ∀ v : NumberFieldPlace K, (placeCompletion K v)ˣ →* (placeCompletion K v)ˣ →*
      rootsOfUnity n K)
    (H : IdeleGroup K →* IdeleGroup K →* rootsOfUnity n K)
    (hH : (L = kpNumberFieldPlacePairing hζ ∧ H = ideleHilbertPairing hζ) ∨
      (L = WeilHilbertSymbol.kpNumberFieldPlacePairing hζ ∧ H = (ideleHilbertPairing hζ)⁻¹))
    (hD : ∀ v, D.localCocycle v =
      kpPullbackCocycle ((steinbergPushoutCocycle (hc v) (ρ v)).levelNormalizedCocycle (s v))
        (L v) c)
    (hcoeff : ∀ v (α : TypeARoot (r + 1)) a b, ρ v (typeASteinbergDefect α a b) = (L v a b)⁻¹)
    {x y : D.cocycle.Extension} {t w : Fin r → IdeleGroup K}
    (hx : kpNumberFieldAdelicProjection D x = kpIdelicDiagonal K r t)
    (hy : kpNumberFieldAdelicProjection D y = kpIdelicDiagonal K r w) :
    Commute x y ↔ torusCommutatorPairing H c t w = 1 := by
  have hfactor (a b : IdeleGroup K) :
      H a b = (∏ᶠ v, L v (idelePlaceComponent v a) (idelePlaceComponent v b)) ∧
      HasFiniteMulSupport (fun v => L v (idelePlaceComponent v a) (idelePlaceComponent v b)) := by
    rcases hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, ideleHilbertFactor_hasFiniteMulSupport hζ a b⟩
    · exact ⟨(finprod_inv_distrib (ideleHilbertFactor hζ a b)).symm,
        (ideleHilbertFactor_hasFiniteMulSupport hζ a b).fun_inv⟩
  have hskew (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
      L v b a = (L v a b)⁻¹ := by
    rcases hH with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (placeSteinbergSymbol hζ v).swap a b
    · exact congrArg Inv.inv ((placeSteinbergSymbol hζ v).swap a b)
  have hpow (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  have hbase : Commute x.right y.right := by
    apply (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).injective
    rw [map_mul, map_mul, ← kpNumberFieldAdelicProjection_apply D x,
      ← kpNumberFieldAdelicProjection_apply D y, hx, hy]
    exact (Commute.all t w).map (kpIdelicDiagonal K r)
  have hsupp (g h : Πʳ v : NumberFieldPlace K, [GeneralLinear r (placeCompletion K v),
      adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) r v]) :
      HasFiniteMulSupport (fun v => D.localCocycle v (g v, h v)) := by
    apply eventually_cofinite.mp
    filter_upwards [g.eventually, h.eventually] with v hg hh
    exact D.trivialOn v ⟨g v, hg⟩ ⟨h v, hh⟩
  have hpair := finprod_torusPairing (r := r) L H (fun a b => (hfactor a b).1)
    (fun a b => (hfactor a b).2) c
  have hratio : D.cocycle (x.right, y.right) / D.cocycle (y.right, x.right) =
      torusCommutatorPairing H c t w := by
    rw [RestrictedProductCocycleData.cocycle_apply, RestrictedProductCocycleData.cocycle_apply,
      ← finprod_div_distrib (hsupp x.right y.right) (hsupp y.right x.right)]
    calc
      _ = ∏ᶠ v, torusCommutatorPairing (L v) c
          (fun i => idelePlaceComponent v (t i)) (fun i => idelePlaceComponent v (w i)) := by
        apply finprod_congr
        intro v
        rw [kpIdelicDiagonal_right_apply hx v, kpIdelicDiagonal_right_apply hy v, hD]
        have hn : (n : placeCompletion K v) ≠ 0 := by
          simpa only [map_natCast, map_zero] using
            (algebraMap K (placeCompletion K v)).injective.ne
              (show (n : K) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))
        exact kpLocalLevel_diagonal_ratio (hc v) (ρ v) (s v) n
          hn hpow (L v) c
          (fun i a b => hcoeff v (TypeARoot.simple i) a b) (hskew v) _ _
      _ = _ := by
        simp only [torusCommutatorPairing_apply]
        rw [finprod_div_distrib (hpair t w).2 (hpair w t).2, (hpair t w).1, (hpair w t).1]
  change x * y = y * x ↔ _
  rw [← commutatorElement_eq_one_iff_mul_comm, CentralTwoCocycle.commutator_of_commute _ _ _ hbase,
    hratio, ← map_one (inl D.cocycle), (inl_injective _).eq_iff]

end Langlands.KazhdanPatterson
