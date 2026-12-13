import Langlands.Covering.KazhdanPatterson.KPSphericalRootValue
import Langlands.Covering.KazhdanPatterson.KPSphericalBallIntegral

/-! # Stabilization of the truncated rank-one integral -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative Filter MeasureTheory

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  {i j : Fin (m+1)} (h : i.val + 1 = j.val)
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
  (z : Multiplicative (Fin (m+1) → ℤ) →* ℂˣ) (hz : z (ofAdd 1) = M.χ M.tC)

local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "q" => (LocalField.residueCardinality F : ℂ)
local notation "ω" => z * latticeModulus M
local notation "η" => MonoidHom.comp z (latticeSwap i j) * latticeModulus M

/-- The simple-root integral with a shifted truncation subtracted. -/
def truncatedRoot (g : E) (l : ℤ) : ℂ :=
  ballDifference μ M.n (z (latticeRoot i j) : ℂ) (M.rootValueAt h ω g) l

omit [MeasurableSpace F] [BorelSpace F] in
lemma ord_power_uniformizer {π : Fˣ} (ho : FML.ord F (π : F) = 1) (e : ℤ) :
    FML.ord F ((π ^ e : Fˣ) : F) = (e : WithTop ℤ) := by
  have hp (k : ℕ) : FML.ord F ((π : F) ^ k) = ((k : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ho, nsmul_one]
    rfl
  rw [Units.val_zpow_eq_zpow_val]
  cases e with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, hp]
  | negSucc k => rw [zpow_negSucc, AddValuation.map_inv, hp]; rfl

include hz

omit [MeasurableSpace F] [BorelSpace F] in
lemma mul_modulus_scalar : (ω) (ofAdd 1) = M.χ M.tC := by
  rw [MonoidHom.mul_apply, latticeModulus_one, mul_one, hz]

lemma truncatedRoot_nU (g : E) (u : upperUnipotent (m+1) F) : ∀ᶠ l in atTop,
    M.truncatedRoot h μ z (M.nU u * g) l = M.truncatedRoot h μ z g l := by
  have he := funext (M.rootValueAt_nU h ω (M.mul_modulus_scalar z hz) g u)
  unfold truncatedRoot
  rw [he]
  exact ballDifference_add_left μ _ _ _ _

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
lemma truncatedRoot_κ (g : E) (k : K) (l : ℤ) :
    M.truncatedRoot h μ z (g * M.κ k) l = M.truncatedRoot h μ z g l := by
  unfold truncatedRoot
  rw [funext (M.rootValueAt_κ h ω (M.mul_modulus_scalar z hz) g k)]

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
lemma truncatedRoot_ζ (g : E) (c : C) (l : ℤ) :
    M.truncatedRoot h μ z (M.ζ c * g) l = (M.χ c : ℂ) * M.truncatedRoot h μ z g l := by
  unfold truncatedRoot
  rw [funext (M.rootValueAt_ζ h ω (M.mul_modulus_scalar z hz) g c), ballDifference_const_mul]

lemma truncatedRoot_diag (g : E) (d : Fin (m+1) → Fˣ) (hd : diagonalUnits d ∈ K) (l : ℤ) :
    M.truncatedRoot h μ z (M.κ ⟨_, hd⟩ * g) l = M.truncatedRoot h μ z g l := by
  have hu : ∀ k, d k ∈ FML.unitGroup F := by
    apply (diagonalUnits_mem_integralSubgroup_iff d).mp
    rwa [integralSubgroup_eq_entrywise] at hd
  have ho : FML.ord F ((d i : F)⁻¹ * (d j : F)) = ((0 : ℤ) : WithTop ℤ) := by
    rw [FML.ord_mul, AddValuation.map_inv, FML.ord_unitGroup F _ (hu i),
      FML.ord_unitGroup F _ (hu j)]
    simp
  unfold truncatedRoot
  rw [funext (M.rootValueAt_diag h ω (M.mul_modulus_scalar z hz) g d hd),
    ballDifference_mul_left μ _ _ _ ho, zpow_zero, one_mul, sub_zero]

lemma truncatedRoot_t (ho : FML.ord F (M.ϖ : F) = 1) (g : E)
    (a : Multiplicative (Fin (m+1) → ℤ)) (l : ℤ) :
    M.truncatedRoot h μ z (M.t a * g) l = ((η) a : ℂ) *
      M.truncatedRoot h μ z g (l - (M.n : ℤ) * (toAdd a j - toAdd a i)) := by
  have hq : q ≠ 0 := by
    have hp : (0 : ℝ) < LocalField.residueCardinality F := IwasawaCartan.residueCardinality_pos
    exact_mod_cast (show LocalField.residueCardinality F ≠ 0 by exact_mod_cast hp.ne')
  unfold truncatedRoot
  rw [funext (M.rootValueAt_t h ω (M.mul_modulus_scalar z hz) g a),
    ballDifference_const_mul, ballDifference_mul_left μ _ _ _ (ord_power_uniformizer ho _),
    MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
    Units.val_mul, latticeModulus_swap M h, ← mul_assoc, ← mul_assoc,
    mul_assoc _ (q ^ _) (q ^ _), ← zpow_add₀ hq,
    show (M.n : ℤ) * (toAdd a i - toAdd a j) + M.n * (toAdd a j - toAdd a i) = 0 by ring,
    zpow_zero, mul_one]

/-- Stabilization at the identity determines the eventual value at every argument. -/
theorem eventually_truncatedRoot (ho : FML.ord F (M.ϖ : F) = 1) (A : ℂ)
    (hA : ∀ᶠ l in atTop, M.truncatedRoot h μ z 1 l = A) (g : E) :
    ∀ᶠ l in atTop, M.truncatedRoot h μ z g l = A * M.sphericalVector η g := by
  have hη := M.mul_modulus_scalar (MonoidHom.comp z (latticeSwap i j)) hz
  have hs := M.isSemiSpherical_sphericalVector η hη
  obtain ⟨u, hu, lam, k, hk, hg⟩ := exists_iwasawa M.hϖ (M.proj g)
  set e := (M.nU ⟨u, hu⟩)⁻¹ * g * (M.κ ⟨k, hk⟩)⁻¹
  have hge : g = M.nU ⟨u, hu⟩ * e * M.κ ⟨k, hk⟩ := by simp [e, mul_assoc]
  have he : M.proj e = torus M.ϖ lam := by
    simp only [e, map_mul, map_inv, M.proj_nU, M.proj_κ, hg]
    group
  suffices hh : ∀ᶠ l in atTop, M.truncatedRoot h μ z e l = A * M.sphericalVector η e by
    filter_upwards [hh, M.truncatedRoot_nU h μ z hz e ⟨u, hu⟩] with l hl hn
    rw [hge, M.truncatedRoot_κ h μ z hz, hn, hl, hs.mul_κ, hs.nU_mul]
  rcases M.dichotomy e lam he with ⟨d, hd, c, hce, hc⟩ | ⟨b, c, k', hbe⟩
  · have kill (x : ℂ) (hx : x = (M.χ c : ℂ) * x) : x = 0 := by
      have hx' : ((M.χ c : ℂ) - 1) * x = 0 := by rw [sub_mul, ← hx, one_mul, sub_self]
      exact (mul_eq_zero.mp hx').resolve_left (fun h => hc (Units.ext (sub_eq_zero.mp h)))
    have hv : M.sphericalVector η e = 0 := by
      apply kill
      rw [← hs.ζ_mul, ← hce, ← map_inv M.κ, hs.mul_κ, hs.diag_mul]
    filter_upwards with l
    rw [hv, mul_zero]
    apply kill
    rw [← M.truncatedRoot_ζ h μ z hz, ← hce, ← map_inv M.κ, M.truncatedRoot_κ h μ z hz,
      M.truncatedRoot_diag h μ z hz]
  · obtain ⟨L, hL⟩ := eventually_atTop.1 hA
    filter_upwards [eventually_ge_atTop (L + M.n * (toAdd b j - toAdd b i))] with l hl
    have hv : M.sphericalVector η 1 = 1 := by
      simpa using M.sphericalVector_apply η hη 1 1 1 1
    rw [hbe, M.truncatedRoot_κ h μ z hz, hs.mul_κ, M.truncatedRoot_t h μ z hz ho,
      M.sphericalVector_t_mul η hη, ← mul_one (M.ζ c), M.truncatedRoot_ζ h μ z hz,
      hs.ζ_mul, hv, hL _ (by omega)]
    ring

end Langlands.KazhdanPatterson.CoverSphericalModel
