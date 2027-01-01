import Langlands.HarmonicAnalysis.Distribution.PrincipalDistributionDescent
import Langlands.HarmonicAnalysis.Distribution.PrincipalProductAveraging
import Langlands.HarmonicAnalysis.Distribution.Subspace
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.HarmonicAnalysis.UnitConjugation.ClopenDensityGluing

/-! # Covariant distributions on principal products -/

noncomputable section
open MeasureTheory Function Filter Topology
open scoped Pointwise
namespace Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
open HarmonicAnalysis HarmonicAnalysis.Distribution Hecke.TestFunction

variable {G H X Y : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  [LocallyCompactSpace G] [LocallyCompactSpace H] [TotallyDisconnectedSpace G]
  [TotallyDisconnectedSpace H] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]

set_option linter.unusedSectionVars false

namespace Principal

variable (j : H →* G) (β : H → Y ≃ₜ Y)

def right (h : H) := (Homeomorph.mulRight (j h)).prodCongr (β h⁻¹)

def left (Y : Type) [TopologicalSpace Y] (g : G) :=
  (Homeomorph.mulLeft g).prodCongr (Homeomorph.refl Y)

variable (hj : IsClosedEmbedding j) (hβ : Continuous (fun p : H × Y => β p.1 p.2))

private def cross (a b : SchwartzBruhat (G × Y)) (hj : IsClosedEmbedding j)
    (hβ : Continuous (fun p : H × Y => β p.1 p.2)) : SchwartzBruhat ((G × Y) × H) :=
  ⟨fun p => a p.1 * b (right j β p.2 p.1), by
    constructor
    · exact (a.locallyConstant.comp_continuous continuous_fst).mul
        (b.locallyConstant.comp_continuous ((continuous_fst.fst.mul (hj.continuous.comp continuous_snd)).prodMk
          (hβ.comp (continuous_snd.inv.prodMk continuous_fst.snd))))
    · let A := support (a : G × Y → ℂ)
      let B := support (b : G × Y → ℂ)
      have hA : IsCompact A := isCompact_support a
      have hB : IsCompact B := isCompact_support b
      apply HasCompactSupport.intro (hA.prod (hj.isCompact_preimage
        ((hA.image continuous_fst).inv.mul (hB.image continuous_fst))))
      rintro ⟨z, h⟩ hn
      by_cases ha : a z = 0
      · exact mul_eq_zero_of_left ha _
      by_cases hb : b (right j β h z) = 0
      · exact mul_eq_zero_of_right _ hb
      exact (hn ⟨ha, z.1⁻¹, Set.inv_mem_inv.mpr ⟨z, ha, rfl⟩, z.1 * j h,
        ⟨right j β h z, hb, rfl⟩, inv_mul_cancel_left _ _⟩).elim⟩

variable (π : G × Y → X) (μH : Measure H) [μH.IsHaarMeasure] [μH.IsInvInvariant]
  (P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X)
  (hP : ∀ a (g : G) (y : Y), P a (π (g, y)) = ∫ h, a (g * j h, β h⁻¹ y) ∂μH)

include hP in
private lemma cross_apply (a b : SchwartzBruhat (G × Y)) (z : G × Y) :
    partialApplySnd (ofMeasure μH) (cross j β a b hj hβ) z = a z * P b (π z) := by
  rcases z with ⟨g,y⟩
  rw [partialApplySnd_apply, ofMeasure_apply, hP, ← integral_const_mul]
  rfl

include hj hβ hP in
lemma vanish [LocallyCompactSpace X] [TotallyDisconnectedSpace X] (hmul : ∀ a b y, β (a * b) y = β a (β b y)) (hone : ∀ y, β 1 y = y)
    (hπ : Continuous π) (hsur : Surjective P)
    (L : Distribution (G × Y)) (hL : ∀ h a, L (pullback (right j β h) a) = L a)
    (Z : Set X) (hZ : L ∈ supportedOn (π ⁻¹' Z)) :
    ∀ a, (∀ x ∈ Z, P a x = 0) → L a = 0 := by
  intro a ha
  choose U hUc hU hx _ using fun x : X => exists_compact_clopen (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  obtain ⟨s, hsub⟩ := ((isCompact_support a).image hπ).elim_finite_subcover U
    (fun i => (hU i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  obtain ⟨b, hb⟩ := hsur (characteristic (isClopen_biUnion_finset fun i (_ : i ∈ s) => hU i)
    (s.finite_toSet.isCompact_biUnion fun i _ => hUc i))
  let k := cross j β a b hj hβ
  let l := cross j β b a hj hβ
  have he : partialApplySnd (ofMeasure μH) k = a := by
    ext z
    rw [cross_apply j β hj hβ π μH P hP, hb, characteristic_apply]
    by_cases hz : a z = 0
    · rw [hz, zero_mul]
    rw [Set.indicator_of_mem (hsub ⟨z, hz, rfl⟩), mul_one]
  have hz : L (partialApplySnd (ofMeasure μH) l) = 0 := by
    apply hZ
    intro z hz
    rw [cross_apply j β hj hβ π μH P hP, ha _ hz, mul_zero]
  have hs (h : H) : partialApplyFst L k h⁻¹ = partialApplyFst L l h := by
    rw [partialApplyFst_apply, partialApplyFst_apply, ← hL h]
    congr 1
    ext ⟨g,y⟩
    change a (g * j h, β h⁻¹ y) * b (g * j h * j h⁻¹, β h⁻¹⁻¹ (β h⁻¹ y)) =
      b (g,y) * a (g * j h, β h⁻¹ y)
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, inv_inv, ← hmul,
      mul_inv_cancel, hone, mul_comm]
  rw [← he, ← tensor_apply, (TensorProductProof.fubini _ _ L (ofMeasure μH) k).2,
    ofMeasure_apply, ← integral_inv_eq_self]
  rw [← tensor_apply, (TensorProductProof.fubini _ _ L (ofMeasure μH) l).2, ofMeasure_apply] at hz
  simpa only [hs] using hz

variable (χ : G →* ℂˣ) (hc : IsLocallyConstant (fun g => (χ g : ℂ)))
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  [μH.IsMulRightInvariant] (α : G → X ≃ₜ X)
  (hs : Surjective π) (hl : ∀ k g y, π (k * g, y) = α k (π (g, y)))

def weight (Y : Type) [TopologicalSpace Y] (hc : IsLocallyConstant (fun g => (χ g : ℂ))) :=
  multiplyTest (X := G × Y) ⟨fun z => χ z.1, hc.comp_continuous continuous_fst⟩

def unweight (Y : Type) [TopologicalSpace Y] (hc : IsLocallyConstant (fun g => (χ g : ℂ))) :=
  multiplyTest (X := G × Y) ⟨fun z => χ z.1⁻¹, hc.comp_continuous continuous_fst.inv⟩

def average (Y : Type) [TopologicalSpace Y] [T2Space Y]
    (hc : IsLocallyConstant (fun g => (χ g : ℂ))) :=
  (partialApplyFst (Y := Y) (ofMeasure μG)).comp (unweight χ Y hc)

lemma average_apply (a : SchwartzBruhat (G × Y)) (y : Y) :
    average χ μG Y hc a y = ∫ g, (χ g⁻¹ : ℂ) * a (g, y) ∂μG := rfl

include hl hP hs in
lemma left_P (k : G) (a : SchwartzBruhat (G × Y)) :
    P (pullback (left Y k) a) = pullback (α k) (P a) := by
  ext x
  obtain ⟨⟨g,y⟩,rfl⟩ := hs x
  rw [hP, pullback_apply, ← hl, hP]
  congr 1
  funext h
  change a (k * (g * j h), β h⁻¹ y) = a (k * g * j h, β h⁻¹ y)
  rw [mul_assoc]

include hP hs in
lemma right_P (hmul : ∀ a b y, β (a * b) y = β a (β b y)) (h : H)
    (a : SchwartzBruhat (G × Y)) : P (pullback (right j β h) a) = P a := by
  ext x
  obtain ⟨⟨g,y⟩,rfl⟩ := hs x
  rw [hP, hP, ← integral_mul_right_eq_self (fun t => a (g * j t, β t⁻¹ y)) h]
  congr 1
  funext t
  change a (g * j t * j h, β h⁻¹ (β t⁻¹ y)) = a (g * j (t * h), β (t * h)⁻¹ y)
  rw [map_mul, ← mul_assoc, mul_inv_rev, hmul]

lemma left_average (k : G) (a : SchwartzBruhat (G × Y)) :
    average χ μG Y hc (pullback (left Y k) a) = (χ k : ℂ) • average χ μG Y hc a := by
  ext y
  change _ = (χ k : ℂ) * average χ μG Y hc a y
  rw [average_apply, average_apply, ← integral_const_mul,
    ← integral_mul_left_eq_self (fun g => (χ k : ℂ) * ((χ g⁻¹ : ℂ) * a (g,y))) k]
  congr 1
  funext g
  change _ * a (k * g,y) = _
  rw [mul_inv_rev, map_mul, Units.val_mul, ← mul_assoc, mul_left_comm (χ k : ℂ),
    ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]

lemma right_average (h : H) (a : SchwartzBruhat (G × Y)) :
    average χ μG Y hc (pullback (right j β h) a) =
      (χ (j h) : ℂ) • pullback (β h⁻¹) (average χ μG Y hc a) := by
  ext y
  change _ = (χ (j h) : ℂ) * average χ μG Y hc a (β h⁻¹ y)
  rw [average_apply, average_apply, ← integral_const_mul,
    ← integral_mul_right_eq_self (fun g => (χ (j h) : ℂ) * ((χ g⁻¹ : ℂ) * a (g, β h⁻¹ y))) (j h)]
  congr 1
  funext g
  change _ * a (g * j h, β h⁻¹ y) = _
  rw [mul_inv_rev, map_mul, Units.val_mul, ← mul_assoc, ← mul_assoc,
    ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]

include hl hP hs in
lemma descend (hmul : ∀ a b y, β (a * b) y = β a (β b y))
    (D : Distribution X) (hD : ∀ k f, D (pullback (α k) f) = (χ k : ℂ) * D f) :
    ∃ R : Distribution Y, (∀ h f, R (pullback (β h) f) = (χ (j h) : ℂ) * R f) ∧
      ∀ a, D (P a) = R (average χ μG Y hc a) := by
  let L := (D.comp P).comp (weight χ Y hc)
  have hL : IsLeftInvariantInFirstFactor L := by
    intro k
    ext a
    have hw : weight χ Y hc (pullback (left Y k) a) =
        (χ k⁻¹ : ℂ) • pullback (left Y k) (weight χ Y hc a) := by
      ext ⟨g,y⟩
      change (χ g : ℂ) * a (k * g,y) = (χ k⁻¹ : ℂ) * ((χ (k * g) : ℂ) * a (k * g,y))
      rw [← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]
    change D (P (weight χ Y hc (pullback (left Y k) a))) = D (P (weight χ Y hc a))
    rw [hw, map_smul, map_smul, smul_eq_mul, left_P j β π μH P hP α hs hl, hD,
      ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
  obtain ⟨R, hR, -⟩ := haarTensorFactorization μG L hL
  have he (a) : D (P a) = R (average χ μG Y hc a) := by
    have hw : weight χ Y hc (unweight χ Y hc a) = a := by
      ext ⟨g,y⟩
      change (χ g : ℂ) * ((χ g⁻¹ : ℂ) * a (g,y)) = _
      rw [← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]
    calc
      _ = L (unweight χ Y hc a) := by simp only [L, LinearMap.comp_apply, hw]
      _ = _ := by rw [hR, (TensorProductProof.fubini _ _ _ R _).2]; rfl
  refine ⟨R, ?_, he⟩
  intro h f
  obtain ⟨U, hUc, hU, h1, _⟩ := exists_compact_clopen (univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let u := characteristic hU hUc
  have hu : ofMeasure μG u ≠ 0 := RenardHaar.ofMeasure_characteristic_ne_zero μG hU hUc ⟨1,h1⟩
  let a := weight χ Y hc (SchwartzBruhat.tensor ((ofMeasure μG u)⁻¹ • u) f)
  have hw : unweight χ Y hc a = SchwartzBruhat.tensor ((ofMeasure μG u)⁻¹ • u) f := by
    ext ⟨g,y⟩
    change (χ g⁻¹ : ℂ) * ((χ g : ℂ) * SchwartzBruhat.tensor ((ofMeasure μG u)⁻¹ • u) f (g,y)) = _
    rw [← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]
  have ha : average χ μG Y hc a = f := by
    unfold average
    rw [LinearMap.comp_apply, hw, partialApplyFst_tensor, map_smul, smul_eq_mul, inv_mul_cancel₀ hu, one_smul]
  have e := he (pullback (right j β h⁻¹) a)
  rw [right_P j β π μH P hP hs hmul, he, right_average, ha, inv_inv, map_smul, smul_eq_mul] at e
  rw [e, ← mul_assoc, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel,
    map_one, map_one, Units.val_one, one_mul]

include hj hβ hl hP hs in
lemma ascend [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (hmul : ∀ a b y, β (a * b) y = β a (β b y)) (hone : ∀ y, β 1 y = y)
    (hπ : Continuous π) (hsur : Surjective P)
    (S : Distribution Y) (hS : ∀ h f, S (pullback (β h) f) = (χ (j h) : ℂ) * S f)
    (Z : Set X) (W : Set Y) (hw : S ∈ supportedOn W) (hz : ∀ g y, y ∈ W → π (g, y) ∈ Z) :
    ∃ D ∈ supportedOn Z, (∀ k f, D (pullback (α k) f) = (χ k : ℂ) * D f) ∧
      ∀ a, D (P a) = S (average χ μG Y hc a) := by
  let L := S.comp (average χ μG Y hc)
  have hL (h a) : L (pullback (right j β h) a) = L a := by
    unfold L
    rw [LinearMap.comp_apply, LinearMap.comp_apply, right_average, map_smul, smul_eq_mul,
      hS, ← mul_assoc, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
      map_one, Units.val_one, one_mul]
  have hZ : L ∈ supportedOn (π ⁻¹' Z) := by
    intro a ha
    apply hw
    intro y hy
    rw [average_apply]
    have hz' (g : G) : a (g, y) = 0 := ha _ (hz g y hy)
    simp only [hz', mul_zero, integral_zero]
  have hv := vanish j β hj hβ π μH P hP hmul hone hπ hsur L hL Z hZ
  obtain ⟨r, hr⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have hr' (f) : P (r f) = f := LinearMap.congr_fun hr f
  let D := L.comp r
  have he (a) : D (P a) = S (average χ μG Y hc a) := by
    have h := hv (r (P a) - a) (by intro x _; rw [map_sub, hr', sub_self]; rfl)
    rw [map_sub, sub_eq_zero] at h
    exact h
  refine ⟨D, ?_, ?_, he⟩
  · intro f hf
    exact hv (r f) (by rwa [hr'])
  · intro k f
    obtain ⟨a,rfl⟩ := hsur f
    rw [← left_P j β π μH P hP α hs hl, he, he, left_average, map_smul, smul_eq_mul]

end Principal

section Slice
open SchwartzBruhat Principal
variable [MulAction G X] [ContinuousSMul G X] [MulAction H Y] [ContinuousSMul H Y]

/-- Character covariance for the pullback convention. -/
def Cov (χ : G →* ℂˣ) (D : Distribution X) : Prop :=
  ∀ g f, D (pullback (Homeomorph.smul g) f) = (χ g : ℂ) * D f

/-- Common kernel of covariant forms on individual regular orbits. -/
def Kernel (χ : G →* ℂˣ) (reg : X → Prop) (f : SchwartzBruhat X) : Prop :=
  ∀ x, reg x → ∀ D ∈ supportedOn (MulAction.orbit G x), Cov χ D → D f = 0

def Stable (G : Type) [Group G] [MulAction G X] (U : Set X) : Prop :=
  ∀ (g : G) (x : X), x ∈ U → g • x ∈ U

variable {U : Set X} (hu : Stable G U)

def subAction (hu : Stable G U) (g : G) : U ≃ₜ U where
  toFun x := ⟨g • x.val, hu g _ x.property⟩
  invFun x := ⟨g⁻¹ • x.val, hu g⁻¹ _ x.property⟩
  left_inv _ := Subtype.ext (inv_smul_smul _ _)
  right_inv _ := Subtype.ext (smul_inv_smul _ _)
  continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

include hu in
lemma stable_iff (g : G) (x : X) : g • x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa only [inv_smul_smul] using hu g⁻¹ _ h, hu g x⟩

include hu in
lemma cov_restrict {χ : G →* ℂˣ} {D : Distribution X} (hD : Cov χ D) (ho : IsOpen U)
    (g : G) (f : SchwartzBruhat U) :
    D (extendZero ho (pullback (subAction hu g) f)) = (χ g : ℂ) * D (extendZero ho f) := by
  rw [← hD g]
  congr 1
  ext x
  rw [pullback_apply, Homeomorph.smul_apply]
  by_cases hx : x ∈ U
  · rw [extendZero_apply_of_mem _ _ hx, extendZero_apply_of_mem _ _ (hu g x hx)]
    rfl
  · rw [extendZero_apply_of_not_mem _ _ hx,
      extendZero_apply_of_not_mem _ _ (mt (stable_iff hu g x).mp hx)]

lemma cov_extend {χ : G →* ℂˣ} (hu : Stable G U) {D : Distribution U}
    (hD : ∀ g f, D (pullback (subAction hu g) f) = (χ g : ℂ) * D f) (hc : IsClosed U) :
    Cov χ (D.comp (restrictClosed hc)) := fun g f => hD g (restrictClosed hc f)

lemma extend_restrict (hU : IsClopen U) (f : SchwartzBruhat X)
    (hf : support (f : X → ℂ) ⊆ U) : extendZero hU.2 (restrictClosed hU.1 f) = f := by
  ext x
  by_cases hx : x ∈ U
  · rw [extendZero_apply_of_mem _ _ hx]; rfl
  · rw [extendZero_apply_of_not_mem _ _ hx, notMem_support.mp (mt (@hf x) hx)]

lemma restrict_extend (hU : IsClopen U) (f : SchwartzBruhat U) :
    restrictClosed hU.1 (extendZero hU.2 f) = f := by
  ext x
  exact extendZero_apply_subtype hU.2 f x

/-- Transfer of the orbit criterion for density on an invariant clopen slice. -/
lemma slice [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (j : H →* G) (hj : IsClosedEmbedding j)
    (i : Y → X) (hi : Injective i) (hic : Continuous i) (he : ∀ h y, i (h • y) = j h • i y)
    (U : Set Y) (hU : IsClopen U) (hu : Stable H U)
    (Ω : Set X) (hΩ : IsClopen Ω) (hw : Stable G Ω)
    (hr : Set.range (fun p : G × U => p.1 • i p.2.val) = Ω)
    (ho : IsOpenMap (fun p : G × U => p.1 • i p.2.val))
    (ht : ∀ (g : G) (u v : U), g • i u.val = i v.val → ∃ h, j h = g)
    (χ : G →* ℂˣ) (hc : IsLocallyConstant (fun g => (χ g : ℂ)))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.IsInvInvariant]
    (reg : X → Prop) (reg' : Y → Prop) (hreg : ∀ y ∈ U, reg' y → reg (i y))
    (hd : ∀ b, Kernel (χ.comp j) reg' b → ∀ S, Cov (χ.comp j) S → S b = 0)
    (f : SchwartzBruhat X) (hf : Kernel χ reg f) (hsupp : support (f : X → ℂ) ⊆ Ω)
    (D : Distribution X) (hD : Cov χ D) : D f = 0 := by
  have := hU.1.locallyCompactSpace
  have := hΩ.1.locallyCompactSpace
  let β := subAction hu
  let α := subAction hw
  have hβ : Continuous (fun p : H × U => β p.1 p.2) :=
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hone (y) : β 1 y = y := Subtype.ext (one_smul H y.val)
  have hmul (a b y) : β (a * b) y = β a (β b y) := Subtype.ext (mul_smul a b y.val)
  have hp (p : G × U) : p.1 • i p.2.val ∈ Ω := hr ▸ Set.mem_range_self (f := fun p : G × U => p.1 • i p.2.val) p
  let π (p : G × U) : Ω := ⟨_, hp p⟩
  have hπ : Continuous π := (continuous_fst.smul (hic.comp
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hs : Surjective π := by
    intro x
    obtain ⟨p,heq⟩ := show x.val ∈ Set.range (fun p : G × U => p.1 • i p.2.val) by rw [hr]; exact x.property
    exact ⟨p, Subtype.ext heq⟩
  have hl (k g y) : π (k * g, y) = α k (π (g, y)) := Subtype.ext (mul_smul k g (i y.val))
  have fib (p q) : π p = π q ↔ ∃ h : H, q = (p.1 * j h, β h⁻¹ p.2) := by
    rcases p with ⟨g,u⟩
    rcases q with ⟨k,v⟩
    constructor
    · intro eq
      have e : g • i u.val = k • i v.val := congrArg Subtype.val eq
      obtain ⟨h,hh⟩ := ht (g⁻¹ * k) v u (by rw [mul_smul, ← e, inv_smul_smul])
      refine ⟨h,Prod.ext (by dsimp; rw [hh, mul_inv_cancel_left]) (Subtype.ext (hi ?_))⟩
      change i v.val = i (h⁻¹ • u.val)
      rw [he, map_inv, hh, mul_inv_rev, inv_inv, mul_smul, e, inv_smul_smul]
    · rintro ⟨h, eq⟩
      cases eq
      apply Subtype.ext
      change g • i u.val = (g * j h) • i (h⁻¹ • u.val)
      rw [he, map_inv, mul_smul, smul_inv_smul]
  obtain ⟨P, hsur, hP⟩ := exists_principalProductAveraging j hj β hβ hone hmul π hπ
    (ho.subtype_mk hp) hs fib μH
  obtain ⟨a, ha⟩ := hsur (restrictClosed hΩ.1 f)
  obtain ⟨R, hR, eR⟩ := descend j β π μH P hP χ hc μG α hs hl hmul
    (D.comp (extendZero hΩ.2)) (cov_restrict hw hD hΩ.2)
  let b := average χ μG U hc a
  have hk : Kernel (χ.comp j) reg' (extendZero hU.2 b) := by
    intro y hy S hS hcov
    by_cases hyu : y ∈ U
    · let W := (Subtype.val : U → Y) ⁻¹' MulAction.orbit H y
      let Z := (Subtype.val : Ω → X) ⁻¹' MulAction.orbit G (i y)
      have hw' : S.comp (extendZero hU.2) ∈ supportedOn W := by
        intro t ht'
        apply hS
        intro z hz
        by_cases hz' : z ∈ U
        · rw [extendZero_apply_of_mem _ _ hz']
          exact ht' _ hz
        · exact extendZero_apply_of_not_mem _ _ hz'
      have hz' (g : G) (u : U) (hu' : u ∈ W) : π (g,u) ∈ Z := by
        obtain ⟨h,hh⟩ := MulAction.mem_orbit_iff.mp (show u.val ∈ MulAction.orbit H y from hu')
        exact MulAction.mem_orbit_iff.mpr ⟨g * j h, show (g * j h) • i y = g • i u.val by
          rw [mul_smul, ← he, hh]⟩
      obtain ⟨T,hT,hTc,eT⟩ := ascend j β hj hβ π μH P hP χ hc μG α hs hl hmul hone
        hπ hsur (S.comp (extendZero hU.2)) (cov_restrict hu hcov hU.2) Z W hw' hz'
      have hT' : T.comp (restrictClosed hΩ.1) ∈ supportedOn (MulAction.orbit G (i y)) :=
        fun t ht' => hT _ fun u hu' => ht' u.val hu'
      change (S.comp (extendZero hU.2)) (average χ μG U hc a) = 0
      rw [← eT, ha]
      exact hf _ (hreg y hyu hy) _ hT' (cov_extend hw hTc hΩ.1)
    · apply hS
      intro z hz
      obtain ⟨h,rfl⟩ := MulAction.mem_orbit_iff.mp hz
      exact extendZero_apply_of_not_mem _ _ (mt (stable_iff hu h y).mp hyu)
  have e := hd _ hk _ (cov_extend hu hR hU.1)
  rw [LinearMap.comp_apply, restrict_extend hU] at e
  have z := eR a
  rw [ha, LinearMap.comp_apply, extend_restrict hΩ f hsupp] at z
  exact z.trans e

open Whittaker.BruhatCompatibleSupport

lemma Kernel.cut {χ : G →* ℂˣ} {reg : X → Prop} {f : SchwartzBruhat X} (hf : Kernel χ reg f)
    (hU : IsClopen U) (hu : Stable G U) : Kernel χ reg (clopenCutoff hU f) := by
  intro x hx D hD hcov
  by_cases hx' : x ∈ U
  · have he : D (clopenCutoff hU f - f) = 0 := by
      apply hD
      intro y hy
      obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
      exact sub_eq_zero.mpr (clopenCutoff_apply_of_mem hU f (hu g x hx'))
    rwa [map_sub, hf x hx D hD hcov, sub_zero] at he
  · apply hD
    intro y hy
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hy
    exact clopenCutoff_apply_of_notMem hU f (mt (stable_iff hu g x).mp hx')

lemma glue {χ : G →* ℂˣ} {reg : X → Prop} {f : SchwartzBruhat X} (hf : Kernel χ reg f)
    (D : Distribution X)
    (hloc : ∀ x ∈ support (f : X → ℂ), ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ Stable G V ∧
      ∀ b, Kernel χ reg b → support (b : X → ℂ) ⊆ V → D b = 0) : D f = 0 := by
  apply UnitConjugation.clopenDensityGluing_of_cutoffs (Kernel χ reg) f D hf
  intro x hx
  obtain ⟨V,hV,hxV,hv,hd⟩ := hloc x hx
  exact ⟨V,hV,hxV,fun _ h => ⟨h.cut hV hv,h.cut hV.compl (fun g y => (stable_iff hv g y).not.mpr)⟩,
    fun b hb' hb => hd b hb hb'⟩

end Slice

section Product
open SchwartzBruhat Whittaker.BruhatCompatibleSupport
variable {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [MulAction G X] [ContinuousSMul G X] [MulAction G Y] [ContinuousSMul G Y]
  (e : Z × Y ≃ₜ X) (he : ∀ (g : G) z (y : Y), g • e (z,y) = e (z,g • y))
  {χ : G →* ℂˣ} {reg : X → Prop} {reg' : Y → Prop}
  (hr : ∀ z y, reg (e (z,y)) ↔ reg' y)

def fiber (z : Z) : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y where
  toFun f := sliceSnd (pullback e f) z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def along (a : SchwartzBruhat Z) : SchwartzBruhat Y →ₗ[ℂ] SchwartzBruhat X :=
  (pullback e.symm).comp (SchwartzBruhat.tensorBilinear a)

lemma along_apply (a : SchwartzBruhat Z) (b : SchwartzBruhat Y) (z : Z) (y : Y) :
    along e a b (e (z,y)) = a z * b y := by
  change a (e.symm (e (z,y))).1 * b (e.symm (e (z,y))).2 = _
  rw [Homeomorph.symm_apply_apply]

include he in
lemma Cov.fiber {S : Distribution Y} (hS : Cov χ S) (z : Z) : Cov χ (S.comp (AdjointDescent.fiber e z)) := by
  intro g f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hS g]
  congr 1
  ext y
  exact congrArg f (he g z y)

include he in
lemma Cov.along {D : Distribution X} (hD : Cov χ D) (a : SchwartzBruhat Z) :
    Cov χ (D.comp (AdjointDescent.along e a)) := by
  intro g f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hD g]
  congr 1
  ext x
  obtain ⟨⟨z,y⟩,rfl⟩ := e.surjective x
  rw [along_apply, pullback_apply, pullback_apply, Homeomorph.smul_apply, Homeomorph.smul_apply, he, along_apply]

include he hr in
lemma Kernel.fiber {f : SchwartzBruhat X} (hf : Kernel χ reg f) (z : Z) :
    Kernel χ reg' (fiber e z f) := by
  intro y hy S hS hc
  apply hf _ ((hr z y).mpr hy) (S.comp (AdjointDescent.fiber e z)) _ (hc.fiber e he z)
  intro t ht
  apply hS
  intro u hu
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hu
  exact ht _ (MulAction.mem_orbit_iff.mpr ⟨g,he g z y⟩)

include he hr in
lemma Kernel.along {f : SchwartzBruhat Y} (hf : Kernel χ reg' f) (a : SchwartzBruhat Z) :
    Kernel χ reg (along e a f) := by
  intro x hx D hD hc
  obtain ⟨⟨z,y⟩,rfl⟩ := e.surjective x
  apply hf y ((hr z y).mp hx) (D.comp (AdjointDescent.along e a)) _ (hc.along e he a)
  intro t ht
  apply hD
  intro u hu
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hu
  rw [he, along_apply, ht _ (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩), mul_zero]

include he hr in
lemma product_density (hd : ∀ b, Kernel χ reg' b → ∀ S, Cov χ S → S b = 0)
    (f : SchwartzBruhat X) (hf : Kernel χ reg f) (D : Distribution X) (hD : Cov χ D) :
    D f = 0 := by
  let F : Z → Y → ℂ := fun z y => f (e (z,y))
  have hF : IsLocallyConstant F := isLocallyConstant_curry (pullback e f)
  let p : X → Z := Prod.fst ∘ e.symm
  have hp : Continuous p := continuous_fst.comp e.symm.continuous
  have pe (z : Z) (y : Y) : p (e (z,y)) = z := by simp [p]
  let P (b : SchwartzBruhat X) := ∀ z : Z, ∃ c : ℂ, ∀ y : Y, b (e (z,y)) = c * F z y
  have hinit : P f := fun _ => ⟨1,fun _ => (one_mul _).symm⟩
  have hcut (V : Set Z) (hv : IsClopen V) (b) (hb : P b) :
      P (clopenCutoff (hv.preimage hp) b) := by
    intro z
    by_cases hz : z ∈ V
    · obtain ⟨c,hc⟩ := hb z
      refine ⟨c,fun y => ?_⟩
      rw [clopenCutoff_apply_of_mem _ _ (show e (z,y) ∈ p ⁻¹' V by simpa [pe] using hz), hc]
    · refine ⟨0,fun y => ?_⟩
      rw [clopenCutoff_apply_of_notMem _ _ (show e (z,y) ∉ p ⁻¹' V by simpa [pe] using hz), zero_mul]
  apply UnitConjugation.clopenDensityGluing_of_cutoffs P f D hinit
  intro x hx
  obtain ⟨⟨z,y⟩,rfl⟩ := e.surjective x
  let V := {u | F u = F z}
  have hv : IsClopen V := hF.isClopen_fiber _
  refine ⟨p ⁻¹' V, hv.preimage hp, show p (e (z,y)) ∈ V by rw [pe]; exact rfl,
    fun b hb => ⟨hcut V hv b hb, hcut Vᶜ hv.compl b hb⟩, ?_⟩
  intro b hb hb'
  let a := (F z y)⁻¹ • sliceFst (pullback e b) y
  have hy : F z y ≠ 0 := hx
  have eq : b = along e a (fiber e z f) := by
    ext x
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    rw [along_apply]
    change b (e (u,v)) = ((F z y)⁻¹ * b (e (u,y))) * F z v
    by_cases hu : u ∈ V
    · obtain ⟨c,hc⟩ := hb' u
      rw [hc, hc, show F u = F z from hu, mul_left_comm, inv_mul_cancel₀ hy, mul_one]
    · have hz (w : Y) : b (e (u,w)) = 0 := notMem_support.mp (mt (@hb _) (by
        change p (e (u,w)) ∉ V
        rwa [pe]))
      rw [hz, hz, mul_zero, zero_mul]
  rw [eq]
  exact hd _ (hf.fiber e he hr z) _ (hD.along e he a)

end Product
end Langlands.Stabilization.Local.WeightedPadic.AdjointDescent
