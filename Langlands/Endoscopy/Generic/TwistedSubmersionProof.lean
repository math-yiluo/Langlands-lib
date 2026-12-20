import Langlands.Endoscopy.Generic.TwistedSubmersion
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

/-! # Constructing the pushforward on compact open pieces -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction
open HarmonicAnalysis.Distribution

universe g h

namespace TwistedSubmersion

variable {X Y H : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {α : Measure X} [IsFiniteMeasureOnCompacts α] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {ν : Measure H} [ν.IsHaarMeasure] {D : Set X} {p : X → Y} {a : X → H → X} {δ : ℝ}

private def domain (α : Measure X) [IsFiniteMeasureOnCompacts α]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (ν : Measure H)
    (D : Set X) (p : X → Y) (a : X → H → X) (δ : ℝ) : Submodule ℂ (SchwartzBruhat X) where
  carrier := {f | (∀ x ∈ D, Integrable (fun h => f (a x h)) ν) ∧
    ∃ q : SchwartzBruhat Y, (∀ y, y ∉ p '' D → q y = 0) ∧
      (∀ x ∈ D, q (p x) = (δ : ℂ)⁻¹ * ∫ h, f (a x h) ∂ν) ∧ ofMeasure μ q = ofMeasure α f}
  zero_mem' := by
    refine ⟨fun _ _ => integrable_zero _ _ _, 0, fun _ _ => rfl, ?_, by simp⟩
    intro x _
    simp
  add_mem' := by
    rintro f g ⟨hfint, q, hq, hq', hq''⟩ ⟨ig, r, hr, hr', hr''⟩
    refine ⟨fun x hx => (hfint x hx).add (ig x hx), q + r, ?_, ?_, ?_⟩
    · intro y hy
      change q y + r y = 0
      rw [hq y hy, hr y hy, add_zero]
    · intro x hx
      change q (p x) + r (p x) = _ * ∫ h, f (a x h) + g (a x h) ∂ν
      rw [hq' x hx, hr' x hx, integral_add (hfint x hx) (ig x hx), mul_add]
    · rw [map_add, map_add, hq'', hr'']
  smul_mem' := by
    rintro c f ⟨hfint, q, hq, hq', hq''⟩
    refine ⟨fun x hx => (hfint x hx).const_mul c, c • q, ?_, ?_, ?_⟩
    · intro y hy
      change c * q y = 0
      rw [hq y hy, mul_zero]
    · intro x hx
      change c * q (p x) = _ * ∫ h, c * f (a x h) ∂ν
      rw [hq' x hx, integral_const_mul, mul_left_comm]
    · rw [map_smul, map_smul, hq'']

variable [T2Space Y]

private theorem piece (hp : Continuous p) (hd : 0 < δ)
    (ha : ∀ x h j, a x (h * j) = a (a x h) j) (hinv : ∀ x h, p (a x h) = p x)
    (hf : ∀ x ∈ D, ∀ y ∈ D, p x = p y → ∃ j, a x j = y)
    {W : Set X} (hw : IsClopen W) (hc : IsCompact W) (hs : W ⊆ D) (ho : IsOpen (p '' W))
    (J : OpenSubgroup H) (hj : IsCompact (J : Set H))
    (he : ∀ x ∈ W, ∀ j, a x j ∈ W ↔ j ∈ J)
    (hv : ν.real (J : Set H) * μ.real (p '' W) = δ * α.real W) :
    characteristic hw hc ∈ domain α μ ν D p a δ := by
  let w := characteristic hw hc
  let q := characteristic (show IsClopen (p '' W) from ⟨(hc.image hp).isClosed, ho⟩) (hc.image hp)
  have hval (x : X) (hx : x ∈ D) : Integrable (fun h => w (a x h)) ν ∧
      (∫ h, w (a x h) ∂ν) = (ν.real (J : Set H) : ℂ) * q (p x) := by
    by_cases h : p x ∈ p '' W
    · obtain ⟨y, hy, hxy⟩ := h
      obtain ⟨j, rfl⟩ := hf y (hs hy) x hx hxy
      have hh : (fun k => w (a (a y j) k)) = fun k =>
          (J : Set H).indicator (fun _ => (1 : ℂ)) (j * k) := by
        funext k
        rw [← ha]
        by_cases hm : j * k ∈ J
        · rw [Set.indicator_of_mem (show j * k ∈ (J : Set H) from hm)]
          exact Set.indicator_of_mem ((he y hy _).mpr hm) _
        · rw [Set.indicator_of_notMem (show j * k ∉ (J : Set H) from hm)]
          exact Set.indicator_of_notMem (mt (he y hy _).mp hm) _
      rw [hh, integral_mul_left_eq_self ((J : Set H).indicator (fun _ => (1 : ℂ))) j,
        integral_indicator_const _ J.isOpen.measurableSet, Complex.real_smul]
      refine ⟨?_, ?_⟩
      · have hi : Integrable ((J : Set H).indicator (fun _ => (1 : ℂ))) ν :=
          (integrable_indicator_iff J.isOpen.measurableSet).mpr (integrableOn_const hj.measure_lt_top.ne)
        exact ((measurePreserving_mul_left ν j).integrable_comp hi.aestronglyMeasurable).mpr hi
      · rw [hinv]
        simp only [q, characteristic_apply, Set.indicator_of_mem (show p y ∈ p '' W from ⟨y, hy, rfl⟩)]
    · have hh : (fun k => w (a x k)) = fun _ => (0 : ℂ) := by
        funext k
        exact Set.indicator_of_notMem (fun hw' => h ⟨_, hw', hinv x k⟩) _
      rw [hh]
      simp [q, characteristic_apply, h]
  refine ⟨fun x hx => (hval x hx).1, ((δ : ℂ)⁻¹ * (ν.real (J : Set H) : ℂ)) • q, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : y ∉ p '' W := fun h => hy (Set.image_mono hs h)
    simp [q, characteristic_apply, hy']
  · intro x hx
    change (_ * _) * q (p x) = _ * ∫ h, w (a x h) ∂ν
    rw [(hval x hx).2, mul_assoc]
  · rw [map_smul, smul_eq_mul, ofMeasure_apply, ofMeasure_apply]
    simp only [q, characteristic_apply, integral_indicator_const _ ho.measurableSet,
      integral_indicator_const _ hw.isOpen.measurableSet, Complex.real_smul, mul_one]
    rw [mul_assoc, ← Complex.ofReal_mul, hv, Complex.ofReal_mul,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hd.ne')]

private theorem covers (hp : Continuous p) (hd : 0 < δ)
    (ha : ∀ x h j, a x (h * j) = a (a x h) j) (hinv : ∀ x h, p (a x h) = p x)
    (hf : ∀ x ∈ D, ∀ y ∈ D, p x = p y → ∃ j, a x j = y)
    (hv : FiberVolumes α μ ν D p a δ) {K : Set X} (hk : IsClopen K)
    (hc : IsCompact K) (hs : K ⊆ D) : characteristic hk hc ∈ domain α μ ν D p a δ := by
  classical
  obtain ⟨S, hS, hdS, hW⟩ := hv K hk hc hs
  let w (i : ↥S) := characteristic (hW i i.property).1 (hW i i.property).2.1
  have hsum : characteristic hk hc = ∑ i : ↥S, w i := by
    ext x
    simp only [Submodule.coe_sum, Finset.sum_apply, characteristic_apply]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      rw [hS] at hx
      obtain ⟨W, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hW', hx⟩ := Set.mem_iUnion.mp hx
      rw [Finset.sum_eq_single (⟨W, hW'⟩ : ↥S)]
      · exact (Set.indicator_of_mem hx (fun _ => (1 : ℂ))).symm
      · intro i _ hi
        exact Set.indicator_of_notMem (fun h => hi (Subtype.ext (hdS.elim i.property hW'
          (fun hdis => Set.disjoint_left.mp hdis h hx)))) _
      · simp
    · rw [Set.indicator_of_notMem hx, eq_comm]
      apply Finset.sum_eq_zero
      intro i _
      apply Set.indicator_of_notMem (s := i.val)
      intro hi
      apply hx
      rw [hS]
      exact Set.mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨hw, hwc, ho, J, hj, he, hvol⟩ := hW i i.property
  have hsub : i.val ⊆ D := fun _ hx => hs (hS ▸ Set.mem_iUnion₂.mpr ⟨i.val, i.property, hx⟩)
  exact piece hp hd ha hinv hf hw hwc hsub ho J hj he hvol

private theorem allTests (hp : Continuous p) (hd : 0 < δ)
    (ha : ∀ x h j, a x (h * j) = a (a x h) j) (hinv : ∀ x h, p (a x h) = p x)
    (hf : ∀ x ∈ D, ∀ y ∈ D, p x = p y → ∃ j, a x j = y)
    (hv : FiberVolumes α μ ν D p a δ) (f : SchwartzBruhat X) (hs : Function.support f ⊆ D) :
    f ∈ domain α μ ν D p a δ := by
  classical
  let S := {z : ℂ | z ∈ Set.range f ∧ z ≠ 0}
  have hs' : S.Finite := (finite_range_of_locallyConstant_of_hasCompactSupport
    f.locallyConstant f.hasCompactSupport).subset (fun _ hz => hz.1)
  let : Fintype S := hs'.fintype
  let w (z : S) := characteristic (f.locallyConstant.isClopen_fiber z.val)
    (isCompact_fiber f z.property.2)
  have hsum : f = ∑ z : S, z.val • w z := by
    ext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : f x = 0
    · simp [w, hx, fun z : S => z.property.2.symm]
    · let z : S := ⟨f x, ⟨x, rfl⟩, hx⟩
      rw [Finset.sum_eq_single z]
      · simp [w, z]
      · intro c _ hc
        have hne : f x ≠ c.val := fun he => hc (Subtype.ext he.symm)
        simp [w, hne]
      · simp
  rw [hsum]
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  exact covers hp hd ha hinv hf hv _ _ (fun _ hx => hs (show f _ ≠ 0 from
    ne_of_eq_of_ne hx z.property.2))

private theorem push (hp : Continuous p) (hd : 0 < δ) (hD : IsClopen D)
    (ha : ∀ x h j, a x (h * j) = a (a x h) j) (hinv : ∀ x h, p (a x h) = p x)
    (hact : ∀ x ∈ D, ∀ h, a x h ∈ D)
    (hf : ∀ x ∈ D, ∀ y ∈ D, p x = p y → ∃ j, a x j = y)
    (hv : FiberVolumes α μ ν D p a δ) :
    ∃ Q : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y, ∀ f,
      (∀ y, y ∉ p '' D → Q f y = 0) ∧
      (∀ x ∈ D, Q f (p x) = (δ : ℂ)⁻¹ * ∫ h, f (a x h) ∂ν) ∧
      ∀ k : SchwartzBruhat Y, (∫ y, Q f y * k y ∂μ) =
        ∫ x, D.indicator (fun z => f z * k (p z)) x ∂α := by
  classical
  have hex (f : SchwartzBruhat X) : (∀ x ∈ D, Integrable (fun h => f (a x h)) ν) ∧
      ∃ q : SchwartzBruhat Y, (∀ y, y ∉ p '' D → q y = 0) ∧
      (∀ x ∈ D, q (p x) = (δ : ℂ)⁻¹ * ∫ h, f (a x h) ∂ν) ∧
      (∫ y, q y ∂μ) = ∫ x, D.indicator (f : X → ℂ) x ∂α := by
    let r : SchwartzBruhat X := ⟨fun x => LocallyConstant.charFn ℂ hD x * f x,
      (LocallyConstant.charFn ℂ hD).isLocallyConstant.comp₂ f.locallyConstant (· * ·),
      f.hasCompactSupport.mul_left⟩
    have hr : (r : X → ℂ) = D.indicator (f : X → ℂ) := by
      funext x
      change D.indicator (fun _ => (1 : ℂ)) x * f x = _
      by_cases hx : x ∈ D <;> simp [hx]
    have hs : Function.support r ⊆ D := by
      rw [hr]
      exact Set.support_indicator_subset
    obtain ⟨hi, q, hq, he, hm⟩ := allTests hp hd ha hinv hf hv r hs
    have heq (x : X) (hx : x ∈ D) : (fun h => r (a x h)) = fun h => f (a x h) := by
      rw [hr]
      exact funext fun j => Set.indicator_of_mem (hact x hx j) _
    refine ⟨fun x hx => heq x hx ▸ hi x hx, q, hq, ?_, ?_⟩
    · intro x hx
      rw [he x hx, heq x hx]
    · rw [← hr]
      exact hm
  choose q hq he hm using fun f => (hex f).2
  have hadd (f g : SchwartzBruhat X) : q (f + g) = q f + q g := by
    ext y
    change q (f + g) y = q f y + q g y
    by_cases hy : y ∈ p '' D
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [he _ x hx, he _ x hx, he _ x hx, ← mul_add, ← integral_add ((hex f).1 x hx) ((hex g).1 x hx)]
      rfl
    · rw [hq _ y hy, hq _ y hy, hq _ y hy, add_zero]
  have hsmul (c : ℂ) (f : SchwartzBruhat X) : q (c • f) = c • q f := by
    ext y
    change q (c • f) y = c * q f y
    by_cases hy : y ∈ p '' D
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [he _ x hx, he _ x hx, mul_left_comm c, ← integral_const_mul c]
      rfl
    · rw [hq _ y hy, hq _ y hy, mul_zero]
  refine ⟨⟨⟨q, hadd⟩, hsmul⟩, fun f => ⟨hq f, he f, ?_⟩⟩
  intro k
  let r : SchwartzBruhat X := ⟨fun x => f x * k (p x),
    f.locallyConstant.comp₂ (k.locallyConstant.comp_continuous hp) (· * ·),
    f.hasCompactSupport.mul_right⟩
  change (∫ y, q f y * k y ∂μ) = ∫ x, D.indicator (r : X → ℂ) x ∂α
  rw [← hm r]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ p '' D
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [he _ x hx, he _ x hx, mul_assoc, ← integral_mul_const]
    simp only [r, hinv]
  · rw [hq _ y hy, hq _ y hy, zero_mul]

end TwistedSubmersion

open TwistedSubmersion

theorem twistedSubmersion : TwistedSubmersionStatement.{g,h} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ μ _ ν _ θ ι V δ D p a hθ hi hfix hV hconj hd hf hv
  have hp : Continuous p :=
    (continuous_fst.mul (hi.comp continuous_snd)).mul (hθ.comp continuous_fst).inv
  have ha (x : G × H) (h j : H) : a x (h * j) = a (a x h) j := by
    simp [a, mul_assoc]
  have hinv (x : G × H) (h : H) : p (a x h) = p x := by
    simp [p, a, hfix, mul_assoc]
  have hD : IsClopen D := isClopen_univ.prod hV
  have hact (x : G × H) (hx : x ∈ D) (j : H) : a x j ∈ D :=
    ⟨Set.mem_univ _, (hconj _ _).mpr hx.2⟩
  obtain ⟨Q, hQ⟩ := push hp hd hD ha hinv hact hf hv
  let P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G :=
    { toFun := fun u => Q.comp (SchwartzBruhat.tensorBilinear u)
      map_add' := by intro u v; rw [map_add, LinearMap.comp_add]
      map_smul' := by intro c u; rw [map_smul, LinearMap.comp_smul]; rfl }
  have he (u : SchwartzBruhat G) (b : SchwartzBruhat H) : P u b = Q (SchwartzBruhat.tensor u b) := rfl
  refine ⟨P, ?_, ?_⟩
  · intro u b k
    let f := SchwartzBruhat.tensor u b
    have hint : Integrable (D.indicator (fun z => f z * k (p z))) (μ.prod ν) :=
      ((f.continuous.mul (k.continuous.comp hp)).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right).indicator hD.isOpen.measurableSet
    rw [he, (hQ _).2.2, integral_prod _ hint]
    apply integral_congr_ae
    filter_upwards with g
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with m
    by_cases hm : m ∈ V
    · rw [Set.indicator_of_mem (show (g,m) ∈ D from ⟨Set.mem_univ _, hm⟩), Set.indicator_of_mem hm]
      exact mul_assoc _ _ _
    · rw [Set.indicator_of_notMem (show (g,m) ∉ D from fun h => hm h.2),
        Set.indicator_of_notMem hm, mul_zero]
  · intro u b
    rw [he]
    obtain ⟨hz, hval, -⟩ := hQ (SchwartzBruhat.tensor u b)
    refine ⟨?_, fun g m hm => hval (g,m) ⟨Set.mem_univ _, hm⟩⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ p '' D := by_contra fun h => hy (hz y h)
    by_contra hn
    apply hy
    rw [hval x hx]
    have hzero : (fun j => SchwartzBruhat.tensor u b (a x j)) = fun _ => (0 : ℂ) := by
      funext j
      by_contra h
      have hh : u (a x j).1 ≠ 0 ∧ b (a x j).2 ≠ 0 := mul_ne_zero_iff.mp h
      exact hn ⟨_, hh.1, _, hh.2, (hact x hx j).2, hinv x j⟩
    rw [hzero, integral_zero, mul_zero]

end Langlands.Endoscopy.Generic
