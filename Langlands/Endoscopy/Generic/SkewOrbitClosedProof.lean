import Langlands.Endoscopy.Generic.SkewOrbitClosed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-! # Local correction of conjugators between skew elements -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MulAction Filter Polynomial QuotientIntegration HarmonicAnalysis.UnitConjugation
open scoped _root_.Topology

universe h x a f

namespace SkewOrbitClosed

variable {F : Type f} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
  {A : Type a} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]

include F in
private theorem square_chart : ∃ d : OpenPartialHomeomorph A A,
    1 ∈ d.source ∧ ∀ z, d z = z * z := by
  let L : A ≃L[F] A := (LinearEquiv.smulOfUnit (M := A) (Units.mk0 (2 : F) two_ne_zero)).toContinuousLinearEquiv
  have hi := hasStrictFDerivAt_id (𝕜 := F) (1 : A)
  have hd : HasStrictFDerivAt (fun z : A => z * z) (L : A →L[F] A) 1 := by
    convert hi.mul' hi using 1
    · rfl
    ext z
    change (2 : F) • z = (1 : A) * z + z * 1
    rw [two_smul, one_mul, mul_one]
  exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

include F in
omit [CharZero F] [CompleteSpace F] [FiniteDimensional F A] in
private theorem test_unit (x : A) : ∃ u : Aˣ, ∀ z : A,
    u.val * z = z * u.val ↔ x * z = z * x := by
  have ht : Continuous fun t : F => (1 : A) + t • x := by fun_prop
  have hu : ∀ᶠ t in 𝓝 (0 : F), IsUnit ((1 : A) + t • x) :=
    ht.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp))
  obtain ⟨t,hu',hn⟩ := ((hu.filter_mono (nhdsWithin_le_nhds (s := {(0 : F)}ᶜ))).and
    eventually_mem_nhdsWithin).exists
  have hne : t ≠ 0 := hn
  refine ⟨hu'.unit,fun z => ?_⟩
  rw [hu'.unit_spec, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    add_right_inj, (smul_right_injective A hne).eq_iff]

include F in
private theorem square_root (σ : A → A) (hσ : Continuous σ) (h1 : σ 1 = 1)
    (hm : ∀ a b, σ (a * b) = σ b * σ a) (x : A) :
    ∃ s : A → Aˣ, Tendsto s (𝓝 1) (𝓝 1) ∧
      ∀ᶠ b in 𝓝 (1 : A), σ b = b → x * b = b * x →
        (s b).val * (s b).val = b ∧ σ (s b).val = (s b).val ∧ x * (s b).val = (s b).val * x := by
  obtain ⟨d,hd,hd'⟩ := square_chart (F := F) (A := A)
  obtain ⟨u,hu⟩ := test_unit (F := F) x
  have hd1 : d 1 = 1 := by rw [hd', one_mul]
  have h1t : (1 : A) ∈ d.target := hd1 ▸ d.map_source hd
  have hd2 := d.left_inv hd
  rw [hd1] at hd2
  have ht : Tendsto d.symm (𝓝 1) (𝓝 1) :=
    by simpa only [hd2] using (d.continuousAt_symm h1t).tendsto
  let s (b : A) := Function.invFun (Units.val : Aˣ → A) (d.symm b)
  have hs : ∀ᶠ b in 𝓝 (1 : A), (s b).val = d.symm b := by
    filter_upwards [ht.eventually (Units.isOpen.mem_nhds (show IsUnit (1 : A) from isUnit_one))]
      with b hb
    exact Function.invFun_eq hb
  have hst : Tendsto (fun b => (s b).val) (𝓝 1) (𝓝 1) := ht.congr' (hs.mono fun _ h => h.symm)
  refine ⟨s, Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.mpr hst, ?_⟩
  have hσt : Tendsto (fun b => σ (s b).val) (𝓝 1) (𝓝 1) :=
    (hσ.tendsto' _ _ h1).comp hst
  have hut : Tendsto (fun b => u.val * (s b).val * (u⁻¹).val) (𝓝 1) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := u.val)).mul hst).mul
      (tendsto_const_nhds (x := (u⁻¹).val))
  have ho := d.open_source.mem_nhds hd
  filter_upwards [hs,d.open_target.mem_nhds h1t,hst.eventually_mem ho,
    hσt.eventually_mem ho,hut.eventually_mem ho] with b hb hb' hbs hσb hub
  intro hfix hc
  have hsq : (s b).val * (s b).val = b := by rw [← hd', hb, d.right_inv hb']
  refine ⟨hsq, d.injOn hσb hbs ?_, (hu _).mp ?_⟩
  · rw [hd',hd',← hm,hsq,hfix]
  · apply (Units.mul_inv_eq_iff_eq_mul u).mp
    apply d.injOn hub hbs
    rw [hd',hd']
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (s b).val, hsq, ← mul_assoc, (hu _).mpr hc, mul_assoc, Units.mul_inv, mul_one]

include F in
private theorem correct {H : Type h} [Group H] (σ : A → A) (ρ : H →* Aˣ)
    (hσ : Continuous σ) (h1 : σ 1 = 1) (hinv : Function.Involutive σ)
    (hm : ∀ a b, σ (a * b) = σ b * σ a)
    (hr : ∀ᶠ g in 𝓝 (1 : Aˣ), σ g.val = (g⁻¹).val → g ∈ Set.range ρ)
    (x : A) (hx : σ x = -x) :
    ∀ᶠ g in 𝓝 (1 : Aˣ), ∀ y : A, σ y = -y → g.val * x = y * g.val →
      ∃ j : H, (ρ j).val * x = y * (ρ j).val := by
  obtain ⟨s,hs,hs'⟩ := square_root (F := F) σ hσ h1 hm x
  let b (g : Aˣ) := σ g.val * g.val
  have hb : Tendsto b (𝓝 1) (𝓝 1) :=
    ((hσ.comp Units.continuous_val).mul Units.continuous_val).tendsto' 1 1 (by simp [h1])
  have hk : Tendsto (fun g => g * (s (b g))⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (tendsto_id.mul (hs.comp hb).inv)
  filter_upwards [hb.eventually hs', hk.eventually hr] with g hg hρ
  intro y hy hxy
  have hxy' : x * σ g.val = σ g.val * y := by
    have := congrArg σ hxy
    simpa only [hm,hx,hy,neg_mul,mul_neg,neg_inj] using this
  have hc : x * b g = b g * x := by
    unfold b
    rw [← mul_assoc,hxy',mul_assoc,← hxy,mul_assoc]
  obtain ⟨hsq,hfix,hcom⟩ := hg (by simp only [b,hm,hinv g.val]) hc
  let t := s (b g)
  let k := g * t⁻¹
  have he : k.val * t.val = g.val := by simp [k,mul_assoc]
  have hk1 : σ k.val * k.val = 1 := by
    apply t.isUnit.mul_right_inj.mp
    apply t.isUnit.mul_left_inj.mp
    change t.val * (σ k.val * k.val) * t.val = t.val * 1 * t.val
    rw [mul_one, hsq, ← mul_assoc, ← hfix, ← hm, mul_assoc, he, hfix, he]
  obtain ⟨j,hj⟩ := hρ (Units.inv_eq_of_mul_eq_one_left hk1).symm
  refine ⟨j, ?_⟩
  rw [hj]
  change k.val * x = y * k.val
  apply t.isUnit.mul_left_inj.mp
  rw [mul_assoc,hcom,← mul_assoc,he,hxy,mul_assoc,he]

end SkewOrbitClosed

open SkewOrbitClosed

theorem skewOrbitClosed : SkewOrbitClosedStatement.{h,x,a,f} := by
  intro F _ _ _ A _ _ _ _ H _ Y _ _ σ ρ i hσ h1 hinv hm hr hi hj hs ha p hp y hy
  let _ : IsOpenUnits A := ⟨Units.isOpenEmbedding_val⟩
  let x := i y
  let S := i '' orbit H y
  let v (g : Aˣ) := (g⁻¹).val * x * g.val
  have hv : Continuous v := by unfold v; fun_prop
  have hS : ∀ z ∈ S, σ z = -z := by rintro _ ⟨w,_,rfl⟩; exact hs w
  have hc : IsClosed (v ⁻¹' S) := by
    apply isClosed_of_closure_subset
    intro k hk
    have hsk : σ (v k) = -v k := by
      have hh : v ⁻¹' S ⊆ {g | σ (v g) = -v g} := fun _ hg => hS _ hg
      exact closure_minimal hh (isClosed_eq (hσ.comp hv) hv.neg) hk
    have ht : Tendsto (fun l : Aˣ => l⁻¹ * k) (𝓝 k) (𝓝 1) :=
      (continuous_inv.mul continuous_const).tendsto' _ _ (inv_mul_cancel k)
    obtain ⟨l,hl,hc'⟩ := ((mem_closure_iff_frequently.mp hk).and_eventually
      (ht.eventually (correct (F := F) σ ρ hσ h1 hinv hm hr _ hsk))).exists
    have he : (l⁻¹ * k).val * v k = v l * (l⁻¹ * k).val := by simp [v, mul_assoc]
    obtain ⟨j,hj'⟩ := hc' (v l) (hS _ hl) he
    obtain ⟨w,hw,hw'⟩ := hl
    refine ⟨j⁻¹ • w, by obtain ⟨l,rfl⟩ := hw; exact ⟨j⁻¹ * l,mul_smul _ _ _⟩, ?_⟩
    rw [ha, map_inv, inv_inv, hw', mul_assoc, Units.inv_mul_eq_iff_eq_mul, hj']
  have hq : IsClosed (orbitalPoint x ⁻¹' S) :=
    (leftQuotient_isOpenQuotientMap (conjugationCentralizer x)).isQuotientMap.isClosed_preimage.mp hc
  have he : orbitalPoint x '' (orbitalPoint x ⁻¹' S) = S := by
    refine Set.image_preimage_eq_of_subset ?_
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    refine ⟨leftQuotientMap _ (ρ j)⁻¹, ?_⟩
    rw [orbitalPoint_mk, inv_inv, ha]
  have hcl := (isClosedEmbedding_orbitalPoint_of_separable p hp x hy).isClosedMap _ hq
  rw [he] at hcl
  simpa only [S, Set.preimage_image_eq _ hj] using hcl.preimage hi

end Langlands.Endoscopy.Generic
