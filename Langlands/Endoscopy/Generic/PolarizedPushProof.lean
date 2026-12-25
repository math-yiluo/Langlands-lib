import Langlands.Endoscopy.Generic.PolarizedPush
import Langlands.Endoscopy.Generic.SplitPhaseProof

/-! # The pairing obtained by polarizing the compact character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory Hecke.TestFunction
open scoped commutatorElement
universe g h r s
namespace PolarizedPush

variable {J : Type g} [Group J] {R : Type r} [Group R] {S : Type s} [Group S]

private theorem pairing (p : J →* R × S) (w : J → ℂˣ) (b : J → J → ℂˣ)
    (hp : Function.Surjective p) (ha : ∀ g, (p g).1 = 1 ∨ (p g).2 = 1 → w g = 1)
    (hw : ∀ g h, w (g*h) = b g h * w g * w h)
    (hb : ∀ g h k, b (g*h) k = b g k * b h k)
    (hi : ∀ g, (∀ h, b g h = 1) → (p g).1 = 1) :
    ∃ χ : R →* (S →* ℂˣ), Function.Injective χ ∧ ∀ g, w g = χ (p g).1 (p g).2 := by
  have hb' (g h k : J) : b g (h*k) = b g h * b g k := by
    have hh := congrArg w (mul_assoc g h k).symm
    rw [hw,hw,hw,hw,hb] at hh
    apply mul_right_cancel (b := b h k * w g * w h * w k)
    calc
      _ = b g (h*k) * w g * (b h k * w h * w k) := by ac_rfl
      _ = _ := hh
      _ = _ := by ac_rfl
  have hsame (g h : J) (h' : ((p g).1 = 1 ∧ (p h).1 = 1) ∨ ((p g).2 = 1 ∧ (p h).2 = 1)) :
      b g h = 1 := by
    have hgh : (p (g*h)).1 = 1 ∨ (p (g*h)).2 = 1 := by
      rw [map_mul]
      rcases h' with h₁|h₂
      · exact Or.inl (by simp [h₁])
      · exact Or.inr (by simp [h₂])
    have he := ha _ hgh
    rw [hw,ha g (by tauto),ha h (by tauto),mul_one,mul_one] at he
    exact he
  choose l hl using hp
  let x := fun r : R => l (r,1)
  let y := fun s : S => l (1,s)
  have hx (r : R) : p (x r) = (r,1) := hl _
  have hy (s : S) : p (y s) = (1,s) := hl _
  have hleft (g h : J) (hg : (p g).1 = 1) (hh : (p h).1 = 1) : b g h = 1 :=
    hsame _ _ (.inl ⟨hg,hh⟩)
  have hright (g h : J) (hg : (p g).2 = 1) (hh : (p h).2 = 1) : b g h = 1 :=
    hsame _ _ (.inr ⟨hg,hh⟩)
  have hlift (g h : J) (hh : (p h).1 = 1) : b g h = b (x (p g).1) h := by
    have ht := hleft (g * (x (p g).1)⁻¹) h (by simp [hx]) hh
    have he := hb (g * (x (p g).1)⁻¹) (x (p g).1) h
    rwa [inv_mul_cancel_right, ht, one_mul] at he
  have hrift (g h : J) (hg : (p g).2 = 1) : b g h = b g (y (p h).2) := by
    have ht := hright g (h * (y (p h).2)⁻¹) hg (by simp [hy])
    have he := hb' g (h * (y (p h).2)⁻¹) (y (p h).2)
    rwa [inv_mul_cancel_right, ht, one_mul] at he
  let c (r : R) : S →* ℂˣ := {
    toFun := fun s => b (x r) (y s)
    map_one' := hright _ _ (by simp [hx]) (by simp [hy])
    map_mul' := fun s t => by
      simpa only [map_mul,hy,Prod.snd_mul] using
        ((hrift (x r) (y s * y t) (by simp [hx])).symm.trans (hb' _ _ _)) }
  let χ : R →* (S →* ℂˣ) := {
    toFun := c
    map_one' := by
      ext s : 1
      exact hleft _ _ (by simp [hx]) (by simp [hy])
    map_mul' := fun r t => by
      ext s : 1
      change b (x (r*t)) (y s) = b (x r) (y s) * b (x t) (y s)
      simpa only [map_mul,hx,Prod.fst_mul] using
        ((hlift (x r * x t) (y s) (by simp [hy])).symm.trans (hb _ _ _)) }
  refine ⟨χ,?_,?_⟩
  · apply (injective_iff_map_eq_one χ).mpr
    intro r hr
    have he := hi (x r) (fun h => by
      rw [hrift (x r) h (by simp [hx])]
      exact DFunLike.congr_fun hr (p h).2)
    simpa [hx] using he
  · intro g
    let h := y (p g).2
    have hh : (p h).1 = 1 := by simp [h,hy]
    have hg : (p (g*h⁻¹)).2 = 1 := by simp [h,hy]
    change w g = b (x (p g).1) h
    calc
      _ = w (g*h⁻¹*h) := by rw [inv_mul_cancel_right]
      _ = b (g*h⁻¹) h := by rw [hw,ha _ (.inr hg),ha _ (.inl hh),mul_one,mul_one]
      _ = _ := by rw [hlift _ _ hh]; simp [hh]

end PolarizedPush

open PolarizedPush in
set_option maxHeartbeats 1000000 in
theorem polarizedPush : PolarizedPushStatement.{g,h,r,s} := by
  intro G _ _ _ _ _ _ H _ _ _ _ _ _ μ _ _ ν _ θ ι V δ τ P J C c a R _ _ S _ _ p
    hpush hf hθ hi hj hv hpre hvol hp hd hindex hconj hdef hcomm hinter
  choose raw hraw haxis using hdef
  choose m hm hmη using hconj
  let q := fun g : J => raw g * (raw 1)⁻¹
  have hq (g : J) : (q g).val = a * g.val * (θ g.val)⁻¹ * a⁻¹ := by
    change (raw g).val * (raw 1).val⁻¹ = _
    rw [hraw,hraw,map_mul]
    change _ * (a * 1 * (θ (a * 1))⁻¹)⁻¹ = _
    rw [mul_one,mul_inv_rev]
    group
  have hη (g : J) : C.η (q g) = C.η (raw g) := by
    simp only [q,map_mul,map_inv,haxis 1 (Or.inl (by simp)),inv_one,mul_one]
  let x := fun g : J => a * g.val * a⁻¹
  have hx (g h : J) : x (g*h) = x g * x h := by
    change a * (g.val*h.val) * a⁻¹ = a * g.val * a⁻¹ * (a * h.val * a⁻¹)
    group
  let u := fun g h : J => q (g*h) * (q g)⁻¹ * (q h)⁻¹
  have hu (g h : J) : (u g h).val = ⁅x g,(q h).val⁆ := by
    change (q (g*h)).val * (q g).val⁻¹ * (q h).val⁻¹ = _
    rw [commutatorElement_def,hq,hq,hq]
    change a * (g.val*h.val) * (θ (g.val*h.val))⁻¹ * a⁻¹ * _ * _ = _
    simp only [x,map_mul]
    group
  let w := fun g : J => (C.η (q g))⁻¹
  let b := fun g h => (C.η (u g h))⁻¹
  have hw (g h : J) : w (g*h) = b g h * w g * w h := by
    simp only [b,w,u,map_mul,map_inv,mul_inv,inv_inv]
    rw [mul_right_comm _ (C.η (q h)),mul_inv_cancel_right,mul_inv_cancel_right]
  have hb (g h j : J) : b (g*h) j = b g j * b h j := by
    let l := u (g*h) j * (u g j)⁻¹ * (u h j)⁻¹
    have hl : l.val = ⁅x g,⁅x h,(q j).val⁆⁆ := by
      change (u (g*h) j).val * (u g j).val⁻¹ * (u h j).val⁻¹ = _
      rw [hu,hu,hu,hx,commutatorElement_mul_left_eq_conj_mul,mul_inv_cancel_right]
      rfl
    have he := hcomm g h (q j) l hl
    simp only [l,map_mul,map_inv] at he
    rw [mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at he
    unfold b
    rw [he,mul_inv,mul_comm]
  let A := twistedTranslation θ a
  have ht (g : J) (z : c.K) :
      A (g.val * ι z * (θ g.val)⁻¹) = (m g z * raw g).val := by
    change a * (g.val * ι z * (θ g.val)⁻¹) * (θ a)⁻¹ = (m g z).val * (raw g).val
    rw [hm,hraw,map_mul]
    group
  have hinc (g : G) (hg : g ∈ J) (z : H) (hz : z ∈ c.K) : A (g * ι z * (θ g)⁻¹) ∈ C.K := by
    rw [show A (g * ι z * (θ g)⁻¹) = _ from ht ⟨g,hg⟩ ⟨z,hz⟩]
    exact (m ⟨g,hg⟩ ⟨z,hz⟩ * raw ⟨g,hg⟩).property
  have hrawfull (k : C.K) : ∃ (g : J) (z : c.K), k = m g z * raw g := by
    have hh := (compactFiber μ ν θ ι V δ P J C c a hpush hf hi hj hv hpre hvol hinc).1
    obtain ⟨g,hg,z,hz,he⟩ := (hh (A.symm k.val)).mp (by
      change A (A.symm k.val) ∈ C.K
      rw [A.apply_symm_apply]
      exact k.property)
    refine ⟨⟨g,hg⟩,⟨z,hz⟩,Subtype.ext ?_⟩
    exact ((ht ⟨g,hg⟩ ⟨z,hz⟩).symm.trans ((congrArg A he).trans (A.apply_symm_apply k.val))).symm
  have hfull (k : C.K) : ∃ (g : J) (z : c.K), k = m g z * q g := by
    obtain ⟨g,z,he⟩ := hrawfull (k * raw 1)
    refine ⟨g,z,?_⟩
    unfold q
    rw [← mul_assoc,← he,mul_inv_cancel_right]
  have hker (g : J) (hg : ∀ h, b g h = 1) : (p g).1 = 1 := by
    apply hinter g
    intro k l hkl
    obtain ⟨h,z,rfl⟩ := hfull l
    have he : k = m (g*h) z * u g h * q h := by
      apply Subtype.ext
      change k.val = (m (g*h) z).val * (u g h).val * (q h).val
      change k.val * x g = x g * ((m h z).val * (q h).val) at hkl
      rw [eq_mul_inv_iff_mul_eq.mpr hkl, hu,commutatorElement_def,hm,hm]
      change x g * _ * _ = a * (g.val*h.val) * ι z * (a * (g.val*h.val))⁻¹ * _ * _
      unfold x
      group
    have hb1 : C.η (u g h) = 1 := inv_eq_one.mp (hg h)
    rw [he,map_mul,map_mul,hb1,mul_one,hmη,map_mul C.η (m h z) (q h),hmη]
  obtain ⟨χ,hχ,hval⟩ := pairing p w b hp
    (fun g h => by simp only [w,hη,haxis g h,inv_one]) hw hb hker
  exact splitPhase μ ν θ ι V δ τ P J C c a p χ hpush hf hθ hi hj hv hpre hvol hp hχ hd hindex
    (fun g z => ⟨m g z,hm g z,hmη g z⟩) (fun g => ⟨raw g,hraw g,by rw [← hη]; exact hval g⟩)

end Langlands.Endoscopy.Generic
