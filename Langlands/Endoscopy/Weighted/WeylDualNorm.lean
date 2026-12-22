import Langlands.Endoscopy.Weighted.WeylRestriction

/-! # Reflection norms on the dual side of the evaluation cup -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TorusLogarithm

variable {H M U V A B R S : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S} {s : H}

private theorem act_twice {A : Type*} [CommGroup A] (F : H →* MulAut A)
    (hs : s * s = 1) (a : A) : F s (F s a) = a := by
  rw [← MulAut.mul_apply, ← map_mul, hs, map_one, MulAut.one_apply]

private theorem at_one (hx : X.IsCycle x) : x.1 1 = 1 := by
  have h := hx.2.1 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- Normalized logarithms at an involution with fixed point logarithm. -/
structure FixedLog (s : H) (t : TorusLogarithm p z) : Prop where
  one : t.l 1 = 1
  refl : t.l s = 1
  fixed : L.act₁ s t.s = t.s

namespace FixedLog
variable {t : TorusLogarithm p z} (F : FixedLog s t)
  (E : TorusLogCup X p M) (hz : Y.IsCycle z)
  (hs : s * s = 1) (hm : ∀ a : M, s • a = a)

include F in
theorem b_refl : t.b hz s = 1 := by
  apply Subtype.ext
  change L.act₁ s t.s / t.s / L.d (t.l s) = 1
  rw [F.refl, F.fixed, map_one, div_self', div_one]

include F hs in
theorem c_refl : t.c hz s s = 1 := by
  apply Subtype.ext
  change t.l s * L.act₀ s (t.l s) / t.l (s * s) = 1
  rw [hs, F.one, F.refl, map_one, one_mul, div_one]

include F hs in
theorem localLift (hx : X.IsCycle x)
    (hb : ∀ g, g * s = s * g → E.left (t.b hz g) (X.act₀ g (x.1 s)) = 1)
    (hc : ∀ g, g * s = s * g →
      E.right (t.c hz g s / t.c hz s g) (X.act₁ (g * s) x.2) = 1) :
    LocalLift ((E.boundary t hz).cup x) s 1 := by
  have hc₁ : t.c hz 1 1 = 1 := by
    apply Subtype.ext
    change t.l 1 * L.act₀ 1 (t.l 1) / t.l (1 * 1) = 1
    rw [one_mul, F.one, map_one, one_mul, div_one]
  have formula (g h : H) : (E.boundary t hz).cup x (g, h) =
      E.left (t.b hz g) (X.act₀ g (x.1 h)) * E.right (t.c hz g h) (X.act₁ (g * h) x.2) := rfl
  constructor
  · rw [formula, formula, F.b_refl hz, F.c_refl hz hs, hc₁, at_one hx]
    simp
  · intro g hg
    have e := hc g hg
    rw [map_div, MonoidHom.div_apply, div_eq_one] at e
    rw [formula, formula, hb g hg, F.b_refl hz, map_one, MonoidHom.one_apply, e, hg,
      smul_one]

include F hs hm in
theorem on_norm (g : H) (hg : g * s = s * g) (v : V) :
    E.right (t.c hz g s / t.c hz s g) (v * X.act₁ s v) = 1 := by
  let a := t.c hz g s / t.c hz s g
  have ha : act₀ p s a = a⁻¹ := by
    apply Subtype.ext
    simp only [a, act₀, TorusLogarithm.c, Subgroup.coe_div,
      F.refl, hg, map_one, one_mul, mul_one, div_div_div_cancel_right, map_div,
      act_twice L.act₀ hs, inv_div]
  have e := E.eq_right s a v
  rw [ha, hm, map_inv, MonoidHom.inv_apply] at e
  change E.right a _ = 1
  rw [map_mul, ← e, inv_mul_cancel]

end FixedLog

variable (E : TorusLogCup X p M) (h₀ : Function.Surjective p.f₀)
  (h₁ : Function.Surjective p.f₁) (t : TorusLogarithm p z) (hx : X.IsCycle x) (hz : Y.IsCycle z)
  (hs : s * s = 1) (hm : ∀ a : M, s • a = a)

/-- Triviality at the reflection and a norm for the point alone. -/
structure PointNorm (X : TorusComplex H U V) (s : H) (x : (H → U) × V) where
  v : V
  point : x.2 = v * X.act₁ s v
  at_s : x.1 s = 1

include hz hs h₀ h₁ in
theorem PointNorm.exists_fixed (N : PointNorm Y s z) :
    ∃ l : TorusLogarithm p z, FixedLog s l := by
  classical
  obtain ⟨v, hv⟩ := h₁ N.v
  let l : H → A := fun g => if g = 1 ∨ g = s then 1 else (h₀ (z.1 g)).choose
  have he (g : H) : p.f₀ (l g) = z.1 g := by
    unfold l
    split
    · rename_i hg
      rcases hg with rfl | rfl
      · rw [map_one, at_one hz]
      · rw [map_one, N.at_s]
    · exact (h₀ _).choose_spec
  have hv' : p.f₁ (v * L.act₁ s v) = z.2 := by rw [map_mul, p.eq₁, hv, N.point]
  refine ⟨⟨l, v * L.act₁ s v, he, hv'⟩, ?_, ?_, ?_⟩
  · change l 1 = 1
    simp [l]
  · change l s = 1
    simp [l]
  · change L.act₁ s (v * L.act₁ s v) = _
    rw [map_mul, act_twice L.act₁ hs, mul_comm]

include hx hs hm h₀ h₁ in
theorem of_point_norms (P : PointNorm X s x) (Q : PointNorm Y s z) :
    ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  obtain ⟨l, F⟩ := Q.exists_fixed h₀ h₁ hz hs
  have hl : LocalLift ((E.boundary l hz).cup x) s 1 := by
    apply F.localLift E hz hs hx
    · intro g _
      rw [P.at_s, map_one, map_one]
    · intro g hg
      have h : X.act₁ (g * s) (X.act₁ s P.v) = X.act₁ s (X.act₁ (g * s) P.v) := by
        rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul,
          mul_assoc, hg, hs, mul_one, ← mul_assoc s s g, hs, one_mul]
      rw [P.point, map_mul, h]
      exact F.on_norm E hz hs hm g hg _
  exact hl.change hs hm ((E.change t hz l).cup_div hx)

namespace ReflectionNorm

variable (N : ReflectionNorm Y s z)

include hs hz h₀ N in
private theorem choose_log (w : B) (hw : p.f₁ w = N.v) (g : H) :
    ∃ a, p.f₀ a = z.1 g ∧ ((g = 1 ∨ g = s) → a = 1) ∧
      (g * s = s * g → L.act₀ s a = a ∧ ∃ D : p.f₁.ker,
        L.act₁ g (w * L.act₁ s w) / (w * L.act₁ s w) / L.d a =
          (D * act₁ p s D : p.f₁.ker).val) := by
  by_cases hg : g = 1 ∨ g = s
  · refine ⟨1, ?_, fun _ => rfl, fun _ => ⟨map_one _, 1, ?_⟩⟩
    · rcases hg with rfl | rfl
      · rw [map_one, at_one hz]
      · rw [map_one, N.at_s]
    · change _ = (1 : B) * L.act₁ s 1
      rcases hg with rfl | rfl
      · simp
      · rw [map_mul, act_twice L.act₁ hs, mul_comm, div_self']
        simp
  by_cases hc : g * s = s * g
  · obtain ⟨u, hu, hd⟩ := N.lift g hc
    obtain ⟨a, ha⟩ := h₀ u
    let D : p.f₁.ker := ⟨L.act₁ g w / w / L.d a, by
      rw [MonoidHom.mem_ker, map_div, map_div, p.eq₁, p.comm, ha, hw, hd, div_self']⟩
    refine ⟨a * L.act₀ s a, ?_, fun e => (hg e).elim, fun _ => ⟨?_, D, ?_⟩⟩
    · rw [map_mul, p.eq₀, ha, hu]
    · rw [map_mul, act_twice L.act₀ hs, mul_comm]
    · have h : L.act₁ g (L.act₁ s w) = L.act₁ s (L.act₁ g w) := by
        rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, hc]
      simp only [Subgroup.coe_mul, D, act₁, map_mul, map_div, L.equivariant, h]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
  obtain ⟨a, ha⟩ := h₀ (z.1 g)
  exact ⟨a, ha, fun e => (hg e).elim, fun e => (hc e).elim⟩

include hs hz h₀ h₁ N in
theorem exists_fixed_norm :
    ∃ l : TorusLogarithm p z, FixedLog s l ∧ ∀ g, g * s = s * g →
      l.c hz g s = l.c hz s g ∧ ∃ D, l.b hz g = D * act₁ p s D := by
  obtain ⟨w, hw⟩ := h₁ N.v
  choose a ha using N.choose_log h₀ hz hs w hw
  let l : TorusLogarithm p z :=
    ⟨a, w * L.act₁ s w, fun g => (ha g).1, by rw [map_mul, p.eq₁, hw, N.point]⟩
  have hls := (ha s).2.1 (Or.inr rfl)
  refine ⟨l, ⟨(ha 1).2.1 (Or.inl rfl), hls, ?_⟩, ?_⟩
  · change L.act₁ s (w * L.act₁ s w) = _
    rw [map_mul, act_twice L.act₁ hs, mul_comm]
  · intro g hg
    obtain ⟨h, D, hD⟩ := (ha g).2.2 hg
    refine ⟨?_, D, Subtype.ext hD⟩
    apply Subtype.ext
    change a g * L.act₀ g (a s) / a (g * s) = a s * L.act₀ s (a g) / a (s * g)
    rw [hls, map_one, mul_one, one_mul, hg, h]

include hx hs hm in
private theorem annihilate (g : H) (hg : g * s = s * g) (D : p.f₁.ker) :
    E.left (D * act₁ p s D) (X.act₀ g (x.1 s)) = 1 := by
  have hi : X.act₀ s (x.1 s) = (x.1 s)⁻¹ := by
    have h := hx.2.1 s s
    rw [hs, at_one hx] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have h : X.act₀ s (X.act₀ g (x.1 s)) = (X.act₀ g (x.1 s))⁻¹ := by
    rw [← MulAut.mul_apply, ← map_mul, ← hg, map_mul, MulAut.mul_apply, hi, map_inv]
  have he := E.eq_left s D (X.act₀ g (x.1 s))
  rw [hm, h, map_inv] at he
  rw [map_mul, MonoidHom.mul_apply, ← he, inv_mul_cancel]

include hx hs hm h₀ h₁ N in
theorem dual_localLift :
    ∃ a, LocalLift ((E.boundary t hz).cup x) s a := by
  obtain ⟨l, F, h⟩ := N.exists_fixed_norm h₀ h₁ hz hs
  have hl : LocalLift ((E.boundary l hz).cup x) s 1 := by
    apply F.localLift E hz hs hx
    · intro g hg
      obtain ⟨D, e⟩ := (h g hg).2
      rw [e]
      exact annihilate E hx hs hm g hg D
    · intro g hg
      rw [(h g hg).1, div_self', map_one, MonoidHom.one_apply]
  exact hl.change hs hm ((E.change t hz l).cup_div hx)

end ReflectionNorm
end Langlands.Endoscopy.Weighted.WeylCup
