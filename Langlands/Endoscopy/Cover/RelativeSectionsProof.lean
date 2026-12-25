import Langlands.Endoscopy.Cover.RelativeSections
import Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction

/-! # Comparing the sections in a common L-group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory CanonicalEmbedding

universe u v w z

namespace RelativeSections
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {ρ : Representation ℤ Γ M} {W : Type v} [Group W] [TopologicalSpace W]
  {q : W →ₜ* Γ} {B : Type w} [Group B] [TopologicalSpace B]
  {p : B →* W} {j : AnalyticDual ρ →* B} {t tG tH : TwoCocycle ρ}
  {g : weilPullback tG q →ₜ* B} {h : weilPullback tH q →ₜ* B}

private theorem point (hg : IsTorusLMap p j g) (x : AnalyticDual ρ) (w : W) :
    g (weilPoint tG q x w) = j x * g (weilPoint tG q 1 w) := by
  rw [← hg.1, ← map_mul, weilPoint_mul]
  simp only [map_one, smul_one, NormalizedTwoCocycle.one_left, mul_one, one_mul]

private theorem move (hg : IsTorusLMap p j g) (x : AnalyticDual ρ) (w : W) :
    g (weilPoint tG q 1 w) * j x = j (q w • x) * g (weilPoint tG q 1 w) := by
  rw [← point hg, ← hg.1, ← map_mul, weilPoint_mul]
  simp only [map_one, NormalizedTwoCocycle.one_right, one_mul, mul_one]

private theorem inj (hg : IsTorusLMap p j g) (hj : Function.Injective j) :
    Function.Injective g := by
  intro y y' hy
  obtain ⟨a, w, rfl⟩ := exists_weilPoint tG q y
  obtain ⟨b, v, rfl⟩ := exists_weilPoint tG q y'
  have hw := congrArg p hy
  rw [hg.2, hg.2, weilPoint_snd, weilPoint_snd] at hw
  subst v
  rw [point hg a, point hg b] at hy
  rw [hj (mul_right_cancel hy)]

private theorem continuous_section (g : weilPullback tG q →ₜ* B) :
    Continuous fun w => g (weilPoint tG q 1 w) :=
  g.continuous.comp (continuous_weilPoint tG q continuous_const continuous_id)

private theorem unique_parameter (hj : Function.Injective j) {a b : AnalyticDual ρ}
    {k k' : ParameterCochain t q} (hk : HasSectionRatio j g h a b k)
    (hk' : HasSectionRatio j g h a b k') : k = k' := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro w
  exact hj (mul_right_cancel ((hk w).symm.trans (hk' w)))

private theorem translate (hg : IsTorusLMap p j g) (hh : IsTorusLMap p j h)
    {k : W → AnalyticDual ρ}
    (hk : ∀ w, h (weilPoint tH q 1 w) = j (k w) * g (weilPoint tG q 1 w))
    (x : AnalyticDual ρ) (w : W) :
    h (weilPoint tH q x w) = g (weilPoint tG q (x * k w) w) := by
  rw [point hh x, hk, point hg (x * k w), map_mul, mul_assoc]

private theorem parameter [IsTopologicalGroup B] (hj : Topology.IsEmbedding j)
    (hc : ∀ y, p y = 1 → (∀ x, y * j x = j x * y) → y ∈ j.range)
    (ht : t = tG / tH) (hg : IsTorusLMap p j g) (hh : IsTorusLMap p j h) :
    ∃ k : ParameterCochain t q, HasSectionRatio j g h 1 1 k := by
  have in_range (w) : h (weilPoint tH q 1 w) * (g (weilPoint tG q 1 w))⁻¹ ∈ j.range := by
    apply hc
    · rw [map_mul, map_inv, hh.2, hg.2, weilPoint_snd, weilPoint_snd, mul_inv_cancel]
    intro x
    obtain ⟨a, rfl⟩ : ∃ a, q w • a = x := ⟨(q w)⁻¹ • x, smul_inv_smul _ _⟩
    apply (mul_right_cancel_iff (a := g (weilPoint tG q 1 w))).mp
    rw [mul_assoc, ← move hg, ← mul_assoc, inv_mul_cancel_right, move hh,
      mul_assoc (j _), inv_mul_cancel_right]
  choose k hk using (fun w => show ∃ x, j x = _ from in_range w)
  have hcont : Continuous k := by
    apply hj.continuous_iff.mpr
    rw [show j ∘ k = _ from funext hk]
    exact (continuous_section h).mul (continuous_section g).inv
  have he (w) := mul_inv_eq_iff_eq_mul.mp (hk w).symm
  refine ⟨⟨⟨k, hcont⟩, ?_⟩, ?_⟩
  · intro w v
    have hm := congrArg₂ (· * ·) (translate hg hh he 1 w) (translate hg hh he 1 v)
    rw [← map_mul, ← map_mul, weilPoint_mul, weilPoint_mul, translate hg hh he,
      one_mul, one_mul, smul_one, one_mul] at hm
    have hval := (weilPoint_inj tG q (inj hg hj.injective hm)).1
    change k (w * v) = k w * (q w • k v) * lCocycle t (q w, q v)
    rw [ht, show lCocycle (tG / tH) (q w, q v) =
      lCocycle tG (q w, q v) / lCocycle tH (q w, q v) from rfl,
      ← mul_div_assoc, eq_div_iff_mul_eq'']
    simpa only [one_mul] using hval
  · intro w
    simp only [map_one, inv_one, one_mul, mul_one]
    exact he w

private theorem identity_ratio {k : ParameterCochain t q} (hk : HasSectionRatio j g h 1 1 k)
    (w : W) : h (weilPoint tH q 1 w) = j (k.val w) * g (weilPoint tG q 1 w) := by
  simpa only [map_one, inv_one, one_mul, mul_one] using hk w

private theorem iso (hg : IsTorusLMap p j g) (hh : IsTorusLMap p j h)
    (hj : Function.Injective j) {k : ParameterCochain t q} (hk : HasSectionRatio j g h 1 1 k) :
    ∃ e : weilPullback tH q ≃ₜ* weilPullback tG q, (∀ y, h y = g (e y)) ∧
      ∀ x w, e (weilPoint tH q x w) = weilPoint tG q (x * k.val w) w := by
  let f := fun y : weilPullback tH q => weilPoint tG q (y.val.1.left * k.val y.val.2) y.val.2
  have hf (y) : h y = g (f y) := by
    obtain ⟨x, w, rfl⟩ := exists_weilPoint tH q y
    exact translate hg hh (identity_ratio hk) x w
  let e : weilPullback tH q ≃ₜ* weilPullback tG q := {
    toFun := f
    invFun := fun y => weilPoint tH q (y.val.1.left * (k.val y.val.2)⁻¹) y.val.2
    left_inv := by
      intro y
      simp only [f, weilPoint_left, weilPoint_snd, mul_inv_cancel_right]
      exact (eq_weilPoint tH q y).symm
    right_inv := by
      intro y
      simp only [f, weilPoint_left, weilPoint_snd, inv_mul_cancel_right]
      exact (eq_weilPoint tG q y).symm
    map_mul' := by
      intro y y'
      apply inj hg hj
      rw [map_mul, ← hf, ← hf, ← hf, map_mul]
    continuous_toFun := continuous_weilPoint tG q
      ((continuous_left_val tH q).mul (k.val.continuous.comp (continuous_snd_val tH q)))
      (continuous_snd_val tH q)
    continuous_invFun := continuous_weilPoint tH q
      ((continuous_left_val tG q).mul (k.val.continuous.comp (continuous_snd_val tG q)).inv)
      (continuous_snd_val tG q) }
  exact ⟨e, hf, fun _ _ => rfl⟩

private theorem conjugate_section (hg : IsTorusLMap p j g) (a : AnalyticDual ρ) (w : W) :
    j a * g (weilPoint tG q 1 w) * (j a)⁻¹ =
      j (a * (q w • a⁻¹)) * g (weilPoint tG q 1 w) := by
  rw [← map_inv, mul_assoc, move hg, map_mul, mul_assoc]

private theorem conjugate_ratio [IsTopologicalGroup B] (hj : Topology.IsEmbedding j)
    (hg : IsTorusLMap p j g) (hh : IsTorusLMap p j h)
    {k : ParameterCochain t q} (hk : HasSectionRatio j g h 1 1 k) (a b : AnalyticDual ρ) :
    ∃ k' : ParameterCochain t q, HasSectionRatio j g h a b k' ∧
      ∀ w, k'.val w = b / a * k.val w * (q w • (b / a)⁻¹) := by
  let d := b / a
  have hact : Continuous fun w => q w • d⁻¹ := by
    apply hj.continuous_iff.mpr
    have he (w) : j (q w • d⁻¹) =
        g (weilPoint tG q 1 w) * j d⁻¹ * (g (weilPoint tG q 1 w))⁻¹ := by
      rw [move hg, mul_inv_cancel_right]
    rw [show j ∘ (fun w => q w • d⁻¹) = _ from funext he]
    exact ((continuous_section g).mul continuous_const).mul (continuous_section g).inv
  refine ⟨⟨⟨fun w => d * k.val w * (q w • d⁻¹),
    (continuous_const.mul k.val.continuous).mul hact⟩, ?_⟩, ?_, fun _ => rfl⟩
  · intro w v
    change d * k.val (w * v) * (q (w * v) • d⁻¹) =
      d * k.val w * (q w • d⁻¹) * (q w • (d * k.val v * (q v • d⁻¹))) *
        lCocycle t (q w, q v)
    rw [k.property, map_mul, mul_smul, smul_mul', smul_mul', smul_inv' (q w) d,
      mul_assoc (q w • d), ← mul_assoc _ (q w • d), inv_mul_cancel_right]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  · intro w
    rw [conjugate_section hg, conjugate_section hh, identity_ratio hk, ← mul_assoc,
      ← mul_assoc, ← map_mul, ← map_mul]
    have he : b * (q w • b⁻¹) * k.val w =
        d * k.val w * (q w • d⁻¹) * (a * (q w • a⁻¹)) := by
      dsimp only [d]
      rw [inv_div, smul_div', smul_inv', smul_inv', div_eq_mul_inv, div_eq_mul_inv]
      simp only [mul_assoc, mul_left_comm, mul_comm, mul_inv_cancel_left]
    exact congrArg (fun x => j x * g (weilPoint tG q 1 w)) he

private theorem same_value (he : WeilEvaluationStatement.{u,v,z})
    {k k' : ParameterCochain t q} {a : AnalyticDual ρ}
    (ha : ∀ w, k'.val w = a * k.val w * (q w • a⁻¹))
    {S : Type z} [CommGroup S] [TopologicalSpace S]
    {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
    (hd : BoundedCochainLifting ρ q) {y : UniversalTorusCover ρ q L hL} {c : ℂˣ}
    (hc : HasWeilValue y t (fun w => AnalyticDual.character ρ (k.val w)) c) :
    HasWeilValue y t (fun w => AnalyticDual.character ρ (k'.val w)) c := by
  let r : ordinaryCocycles ρ q := ⟨k'.val / k.val, by
    intro w v
    simp only [ContinuousMap.div_apply, k'.property, k.property, mul_div_mul_right_eq_div,
      smul_div', mul_div_mul_comm]⟩
  have hr : L r = 1 := by
    rw [← map_one L]
    apply ((hL.2.1 _ _).2 _).symm
    refine ⟨a, fun w => ?_⟩
    change k'.val w / k.val w = a * 1 * (q w • a⁻¹)
    rw [ha, mul_right_comm, mul_div_cancel_right, mul_one]
  have h := (he ρ q L hL hd).2 y
  have hm := (h.2.2 _ _ _ _ _ _ hc (h.1 r)).1
  have hfun : (fun w => AnalyticDual.character ρ (k.val w)) *
      (fun w => AnalyticDual.character ρ (r.val w)) =
      (fun w => AnalyticDual.character ρ (k'.val w)) := by
    funext w
    change AnalyticDual.character ρ (k.val w) *
      AnalyticDual.character ρ (k'.val w / k.val w) = _
    rw [← map_mul, mul_div_cancel]
  have hr' (s : S) : L r s = 1 := by rw [hr]; rfl
  rw [hfun, mul_one, hr', mul_one] at hm
  exact hm

end RelativeSections

open RelativeSections

/-- The relative isomorphism, its dual parameter and its invariant character. -/
theorem relativeSections : RelativeSectionsStatement := by
  intro hrel he Γ M _ _ _ ρ W _ _ q B _ _ _ p j hj hc tG tH tr tx ht g h hg hh
  obtain ⟨k, hk⟩ := parameter hj hc ht hg hh
  obtain ⟨e, heq, hec⟩ := iso hg hh hj.injective hk
  refine ⟨⟨e, heq, ?_⟩, ?_, ?_⟩
  · intro e' he'
    exact ContinuousMulEquiv.ext fun y => inj hg hj.injective ((he' y).symm.trans (heq y))
  · intro a b
    obtain ⟨k', hk', _⟩ := conjugate_ratio hj hg hh hk a b
    exact ⟨k', hk', fun _ hy => unique_parameter hj.injective hy hk'⟩
  intro c hcr
  rw [unique_parameter hj.injective hcr hk]
  have formula (a b) (k' : ParameterCochain (tr / tx) q)
      (hk' : HasSectionRatio j g h a b k') :
      ∀ w, k'.val w = b / a * k.val w * (q w • (b / a)⁻¹) := by
    obtain ⟨r, hr, hval⟩ := conjugate_ratio hj hg hh hk a b
    rw [unique_parameter hj.injective hk' hr]
    exact hval
  refine ⟨⟨e, heq, hec⟩, formula, ?_⟩
  intro S _ _ L hL hd hT n _ x y hx hy U R X f i d
  obtain ⟨I, hI, hu⟩ := (hrel he ρ q L hL hd hT n x y tr tx hx hy).2.2.1 k
  refine ⟨I, ?_, fun I' hI' => hu I' (hI' 1 1 k hk)⟩
  intro a b k' hk'
  exact ⟨hI.1, fun u => same_value (k := k) (k' := k') (y := u) (hL := hL)
    (a := b / a) he (formula a b k' hk') hd (hI.2 u)⟩

end Langlands.Endoscopy.Cover
