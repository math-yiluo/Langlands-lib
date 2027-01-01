import Langlands.Stabilization.Descent.NonstandardNilpotent

/-! # Transfer of tests supported off the nilpotent cone -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.Nonstandard MeasureTheory
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie ContDiff _root_.Topology
open scoped _root_.CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B}

private theorem smooth_mul {u w : A.lie → ℂ} (hu : u ∈ smooth v A) (hw : w ∈ smooth v A) :
    u * w ∈ smooth v A := by
  cases v with
  | inl v => exact fun n p h => (hu n p h).mul (hw n p h)
  | inr v => exact IsLocallyConstant.comp₂ hu hw (· * ·)

private structure Cutoff where
  val : ℝ → ℂ
  smooth : ContDiff ℝ ∞ val
  near : ∀ᶠ z in 𝓝 (0 : ℝ), val z = 0

private theorem cutoff_exists (S : Set ℝ) (hS : IsCompact S) (h : 0 ∉ S) :
    ∃ χ : Cutoff, ∀ z ∈ S, χ.val z = 1 := by
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds h)
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ := fun x : ℝ => 1 - (b x : ℂ)
  have hc : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hn : ∀ᶠ z in 𝓝 (0 : ℝ), χ z = 0 := by
    filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    simp [χ, hz]
  refine ⟨⟨χ, hc, hn⟩, fun z hz => ?_⟩
  have hd : r ≤ dist z 0 := le_of_not_gt fun hlt => hrS (Metric.mem_ball.mpr hlt) hz
  change χ z = 1
  simp [χ, b.zero_of_le_dist hd]

private def cut (p : NilParameter A) (χ : Cutoff) (f : tests A) : tests A :=
  ⟨(χ.val ∘ p.val) * f.val, smooth_mul (p.pullback χ.val χ.smooth χ.near) f.property.1,
    f.property.2.mul_left⟩

private theorem cut_off (p : NilParameter A) (χ : Cutoff) (f : tests A) :
    Disjoint (tsupport (cut p χ f).val) (nilCone A) := by
  apply Set.disjoint_left.mpr
  intro X hx hnil
  have hn : ∀ᶠ z in 𝓝 (p.val X), χ.val z = 0 := by
    rw [(p.vanishes X).mpr hnil]
    exact χ.near
  apply (show X ∉ tsupport (cut p χ f).val from ?_) hx
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [p.continuous.continuousAt.eventually hn] with Y hY
  change χ.val (p.val Y) * f.val Y = 0
  rw [hY, zero_mul]

private theorem cut_self (p : NilParameter A) (f : tests A)
    (h : Disjoint (tsupport f.val) (nilCone A)) : ∃ χ : Cutoff, cut p χ f = f := by
  have hk : IsCompact (tsupport f.val) := f.property.2
  have h0 : 0 ∉ p.val '' tsupport f.val := by
    rintro ⟨X, hX, h0⟩
    exact Set.disjoint_left.mp h hX ((p.vanishes X).mp h0)
  obtain ⟨χ, hχ⟩ := cutoff_exists _ (hk.image p.continuous) h0
  refine ⟨χ, Subtype.ext (funext fun X => ?_)⟩
  change χ.val (p.val X) * f.val X = f.val X
  by_cases hx : f.val X = 0
  · rw [hx, mul_zero]
  · rw [hχ _ ⟨X, subset_tsupport _ hx, rfl⟩, one_mul]

private theorem orbit_cut {X : A.lie} (O : Orbit dg X) (p : NilParameter A)
    (χ : Cutoff) (f : tests A) (c : ℝ) (h : ∀ g : rationalPoints A.group, p.val (g • X) = c) :
    O.value (cut p χ f) = χ.val c * O.value f := by
  have he : ActionOrbital.orbitFunction (rationalPoints A.group) X (cut p χ f).val =
      fun y => χ.val c * ActionOrbital.orbitFunction (rationalPoints A.group) X f.val y := by
    funext y
    induction y using Quotient.inductionOn with
    | h g =>
      change χ.val (p.val (g⁻¹ • X)) * f.val (g⁻¹ • X) = χ.val c * f.val (g⁻¹ • X)
      rw [h]
  unfold Orbit.value ActionOrbital.orbitalIntegral
  rw [he, integral_const_mul, mul_left_comm]

private theorem matches_cut {p : NilParameter A} {q : NilParameter B}
    (hpq : CommonParameter T dg dh p q) (χ : Cutoff) {f : tests A} {g : tests B}
    (h : Matches T dg dh f g) : Matches T dg dh (cut p χ f) (cut q χ g) := by
  intro r
  obtain ⟨c, hp, hq⟩ := hpq r
  calc
    _ = χ.val c * r.left.sum f := by
      rw [Family.sum, Family.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => orbit_cut _ p χ f c (hp i))
    _ = χ.val c * r.right.sum g := by rw [h r]
    _ = _ := by
      rw [Family.sum, Family.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (orbit_cut _ q χ g c (hq i)).symm)

variable {D : Data T dg dh} {e : D.left.Q ≃ₗ[ℂ] D.right.Q}

private theorem off_left {p : NilParameter A} {q : NilParameter B}
    (hpq : CommonParameter T dg dh p q) (he : D.Identifies e) (f : tests A)
    (hf : Disjoint (tsupport f.val) (nilCone A)) :
    ∃ g : tests B, Disjoint (tsupport g.val) (nilCone B) ∧ Matches T dg dh f g := by
  obtain ⟨g, hg⟩ := D.right.kernel.mkQ_surjective (e (D.left.classOf f))
  obtain ⟨χ, hχ⟩ := cut_self p f hf
  have h := matches_cut hpq χ ((he f g).mp hg.symm)
  rw [hχ] at h
  exact ⟨_, cut_off q χ g, h⟩

private theorem off_right {p : NilParameter A} {q : NilParameter B}
    (hpq : CommonParameter T dg dh p q) (he : D.Identifies e) (g : tests B)
    (hg : Disjoint (tsupport g.val) (nilCone B)) :
    ∃ f : tests A, Disjoint (tsupport f.val) (nilCone A) ∧ Matches T dg dh f g := by
  obtain ⟨f, hf⟩ := D.left.kernel.mkQ_surjective (e.symm (D.right.classOf g))
  obtain ⟨χ, hχ⟩ := cut_self q g hg
  have h := matches_cut hpq χ ((he f g).mp (e.eq_symm_apply.mp hf))
  rw [hχ] at h
  exact ⟨_, cut_off p χ f, h⟩

private def nilEquiv {p : NilParameter A} {q : NilParameter B}
    (hpq : CommonParameter T dg dh p q) (he : D.Identifies e) :
    nilDual (A := A) D.left.classOf ≃ₗ[ℂ] nilDual (A := B) D.right.classOf where
  toFun d := ⟨d.val.comp e.symm.toLinearMap, by
    intro g hg
    obtain ⟨f, hf, hfg⟩ := off_right hpq he g hg
    change d.val (e.symm (D.right.classOf g)) = 0
    rw [← (he f g).mpr hfg, e.symm_apply_apply]
    exact d.property f hf⟩
  invFun d := ⟨d.val.comp e.toLinearMap, by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := off_left hpq he f hf
    change d.val (e (D.left.classOf f)) = 0
    rw [(he f g).mpr hfg]
    exact d.property g hg⟩
  left_inv d := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact congrArg d.val (e.symm_apply_apply x)
  right_inv d := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    exact congrArg d.val (e.apply_symm_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A common parameter lets matching preserve support away from the cones
in both directions and determines the induced equivalence on `nilDual`. -/
theorem nonstandardNilpotent : NonstandardNilpotentStatement := by
  intro F _ _ v A B T dg dh D p q hpq e he
  refine ⟨off_left hpq he, off_right hpq he, nilEquiv hpq he, ?_, ?_⟩
  · intro d f g h
    exact congrArg d.val (e.eq_symm_apply.mpr ((he f g).mpr h))
  · intro E hE
    apply LinearEquiv.ext
    intro d
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    obtain ⟨g, rfl⟩ := D.right.kernel.mkQ_surjective y
    obtain ⟨f, hf⟩ := D.left.kernel.mkQ_surjective (e.symm (D.right.classOf g))
    have hfg := (he f g).mp (e.eq_symm_apply.mp hf)
    exact (hE d f g hfg).symm.trans (congrArg d.val hf)

end Langlands.Stabilization.Descent.Nonstandard.Local
