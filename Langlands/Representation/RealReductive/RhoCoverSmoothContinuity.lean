import Langlands.Representation.RealReductive.CartanSubgroupExponential

/-! # Continuity in the lifted Cartan exponential coordinates -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Set _root_.Topology Langlands.LinearLieGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

private theorem cartanZeroExp_nhds (hR : R.IsConnectedRealPoints) (h𝔥 : R.IsCartanSubalgebra 𝔥)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (1 : R.cartanSubgroup 𝔥), ∀ g ∈ V,
      ∃ Y : R.cartanZeroLieAlgebra 𝔥, ‖Y‖ < ε ∧ R.cartanZeroExpToSubgroup hR h𝔥 Y = g := by
  obtain ⟨N, hN, hNexp⟩ := (R.isAbelianLieSubgroup_cartanRange hR h𝔥).exists_nhds ε hε
  let e (g : R.cartanSubgroup 𝔥) := R.zeroGroupUnitsEquiv (g : R.zeroGroup)
  have he : Continuous e := R.zeroGroupUnitsEquiv.continuous.comp continuous_subtype_val
  refine ⟨e ⁻¹' N, he.tendsto' 1 1 R.zeroGroupUnitsEquiv.map_one hN, ?_⟩
  intro g hg
  have hgH := (R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup 𝔥 _).mpr g.2
  obtain ⟨Y, hY, hYnorm, heY⟩ := hNexp (e g) hgH hg
  change R.zeroLieAlgebraInclusion Y ∈ 𝔥 at hY
  let X : R.cartanZeroLieAlgebra 𝔥 :=
    ⟨(Y : 𝔸), Submodule.mem_inf.mpr ⟨⟨⟨R.zeroLieAlgebraInclusion Y, hY⟩, rfl⟩, Y.2⟩⟩
  refine ⟨X, hYnorm, Subtype.ext (R.zeroGroupUnitsEquiv.injective ?_)⟩
  change R.zeroGroupUnitsEquiv (R.cartanZeroExp 𝔥 X) = e g
  exact (R.zeroGroupUnitsEquiv.apply_symm_apply _).trans heY.symm

/-- Smoothness in the lifted exponential coordinates implies continuity in the
subgroup topology of the ρ-cover. -/
theorem continuous_of_isRhoCoverSmoothOn (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ F) :
    Continuous F := by
  classical
  let L := R.rhoCover 𝔥 Φ
  let W := R.cartanZeroLieAlgebra 𝔥
  let E := R.cartanZeroExpToSubgroup hR h𝔥
  let z (Y : W) := Complex.exp (R.rhoFunctional 𝔥 Φ (R.cartanZeroToCartan 𝔥 Y))
  let ψ := R.rhoSquareCharacter 𝔥 Φ
  let p (x : L) : R.zeroGroup × ℂ := ((x.val.1 : R.zeroGroup), (x.val.2 : ℂ))
  let Fext := R.rhoCoverExtend 𝔥 Φ F
  let curve (x : L) := R.rhoCoverCurve 𝔥 Φ x.val
  have hp : Function.Injective p := by
    intro x y heq
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst heq))
      (Units.ext (congrArg Prod.snd heq)))
  have hext (x : L) : Fext (p x) = F x := by
    change (if h : ∃ y : L, p y = p x then F h.choose else 0) = F x
    split
    · rename_i h
      exact congrArg F (hp h.choose_spec)
    · rename_i h
      exact (h ⟨x, rfl⟩).elim
  have hE0 : E 0 = 1 := by
    apply Subtype.ext
    apply R.zeroGroupUnitsEquiv.injective
    change R.zeroGroupUnitsEquiv (R.zeroGroupUnitsEquiv.symm
      (R.isExpLieAlgebra_zeroGroupUnits.expG 0)) = R.zeroGroupUnitsEquiv 1
    rw [R.zeroGroupUnitsEquiv.apply_symm_apply, IsExpLieAlgebra.expG_zero, map_one]
  have hz0 : z 0 = 1 := by simp [z]
  have hcurve0 (x : L) : curve x 0 = p x := by
    change (((x.val.1 : R.zeroGroup) * ((E 0 : R.cartanSubgroup 𝔥) : R.zeroGroup)),
      (x.val.2 : ℂ) * z 0) = p x
    simp [p, hE0, hz0]
  have hc (x : L) : ContinuousAt (fun Y : W => Fext (curve x Y)) 0 :=
    (hF x (Set.mem_univ _)).continuousAt
  have hvalue (x : L) : Fext (curve x 0) = F x := (congrArg Fext (hcurve0 x)).trans (hext x)
  have hsq (x : L) : (x.val.2 : ℂ) ^ 2 = (ψ x.val.1 : ℂ) := by
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun t : ℂˣ => (t : ℂ)) x.2
  by_cases hzero : F = 0
  · rw [hzero]
    exact continuous_const
  obtain ⟨a, ha⟩ : ∃ a : L, F a ≠ 0 := by
    by_contra! h
    exact hzero (funext h)
  have hnonzero : ∀ᶠ Y : W in 𝓝 0, Fext (curve a Y) ≠ 0 :=
    (hc a).eventually (isOpen_ne.mem_nhds (show Fext (curve a 0) ≠ 0 by rwa [hvalue a]))
  have hnear : ∀ᶠ Y : W in 𝓝 0, z Y ^ 2 = (ψ (E Y) : ℂ) := by
    filter_upwards [hnonzero] with Y hY
    have hex : ∃ b : L, p b = curve a Y := by
      by_contra hn
      apply hY
      change (if h : ∃ b : L, p b = curve a Y then F h.choose else 0) = 0
      rw [dite_eq_right hn]
    obtain ⟨b, hb⟩ := hex
    have hfirst : b.val.1 = a.val.1 * E Y := Subtype.ext (congrArg Prod.fst hb)
    have hsecond : (b.val.2 : ℂ) = (a.val.2 : ℂ) * z Y := congrArg Prod.snd hb
    have h := hsq b
    rw [hfirst, hsecond, mul_pow, map_mul, Units.val_mul, ← hsq a] at h
    exact mul_left_cancel₀ (pow_ne_zero _ a.val.2.ne_zero) h
  have hz : Continuous z :=
    Complex.continuous_exp.comp ((R.rhoFunctional 𝔥 Φ).continuous_of_finiteDimensional.comp
      (R.cartanZeroToCartan 𝔥).continuous_of_finiteDimensional)
  have hzpos : ∀ᶠ Y : W in 𝓝 0, 0 < (z Y).re :=
    (Complex.continuous_re.comp hz).continuousAt.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds (by simp [hz0]))
  rw [continuous_iff_continuousAt]
  intro x
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ Y : W in 𝓝 0, dist (Fext (curve x Y)) (F x) < ε :=
    (hvalue x) ▸ (Metric.continuousAt_iff'.mp (hc x)) ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp (hnear.and (hzpos.and hsmall))
  obtain ⟨V, hV, hVexp⟩ := cartanZeroExp_nhds hR h𝔥 hδ
  have hfst : Continuous (fun y : L => x.val.1⁻¹ * y.val.1) :=
    continuous_const.mul continuous_subtype_val.fst
  have hV' : ∀ᶠ y : L in 𝓝 x, x.val.1⁻¹ * y.val.1 ∈ V :=
    hfst.tendsto' x 1 (inv_mul_cancel _) hV
  have hsnd : Continuous (fun y : L => (y.val.2 : ℂ) / (x.val.2 : ℂ)) :=
    (Units.continuous_val.comp continuous_subtype_val.snd).div_const _
  have hsnd' : ∀ᶠ y : L in 𝓝 x, 0 < ((y.val.2 : ℂ) / (x.val.2 : ℂ)).re :=
    (Complex.continuous_re.comp hsnd).continuousAt.eventually
      ((isOpen_lt continuous_const continuous_id).mem_nhds (by simp [x.val.2.ne_zero]))
  filter_upwards [hV', hsnd'] with y hy hypos
  obtain ⟨Y, hY, hE⟩ := hVexp _ hy
  obtain ⟨hzsq, hYpos, hdist⟩ := hδ' Y (by simpa [Metric.mem_ball, dist_zero_right] using hY)
  have heq₁ : y.val.1 = x.val.1 * E Y := by
    change E Y = x.val.1⁻¹ * y.val.1 at hE
    rw [hE, mul_inv_cancel_left]
  have heq₂ : ((y.val.2 : ℂ) / (x.val.2 : ℂ)) ^ 2 = z Y ^ 2 := by
    rw [div_pow, hsq y, hsq x, heq₁, map_mul, Units.val_mul,
      mul_div_cancel_left₀ _ (ψ x.val.1).ne_zero, ← hzsq]
  have heq₃ : (y.val.2 : ℂ) = (x.val.2 : ℂ) * z Y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq₂ with h | h
    · exact ((div_eq_iff x.val.2.ne_zero).mp h).trans (mul_comm _ _)
    · change 0 < ((y.val.2 : ℂ) / (x.val.2 : ℂ)).re at hypos
      rw [h, Complex.neg_re] at hypos
      linarith
  have hcurve : p y = curve x Y :=
    Prod.ext (congrArg (fun t : R.cartanSubgroup 𝔥 => (t : R.zeroGroup)) heq₁) heq₃
  rwa [← hcurve, hext] at hdist

end Langlands.RealReductive.RealReductiveGroup
