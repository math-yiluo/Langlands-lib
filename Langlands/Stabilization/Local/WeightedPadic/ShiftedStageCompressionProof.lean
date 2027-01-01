import Langlands.Stabilization.Local.WeightedPadic.ShiftedStageCompression
import Langlands.Stabilization.Local.WeightedPadic.StageCompressionProof
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeight

/-! # The test operator in the shifted compact picture -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open WeightedReal.RegularWeight TraceFormula.Ordinary.WeightedCharacter
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

namespace StageNormalization
open private points at_levi zero_phase from Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {P : SourceLevi X N} {L : SourceLevi X M} {Q : SourceLevi M N}
  {e : Weighted.HeightImage M.α ≃+ Λ} {d : Weighted.HeightImage N.α ≃+ Γ}
  {s : RealTorus Λ} {ν «μ» : RealTorus Γ} {τ : TemperedOmega.{u} N} {π : TemperedOmega.{u} M}

private theorem shifted_mem (B : InnerModel Q d τ ν π) (hc : SameComposite P L Q)
    (hr : RadicalProduct P L Q) (h : StageNormalization P L Q e d 0 ν ν)
    {pull : RealTorus Λ →+ RealTorus Γ} (hd : DualProjection (projectLinear Q d e) pull)
    (f : sections L e π s) :
    (fun x => (B.T (f.val x)).val 1) ∈ sections P d τ (ν + pull s) := by
  have outer (m) : inducingFactor L e s m = inducingFactor L e 0 m *
      phase (e ((Weighted.twistedHeight M.α).height m)) s := by
    rw [inducingFactor, inducingFactor, zero_phase, mul_one]
  have hm (m n) : inducingFactor L e s (m * n) = inducingFactor L e s m * inducingFactor L e s n := by
    rw [outer, outer, outer, h.mul, Weighted.twistedHeight_mul, map_add]
    simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ac_rfl
  have hp (n) (u : Q.L.chart.U) : inducingFactor L e s (Q.L.chart.i n * u.val) *
      inducingFactor Q d ν n = inducingFactor P d (ν + pull s) n := by
    have hi : projectLinear Q d e (d ((Weighted.twistedHeight N.α).height n)) =
        e ((Weighted.twistedHeight M.α).height (Q.L.chart.i n)) := by
      simp [projectLinear, Weighted.leviHeightLinear_point]
    rw [outer, Weighted.twistedHeight_mul, Weighted.twistedHeight_radical Q.L u, add_zero,
      mul_right_comm, h.composite n u, inducingFactor, inducingFactor, phase_add, hd, hi, mul_assoc]
  refine ⟨f.property.1.comp (fun v => (B.T v).val 1), ?_⟩
  intro n a x
  obtain ⟨u, hu, v, hv, he⟩ := (hr a.val).mp a.property
  let b : Q.L.chart.U := ⟨v, hv⟩
  have harg : P.L.chart.i n * a.val * x =
      L.L.chart.i (Q.L.chart.i n) * u * (L.L.chart.i v * x) := by
    rw [points hc, he, mul_assoc, mul_assoc, mul_assoc]
  change (B.T (f.val (P.L.chart.i n * a.val * x))).val 1 = _
  rw [harg, f.property.2 (Q.L.chart.i n) ⟨u, hu⟩, map_smul]
  change inducingFactor L e s (Q.L.chart.i n) •
    (B.T (π.π.representation (Q.L.chart.i n) (f.val (L.L.chart.i v * x)))).val 1 = _
  have hq := (B.T (f.val x)).property.2 n b 1
  rw [mul_one] at hq
  rw [B.translate, one_mul, at_levi B, hq, smul_smul, ← hm, smul_smul, hp n b]

set_option maxHeartbeats 1000000 in
private theorem integrated_shift (B : InnerModel Q d τ ν π) (hc : SameComposite P L Q)
    (hr : RadicalProduct P L Q) (h : StageNormalization P L Q e d 0 ν ν)
    {pull : RealTorus Λ →+ RealTorus Γ} (hd : DualProjection (projectLinear Q d e) pull)
    {R₁ I₁ R₂ I₂} (hR₁ : SameRestriction L e π R₁) (h₁ : Induces L e π R₁ I₁)
    (hR₂ : SameRestriction P d τ R₂) (h₂ : Induces P d τ R₂ I₂)
    (A : sections L e π 0 ≃ₗ[ℂ] sections P d τ 0)
    (hA : ∀ f k, k ∈ P.L.chart.K → (A f).val k = (B.T (f.val k)).val 1)
    (hK : P.L.chart.K = L.L.chart.K) (s : RealTorus Λ) (f : SchwartzBruhat (rationalPoints X.G)) (w) :
    A ((I₁.integrated X.D.dg s f).val w) =
      phase (e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))) s •
        (I₂.integrated X.D.dg (ν + pull s) f).val (A w) := by
  let t := ν + pull s
  have ha (g : sections L e π 0) (x) :
      (R₂ t (A g)).val x = (B.T ((R₁ s g).val x)).val 1 := by
    let a : sections P d τ t := ⟨_,shifted_mem B hc hr h hd (R₁ s g)⟩
    have eq : R₂ t (A g) = a := by
      apply StandardChart.extK
      intro k hk
      change (R₂ t (A g)).val k = (B.T ((R₁ s g).val k)).val 1
      rw [hR₂ t _ _ hk, hA _ k hk, hR₁ s g _ (hK ▸ hk)]
    exact congrArg (fun U => U.val x) eq
  have hρ (g) (f) : A (I₁.ρ s g f) = I₂.ρ t g (A f) := by
    apply (R₂ t).injective
    apply Subtype.ext
    funext x
    rw [ha, h₁.1, h₂.1, ha]
  let z := phase (e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))) s
  have ho (g) : A (I₁.origin s g) = z • I₂.origin t (A g) := by
    apply (R₂ t).injective
    apply Subtype.ext
    funext x
    obtain ⟨y, hy⟩ := ((rationalTwist X.α).right_bijective (P.L.chart.j 1)).2 (x * 1)
    have hw := h₂.2 t 1 (A g) x 1 y hy.symm
    rw [hc.2] at hy
    have hv := h₁.2 s 1 g x (Q.L.chart.j 1) y hy.symm
    simp only [map_one, Module.End.one_apply] at hv hw
    rw [ha, hv, map_smul, map_smul]
    change ((X.D.ω y : ℂ) * _ * _) •
        (B.T (π.π.representation (Q.L.chart.j 1) (π.A ((R₁ s g).val y)))).val 1 =
      z • (R₂ t (I₂.origin t (A g))).val x
    rw [B.twisted, hw, ha]
    have hor := h.origin
    simp only [twistedFactor, zero_phase, StandardChart.height_one, map_zero, show ∀ r : RealTorus Γ,
      phase (0 : Γ) r = 1 from fun _ => by simp [phase], mul_one] at hor
    simp only [twistedFactor, StandardChart.height_one, map_zero,
      show ∀ r : RealTorus Γ, phase (0 : Γ) r = 1 from fun _ => by simp [phase], mul_one,
      smul_smul, z, ← hor]
    congr 1
    ring
  let T := Character.finiteRankIntegratedAction X.D.dg (I₂.ρ t) (I₂.admissible t) f
  change A ((Character.finiteRankIntegratedAction X.D.dg (I₁.ρ s) (I₁.admissible s) f).val
      (I₁.origin s w)) = z • T.val (I₂.origin t (A w))
  rw [← map_smul, ← ho]
  unfold T
  rw [Character.finiteRankIntegratedAction_equivariant X.D.dg (I₁.ρ s)
    (I₁.admissible s) (I₂.ρ t) (I₂.admissible t) A hρ, FiniteRankEnd.conjugate_apply,
    A.symm_apply_apply]

end StageNormalization


set_option maxHeartbeats 1200000 in
theorem shiftedStageCompression : ShiftedStageCompressionStatement.{u,v,w,r} := by
  intro F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G τ π ν m
    hΛ hΓ hX pull hd K W V S S' hW hV
  obtain ⟨u₁, i₁⟩ := twistedInduction.{u,v,0} C.baseChart e π hX hΛ
  obtain ⟨u₂, i₂⟩ := twistedInduction.{u,w,0} G.A.baseChart d τ hX hΓ
  obtain ⟨R₁, hR₁⟩ := u₁.exists
  obtain ⟨I₁, hI₁⟩ := (i₁ _ hR₁).1.exists
  obtain ⟨R₂, hR₂⟩ := u₂.exists
  obtain ⟨I₂, hI₂⟩ := (i₂ _ hR₂).1.exists
  have hc := StageCompression.composite G C.A.base G.A.A.base
  obtain ⟨hu, hp⟩ := (compositeRadical hc G.base).2
  have hn := StageNormalization.of_roots e d ν hu hp
  obtain ⟨J, hJ, ht, _, _⟩ := twistedStages m hc G.base hn R₁ I₁ R₂ I₂ hI₁ hI₂
  obtain ⟨i, hi⟩ := StageCompression.fixed hW.2.1 hV.2.1 hW.1 hV.1 hΛ hΓ hX
    hR₁ hI₁ hR₂ hI₂ J ht
  have hK : G.A.baseChart.L.chart.K = C.baseChart.L.chart.K := by
    rw [RationalChambers.baseChart, G.compact]
  have hcompact (g k) (hk : k ∈ G.A.baseChart.L.chart.K) :
      (J g).val k = (m.T (g.val k)).val 1 := by
    rw [← hR₂ ν _ k hk, hJ, hR₁ 0 _ k (hK ▸ hk)]
  refine ⟨i, fun x k hk => ?_, fun s f U hU => ?_⟩
  · rw [hi, hcompact _ k (hK.symm ▸ hk)]
  let z := phase (e ((Weighted.twistedHeight M.α).height (Q.L.chart.j 1))) s
  let U' := i.symm.toLinearMap.comp (z • U.comp J.toLinearMap)
  refine ⟨U', ?_, fun x => ?_⟩
  · intro R₀ I hR hI
    have h₁ := u₁.unique hR hR₁
    subst R₀
    have h₂ := (i₁ _ hR₁).1.unique hI hI₁
    subst I
    apply LinearMap.ext
    intro x
    apply J.injective
    rw [StageNormalization.integrated_shift m hc G.base hn hd hR₁ hI₁ hR₂ hI₂ J hcompact hK,
      hU R₂ I₂ hR₂ hI₂, LinearMap.comp_apply, LinearMap.comp_apply, ← hi]
    simp [U', z]
  · simp [U', z, hi]

end Langlands.Stabilization.Local.WeightedPadic
