import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSectionCoordinates
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSectionOrbit
import Langlands.Representation.Archimedean.CoverInductionParameter
import Langlands.Representation.RealReductive.InductionSmoothing

/-! # Smooth extension of compactly supported data from the opposite radical -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Filter Function Set _root_.Topology
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "𝔤" => R.lieAlgebra
local notation "N" => P.coverNbar (MonoidHom.id G)
local notation "S" => P.inducingSubgroup
local notation "ι" => (fun g : G => ((R.toUnits g : 𝔸ˣ) : 𝔸))
local notation "π" => P.inducingRep σ ν

private theorem exists_covariant (f : N → σ.Space) :
    ∃ F : G → σ.Space,
      (∀ (g : G) (s : S), F (g * s) = π s⁻¹ (F g)) ∧
      (∀ n : N, F n = f n) ∧
      ∀ g : G, F g ≠ 0 → ∃ (n : N) (s : S), f n ≠ 0 ∧ g = n.val * s.val := by
  classical
  let j (p : N × S) := p.1.val * p.2.val
  let z (p : N × S) := π p.2⁻¹ (f p.1)
  have hj : Injective j := by
    rintro ⟨n,s⟩ ⟨m,t⟩ h
    change n.val * s.val = m.val * t.val at h
    have hn : n = m := by
      apply P.injective_oppositeCellMap
      apply QuotientGroup.eq.mpr
      have h' : n.val⁻¹ * m.val = s.val * t.val⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]
      rw [h']
      exact P.inducingSubgroup.mul_mem s.property (P.inducingSubgroup.inv_mem t.property)
    subst m
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  let F := Function.extend j z (fun _ => 0)
  have hjF (n : N) (s : S) : F (n.val * s.val) = π s⁻¹ (f n) :=
    hj.extend_apply _ _ (n,s)
  have hout (g : G) (h : g ∉ range j) : F g = 0 := by
    exact Function.extend_apply' z (fun _ => 0) g (show ¬∃ x, j x = g from h)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro g s
    by_cases h : g ∈ range j
    · obtain ⟨⟨n,t⟩,rfl⟩ := h
      change F (n.val * t.val * s.val) = π s⁻¹ (F (n.val * t.val))
      rw [mul_assoc, ← Subgroup.coe_mul, hjF, hjF, mul_inv_rev, map_mul]
      rfl
    · rw [hout _ h, map_zero]
      apply hout
      rintro ⟨⟨n,t⟩,ht⟩
      apply h
      refine ⟨(n,t * s⁻¹), ?_⟩
      change n.val * t.val = g * s.val at ht
      simp only [j, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, ht, mul_inv_cancel_right]
  · intro n
    simpa only [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self] using hjF n 1
  · intro g hg
    have h : g ∈ range j := by_contra fun h => hg (hout g h)
    obtain ⟨⟨n,t⟩,rfl⟩ := h
    exact ⟨n,t,fun hz => hg ((hjF n t).trans (by rw [hz, map_zero])),rfl⟩

variable {P σ ν}

private theorem smooth_on_cell {φ : 𝔸 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {v : σ.Space} (hv : v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet)
    {F : G → σ.Space}
    (hcov : ∀ (g : G) (s : S), F (g * s) = π s⁻¹ (F g))
    (hn : ∀ n : N, F n = φ (ι n) • v)
    (n : N) (s : S) :
    ContDiffAt ℝ ∞ (fun X : 𝔤 => F (n.val * s.val * R.exp X)) 0 := by
  obtain ⟨T,hT1,hT,hprod⟩ := P.exists_local_opposite_coordinates
  let y (X : 𝔤) := s.val * R.exp X * s.val⁻¹
  have hy : y 0 = 1 := by simp [y, R.exp_zero]
  have hιy : ContDiff ℝ ∞ (fun X => ι (y X)) := by
    simp only [y, map_mul, Units.val_mul, R.toUnits_exp, Langlands.LinearLieGroup.coe_expUnit]
    exact (contDiff_const.mul ((contDiff_exp 𝔸).comp
      R.lieAlgebra.toSubmodule.subtypeL.contDiff)).mul contDiff_const
  let z (X : 𝔤) := T (ι (y X))
  have hz : ContDiffAt ℝ ∞ z 0 :=
    (show ContDiffAt ℝ ∞ T (ι (y 0)) by simpa only [hy, map_one, Units.val_one] using hT).comp
      (f := fun X => ι (y X)) 0 hιy.contDiffAt
  have hz0 : z 0 = 0 := by simp only [z, hy, map_one, Units.val_one, hT1]
  let b (X : 𝔤) := P.oppositePair.nilradicalExpHomeomorph (z X).1
  let m (X : 𝔤) := P.zeroLevi.exp (z X).2.1
  let a (X : 𝔤) := (z X).2.2.1
  let u (X : 𝔤) := P.nilradicalExpHomeomorph (z X).2.2.2
  let r (X : 𝔤) : S :=
    ⟨_, P.mul_exp_mul_mem_inducingSubgroup (m X).2 (a X) (u X).2⟩
  have hφb : ContDiffAt ℝ ∞ (fun X => φ (ι (n.val * (b X).val))) 0 := by
    apply hφ.contDiffAt.comp
    simp only [b, map_mul, Units.val_mul, toUnits_nilradicalExpHomeomorph,
      Langlands.LinearLieGroup.coe_expUnit]
    exact contDiffAt_const.mul ((contDiff_exp 𝔸).contDiffAt.comp _
      (P.oppositePair.nilradical.subtypeL.contDiff.contDiffAt.comp _ hz.fst))
  have hm : ContDiffAt ℝ ∞ (fun X => σ.action (m X)⁻¹ v) 0 := by
    have h := contDiffAt_hilbertOrbit_exp hv 1
    simp only [one_mul] at h
    have h' : ContDiffAt ℝ ∞ (fun Y => σ.action (P.zeroLevi.exp Y) v) (-(z 0).2.1) := by
      simpa only [hz0, Prod.fst_zero, Prod.snd_zero, neg_zero] using h
    simpa only [m, P.zeroLevi.exp_neg, Function.comp_def] using
      h'.comp (f := fun X => -(z X).2.1) 0 hz.snd.fst.neg
  have ha : ContDiffAt ℝ ∞ (fun X => Complex.exp (-(ν (a X) + (P.rho (a X) : ℂ)))) 0 := by
    have hν : ContDiff ℝ ∞ (fun A : P.splitPart => ν A) :=
      (LinearMap.toContinuousLinearMap (ν : P.splitPart →ₗ[ℝ] ℂ)).contDiff
    have hρ : ContDiff ℝ ∞ (fun A : P.splitPart => (P.rho A : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (LinearMap.toContinuousLinearMap P.rho).contDiff
    exact ((hν.add hρ).neg.cexp.contDiffAt.comp _ hz.snd.snd.fst)
  have hmod := (π s⁻¹).restrictScalars ℝ |>.contDiff.contDiffAt.comp (0 : 𝔤)
      (ha.smul (hφb.smul hm))
  refine hmod.congr_of_eventuallyEq ?_
  have hc : Continuous y := (continuous_const.mul R.continuous_exp).mul continuous_const
  have ht : Tendsto y (𝓝 0) (𝓝 1) := hy ▸ hc.tendsto 0
  filter_upwards [ht.eventually hprod] with X hX
  change (b X).val * (r X).val = y X at hX
  have hmul : n.val * s.val * R.exp X = n.val * (b X).val * (r X).val * s.val := by
    rw [mul_assoc n.val (b X).val, hX]
    simp only [y, mul_assoc, inv_mul_cancel, mul_one]
  have hmem : n.val * (b X).val ∈ N :=
    Subgroup.mul_mem _ n.2 (P.coverNbar_id.symm ▸ (b X).2)
  rw [hmul, hcov, hcov, hn ⟨_, hmem⟩]
  have hr : π (r X)⁻¹ =
      Complex.exp (-(ν (a X) + (P.rho (a X) : ℂ))) • σ.action (m X)⁻¹ :=
    P.inducingRep_inv_mul_exp_mul σ ν (m X).2 (a X) (u X).2
  rw [hr, smul_apply, map_smul (σ.action (m X)⁻¹)]
  rfl

variable (P σ ν)

/-- Extend a smooth scalar function times one smooth vector from a translate of
the opposite radical, assuming compact support on the radical. -/
theorem exists_section_on_opposite (k : G) {φ : 𝔸 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport (fun n : N => φ (ι n)))
    {v : σ.Space} (hv : v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet) :
    ∃ F : P.normalizedInductionSmooth σ ν, ∀ n : N, F.val (k * n) = φ (ι n) • v := by
  have : IsClosed (S : Set G) := P.isClosed_inducingSubgroup
  obtain ⟨F,hcov,hn,hout⟩ := P.exists_covariant σ ν (fun n => φ (ι n) • v)
  let q : G → G ⧸ S := QuotientGroup.mk
  let C := P.oppositeCellMap '' tsupport (fun n : N => φ (ι n))
  have hC : IsClosed C := (hφc.image P.isOpenEmbedding_oppositeCellMap.continuous).isClosed
  have hzero (g : G) (hg : q g ∉ C) : F g = 0 := by
    by_contra h
    obtain ⟨n,s,he,rfl⟩ := hout g h
    apply hg
    refine ⟨n, subset_tsupport _ (show φ (ι n) ≠ 0 from fun e => he (by rw [e, zero_smul])), ?_⟩
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact s.2
  have hs (g : G) : ContDiffAt ℝ ∞ (fun X : 𝔤 => F (g * R.exp X)) 0 := by
    by_cases hg : q g ∈ C
    · obtain ⟨n,_,he⟩ := hg
      let s : S := ⟨_, QuotientGroup.eq.mp he⟩
      have h : g = n.val * s.val := (mul_inv_cancel_left _ _).symm
      rw [h]
      exact smooth_on_cell hφ hv hcov hn n s
    · have hcont : Continuous (fun X : 𝔤 => q (g * R.exp X)) :=
        QuotientGroup.continuous_mk.comp (continuous_const.mul R.continuous_exp)
      have ht : Tendsto (fun X : 𝔤 => q (g * R.exp X)) (𝓝 0) (𝓝 (q g)) := by
        simpa only [R.exp_zero, mul_one] using hcont.tendsto 0
      refine (contDiffAt_const (c := (0 : σ.Space))).congr_of_eventuallyEq ?_
      filter_upwards [ht.eventually (hC.isOpen_compl.mem_nhds hg)] with X hX
      exact hzero _ hX
  let f (g : G) := F (k⁻¹ * g)
  have hf : f ∈ P.normalizedInductionSmooth σ ν := by
    apply P.mem_normalizedInductionSmooth_of_covariant σ ν
    · apply R.isSmoothAlong_of_locally_comp_cover _ (isFiniteCentralCover_id G)
      intro g
      refine ⟨f, R.contMDiffAt_iff_contDiffAt_mul_exp.mpr ?_, EventuallyEq.rfl⟩
      simpa only [f, MonoidHom.id_apply, mul_assoc] using hs (k⁻¹ * g)
    · intro g s
      simp only [f, ← mul_assoc, hcov]
  exact ⟨⟨f,hf⟩, fun n => by simpa only [f, inv_mul_cancel_left] using hn n⟩

end Langlands.RealReductive.ParabolicPair
