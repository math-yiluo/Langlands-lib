import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPlancherel
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Meromorphic.Order

/-! # Continuation of adjointness by reflection in the imaginary axis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean
open Filter Function _root_.Topology Set
open scoped _root_.Topology ComplexConjugate _root_.InnerProductSpace

universe u v b c

private theorem analytic_conj {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f (conj x)) :
    AnalyticAt ℂ (conj ∘ f ∘ conj) x := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(Complex.continuous_conj.tendsto x).eventually hf] with z hz
  exact differentiableAt_conj_conj_iff.mpr hz

theorem meromorphic_reflect {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f (-conj x)) :
    MeromorphicAt (fun z => conj (f (-conj z))) x := by
  have h : MeromorphicAt f (conj (-x)) := by simpa using hf
  obtain ⟨n, hn⟩ := h
  have hc := analytic_conj (x := -x) hn
  have hm : MeromorphicAt (conj ∘ f ∘ conj) (-x) := by
    refine ⟨n, ?_⟩
    simpa only [Function.comp_def, smul_eq_mul, map_mul, map_pow, map_sub, starRingEnd_self_apply] using hc
  simpa only [Function.comp_def, map_neg] using
    hm.comp_analyticAt (g := fun z : ℂ => -z) (x := x) (by fun_prop)

theorem eq_reflect_of_meromorphic {f g : ℂ → ℂ} {x z : ℂ}
    (hf : ∀ t, MeromorphicAt f t) (hg : ∀ t, MeromorphicAt g t)
    (he : ∀ᶠ t in 𝓝[≠] x, f t = conj (g (-conj t)))
    (hc : ContinuousAt f z) (hd : ContinuousAt g (-conj z)) :
    f z = conj (g (-conj z)) := by
  let r := fun t : ℂ => conj (g (-conj t))
  have hm : MeromorphicOn (fun t => f t - r t) univ :=
    fun t _ => (hf t).sub (meromorphic_reflect (hg _))
  have ho : meromorphicOrderAt (fun t => f t - r t) x = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [he] with t ht using sub_eq_zero.mpr ht
  have he' : f =ᶠ[𝓝[≠] z] r := by
    have hu := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ x) (mem_univ z) ho
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hu] with t ht using sub_eq_zero.mp ht
  have hr : ContinuousAt r z := Complex.continuous_conj.continuousAt.comp
    (hd.comp (f := fun t : ℂ => -conj t) (by fun_prop))
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((hr.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {a t z : ℂ}

/-- Pair the forward operator at `z` with the reverse operator at `-conj z`,
using flat sections and compact Hilbert norms. -/
def ReflectedPairing (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))) (z : ℂ) : Prop :=
  ∀ x y, Paired (P.normalizedInductionEmbed σ x) (Q.normalizedInductionEmbed τ y)
    (inPicture x y (A z)) (inPicture y x (B (-conj z)))

/-- All smooth inputs give meromorphic Hilbert coefficients. -/
def MeromorphicTests (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) : Prop :=
  ∀ x y F L z, MeromorphicAt (pictureCoefficient x y A F L) z

/-- Simultaneous continuity of all these scalar tests at a given parameter. -/
def ContinuousTestsAt (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) (z : ℂ) : Prop :=
  ∀ x y F L, ContinuousAt (pictureCoefficient x y A F L) z

theorem ReflectedPairing.propagate (hA : MeromorphicTests A) (hB : MeromorphicTests B)
    (h : ∀ᶠ w in 𝓝[≠] t, ReflectedPairing A B w)
    (hc : ContinuousTestsAt A z) (hd : ContinuousTestsAt B (-conj z)) : ReflectedPairing A B z := by
  intro x y F D
  let L := innerSL ℂ (Q.normalizedInductionEmbed τ y D)
  let M := innerSL ℂ (P.normalizedInductionEmbed σ x F)
  have he : ∀ᶠ w in 𝓝[≠] t, pictureCoefficient x y A F L w =
      conj (pictureCoefficient y x B D M (-conj w)) := by
    filter_upwards [h] with w hw
    exact (inner_conj_symm _ _).symm.trans (congrArg (conj : ℂ → ℂ) (hw x y F D))
  have he' := eq_reflect_of_meromorphic (hA x y F L) (hB y x D M) he
    (hc x y F L) (hd y x D M)
  exact (inner_conj_symm _ _).symm.trans ((congrArg (conj : ℂ → ℂ) he').trans
    (starRingEnd_self_apply _))

private theorem reflect_fixed (h : z.re = 0) : -conj z = z := by
  apply Complex.ext <;> simp [h]

theorem ReflectedPairing.paired (h : ReflectedPairing A B z) (hz : z.re = 0) :
    Paired (P.normalizedInductionEmbed σ (p z)) (Q.normalizedInductionEmbed τ (q z))
      (A z).toLinearMap (B z).toLinearMap := by
  intro F D
  have he := h (p z) (q z) F D
  rw [reflect_fixed hz, inPicture_base, inPicture_base] at he
  exact he

theorem adjointAlong_of_reflected (ha : a.re = 0) (hA : MeromorphicTests A)
    (hB : MeromorphicTests B) (h : ∀ᶠ w in 𝓝[≠] t, ReflectedPairing A B w)
    (hc : ∀ᶠ z in 𝓝[≠] a, ContinuousTestsAt A z)
    (hd : ∀ᶠ z in 𝓝[≠] a, ContinuousTestsAt B z) : AdjointAlong A B a := by
  have hv : ∀ᶠ z in vertical a, z.re = 0 := by
    apply eventually_map.mpr
    exact Eventually.of_forall fun r => by simp [ha]
  filter_upwards [hv, hc.filter_mono (vertical_le a), hd.filter_mono (vertical_le a)] with z hz hu hv'
  exact (ReflectedPairing.propagate hA hB h hu (by rwa [reflect_fixed hz])).paired hz

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
