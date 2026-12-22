import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFiber
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative
import Langlands.Representation.RealReductive.FrechetIntertwining

/-! # Transport of intertwining operators to an entire wall fiber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation

open Langlands.RealReductive _root_.MeasureTheory Filter
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} (a : w.Continuation σ μ)
  {H : P.splitPart} {s ν : P.ComplexDual}

private theorem affine_cancel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C D : V} {t : ℂ} (ht : t ≠ 1)
    (h : A + B = C + D) (h' : t • A + B = t • C + D) : B = D := by
  have he : (t - 1) • A = (t - 1) • C := by
    rw [sub_smul, sub_smul, one_smul, one_smul]
    calc
      _ = (t • A + B) - (A + B) := by abel
      _ = (t • C + D) - (C + D) := by rw [h, h']
      _ = _ := by abel
  have hc := congrArg ((t - 1)⁻¹ • ·) he
  rw [inv_smul_smul₀ (sub_ne_zero.mpr ht), inv_smul_smul₀ (sub_ne_zero.mpr ht)] at hc
  rw [hc] at h
  exact add_left_cancel h

private theorem infinitesimal_picture (hσ : σ.IsUnitary) (s ν : P.ComplexDual)
    (X : R.lieAlgebra) (F : P.normalizedInductionSmooth σ ν) :
    let A := inPicture ν (w.parameter ν) (a.value s)
    A (indDerivativeVariation σ ν X F (s - ν) + indDerivative σ ν X F) =
      indDerivativeVariation (w.act σ) (w.parameter ν) X (A F) (w.parameterEquiv (s - ν)) +
        indDerivative (w.act σ) (w.parameter ν) X (A F) := by
  intro A
  have hm := map_indDerivative σ s (w.act σ) (w.parameter s) hσ
    (fun g => hσ (w.levi g)) (a.value s) (a.continuous_value s) X (flatTransport σ ν s F)
  have he : a.value s (flatTransport σ ν s F) =
      flatTransport (w.act σ) (w.parameter ν) (w.parameter s) (A F) := by
    simp only [A, inPicture_apply, flatTransport_trans, flatTransport_self]
  rw [indDerivative_flatTransport, he, indDerivative_flatTransport] at hm
  rw [map_sub w.parameterEquiv, parameterEquiv_apply, parameterEquiv_apply]
  change flatTransport (w.act σ) (w.parameter s) (w.parameter ν)
    (a.value s (flatTransport σ ν s (indDerivativeVariation σ ν X F (s - ν) +
      indDerivative σ ν X F))) = _
  rw [hm, flatTransport_trans, flatTransport_self]

private theorem second_point (hs : s ∈ a.domain) (ν : P.ComplexDual) :
    ∃ t : ℂ, t ≠ 1 ∧ ν + t • (s - ν) ∈ a.domain := by
  have hc : Continuous fun t : ℂ => ν + t • (s - ν) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ν + (1 : ℂ) • (s - ν) ∈ a.domain := by
    rw [one_smul, show ν + (s - ν) = s by abel]
    exact hs
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 1, ν + t • (s - ν) ∈ a.domain :=
    mem_nhdsWithin_of_mem_nhds ((a.isOpen_domain.preimage hc).mem_nhds he)
  exact (eventually_mem_nhdsWithin.and ht).exists

private theorem map_derivative (hσ : σ.IsUnitary) (hw : w.HeightAlong H) (he : s H = ν H)
    (hs : s ∈ a.domain) (X : R.lieAlgebra) (F : P.normalizedInductionSmooth σ ν) :
    let A := inPicture ν (w.parameter ν) (a.value s)
    A (indDerivative σ ν X F) = indDerivative (w.act σ) (w.parameter ν) X (A F) := by
  obtain ⟨t, ht, hr⟩ := a.second_point hs ν
  have hh : (ν + t • (s - ν)) H = s H := by
    change P.wallEval H (ν + t • (s - ν)) = P.wallEval H s
    rw [map_add, map_smul, map_sub, show P.wallEval H s = P.wallEval H ν from he,
      sub_self, smul_zero, add_zero]
  have h₁ := a.infinitesimal_picture hσ s ν X F
  have h₂ := a.infinitesimal_picture hσ (ν + t • (s - ν)) ν X F
  dsimp only at h₁ h₂
  rw [a.inPicture_eq_of_wall a hw hh hr hs,
    show ν + t • (s - ν) - ν = t • (s - ν) by abel] at h₂
  simp only [map_smul, map_add] at h₂
  rw [map_add] at h₁
  exact affine_cancel ht h₁ h₂

attribute [local instance high] ParabolicPair.smoothInductionTopology

theorem continuous_picture (hσ : σ.IsUnitary) (s ν : P.ComplexDual) :
    Continuous[P.smoothInductionTopology σ ν,
      Q.smoothInductionTopology (w.act σ) (w.parameter ν)]
      (inPicture ν (w.parameter ν) (a.value s)) := by
  have hc : Continuous (a.value s) := a.continuous_value s
  exact (continuous_flatTransport (w.act σ) (w.parameter s) (w.parameter ν)
    (fun g => hσ (w.levi g))).comp
    (hc.comp (continuous_flatTransport σ ν s hσ))

/-- Read the operator at a regular point `s` as an intertwiner at any point
of the same wall fiber, whether or not that point lies in the regular domain. -/
def onFiber (hσ : σ.IsUnitary) (hw : w.HeightAlong H) (he : s H = ν H)
    (hs : s ∈ a.domain) : w.Operator σ ν where
  toLinearMap := inPicture ν (w.parameter ν) (a.value s)
  isIntertwining' g := by
    let π := P.smoothInductionFrechet σ ν hσ
    have hτ : (w.act σ).IsUnitary := fun m => hσ (w.levi m)
    let τ := Q.smoothInductionFrechet (w.act σ) (w.parameter ν) hτ
    let T : π.Space →L[ℂ] τ.Space :=
      ⟨inPicture ν (w.parameter ν) (a.value s), a.continuous_picture hσ s ν⟩
    have hd : IntertwinesLieFrechet R T := by
      intro X F
      refine ⟨indDerivative σ ν X F, P.hasLieDerivative_smoothInduction σ ν hσ X F, ?_⟩
      have ht : T (indDerivative σ ν X F) =
          indDerivative (w.act σ) (w.parameter ν) X (T F) := a.map_derivative hσ hw he hs X F
      rw [ht]
      exact Q.hasLieDerivative_smoothInduction (w.act σ) (w.parameter ν) hτ X (T F)
    exact LinearMap.ext (hd.equivariant (inPicture_ind ν (w.parameter ν) (a.value s)) g)

theorem inPicture_onFiber (hσ : σ.IsUnitary) (hw : w.HeightAlong H) (he : s H = ν H)
    (hs : s ∈ a.domain) (x : P.ComplexDual) (y : Q.ComplexDual) :
    inPicture x y (a.onFiber hσ hw he hs) = inPicture x y (a.value s) := by
  apply LinearMap.ext
  intro F
  rw [inPicture_apply]
  change flatTransport _ _ _ (inPicture ν (w.parameter ν) (a.value s)
    (flatTransport σ x ν F)) = _
  simp only [inPicture_apply, flatTransport_trans]

theorem onFiber_eq (hσ : σ.IsUnitary) (hw : w.HeightAlong H) (he : s H = ν H)
    (hs : s ∈ a.domain) (hν : ν ∈ a.domain) :
    a.onFiber hσ hw he hs = a.value ν := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  change inPicture ν (w.parameter ν) (a.value s) F = a.value ν F
  rw [a.inPicture_eq_of_wall a hw he hs hν, inPicture_base]

theorem continuous_onFiber (hσ : σ.IsUnitary) (hw : w.HeightAlong H) (he : s H = ν H)
    (hs : s ∈ a.domain) : w.SmoothContinuous (a.onFiber hσ hw he hs) :=
  a.continuous_picture hσ s ν

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation
