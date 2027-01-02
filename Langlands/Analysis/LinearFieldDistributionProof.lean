import Langlands.Analysis.LinearFieldDistributionStatement
import Langlands.Analysis.LinearFieldElimination

/-! # Vanishing of eigendistributions by elimination and local annihilation -/

noncomputable section

namespace Langlands.Analysis

open Set Filter TopologicalSpace Distribution Module LinearField
open scoped ContDiff Distributions Topology

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {ι : Type v} [Fintype ι] {L : ι → End ℝ E} {z : ι → ℂ}

private theorem kills_derivative {F : E → E} {v : E → ℝ} (h : LinearField.Relation Ω L z F v)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (hT : ∀ y, Eigen L z y T)
    (hF : ∀ y ∈ Ω, y ∈ dsupport T → F y = 0) (x : E) (hx : x ∈ Ω) (hxT : x ∈ dsupport T) :
    v x = 0 := by
  let e := Module.finBasis ℝ E
  let p (i : Fin (finrank ℝ E)) (y : E) := e.coord i (F y)
  have hp (i) : LinearField.Bounded L (p i) := h.coords (e.coord i)
  have hz (i) : ∀ y ∈ Ω, y ∈ dsupport T → p i y = 0 := by
    intro y hy hyt; simp [p, hF y hy hyt]
  have ht : Refines L z x T T := ⟨hT x, hxT, fun _ _ h => h⟩
  obtain ⟨S, hs, hS⟩ := refineFamily (fun i => (hp i).smooth) ht
    (fun i => LinearField.clear hT hx hxT (hp i) (hz i))
  obtain ⟨b, hb, eb, hB⟩ := h.law
  suffices Kills x S b hb by rw [← eb, this.zero hs.ne, Complex.zero_im]
  unfold Annihilates at hS
  filter_upwards [hB x S hs.eigen, eventually_all.mpr hS] with U hu hU a ha
  obtain ⟨t, et, ht⟩ := hu a ha
  let d (i : Fin (finrank ℝ E)) : 𝓓(Ω, ℂ) :=
    ⟨fun y => fderiv ℝ a y (e i), (a.contDiff.fderiv_right (by simp)).clm_apply contDiff_const,
      a.hasCompactSupport.of_isClosed_subset isClosed_closure (tsupport_fderiv_apply_subset ℝ _),
      (tsupport_fderiv_apply_subset ℝ _).trans a.tsupport_subset⟩
  have eq : t = ∑ i, act (p i) (hp i).smooth (d i) := by
    apply TestFunction.ext; intro y
    let ev : 𝓓(Ω, ℂ) →+ ℂ := ⟨⟨fun a => a y, rfl⟩, fun _ _ => rfl⟩
    rw [et]
    change _ = ev _
    rw [map_sum]
    calc
      _ = fderiv ℝ a y (∑ i, e.repr (F y) i • e i) := by rw [e.sum_repr]
      _ = _ := by
        rw [map_sum]; apply Finset.sum_congr rfl; intro i _
        rw [map_smul, Complex.real_smul]; rfl
  rw [← ht, eq, map_sum]
  exact Finset.sum_eq_zero fun i _ => hU i (d i) ((tsupport_fderiv_apply_subset ℝ _).trans ha)

/-- An imaginary character on every point stabilizer excludes nonzero
joint eigendistributions for positively graded linear fields. -/
theorem linearFieldDistributionVanishing : LinearFieldDistributionVanishing.{u,v} := by
  intro E _ _ _ Ω ι _ L z T hgrad he hstab
  have hT (x : E) : Eigen L z x T := fun i => Eventually.of_forall fun _ a _ =>
    he i a (diffTest _ a) (fun _ => rfl)
  let Z : Set E := {x | x ∈ Ω ∧ x ∈ dsupport T}
  have hz : ¬ Z.Nonempty := by
    rintro ⟨y, hy⟩
    obtain ⟨F, v, h, hF, x, hx, hv⟩ := eliminate (Ω := Ω) Z Finset.univ
      (fun i => ⇑(L i)) (fun i _ => (z i).im) (fun i => LinearField.Relation.linear hgrad i)
      (by simp) (LinearField.Bounded.const 1) ⟨y, hy, one_ne_zero⟩
      (fun x hx _ => hstab x hx.1 hx.2)
    exact hv (kills_derivative h T hT (fun x hx h => hF x ⟨hx, h⟩) x hx.1 hx.2)
  have hv : IsVanishingOn T (Ω : Set E) := by
    apply isVanishingOn_of_locallyVanishing
    intro x hx
    obtain ⟨V, hV, ho, hv⟩ := (notMem_dsupport_iff x).mp
      (show x ∉ dsupport T from fun h => hz ⟨x, hx, h⟩)
    exact ⟨V, ho, hv, hV⟩
  exact ContinuousLinearMap.ext fun a => hv a a.tsupport_subset

end Langlands.Analysis
