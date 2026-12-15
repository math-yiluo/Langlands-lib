import Langlands.Shimura.Unitary.HarrisClozelJointTrace
import Langlands.TraceFormula.MultiPlace.FiniteProductIntegration

/-! # Detection by integrated product tests -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
  Langlands.TraceFormula.MultiPlace

namespace Langlands.Shimura.HarrisClozel

variable {ι G E : Type} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Coordinate action of a representation of a finite power. -/
def coordinateAction (π : (ι → G) →* (E →L[ℂ] E)) (i : ι) : G →* (E →L[ℂ] E) :=
  π.comp (MonoidHom.mulSingle (fun _ : ι => G) i)

variable (π : (ι → G) →* (E →L[ℂ] E))

omit [CompleteSpace E] in
private theorem joint_coordinates {n : ℕ} (e : Fin n ≃ ι) (hi : IsTopologicallyIrreducible π) :
    JointlyIrreducible (fun j => coordinateAction π (e j)) := by
  intro Q hq h
  apply hi.2 Q hq
  have ha (s : Finset ι) (z : ι → G) (hz : ∀ i ∉ s, z i = 1) : ∀ x ∈ Q, π z x ∈ Q := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      have he : z = 1 := funext fun i => hz i (by simp)
      simp [he]
    | @insert i s _ ih =>
      let w := Function.update z i 1
      have he : z = Pi.mulSingle i (z i) * w := by
        funext j
        by_cases hji : j = i
        · subst j; simp [w]
        · simp [w, hji]
      have hw (j : ι) (hj : j ∉ s) : w j = 1 := by
        by_cases hji : j = i
        · simp [w, hji]
        · simpa [w, hji] using hz j (by simp [hj, hji])
      intro x hx
      rw [he, map_mul]
      have h' := h (e.symm i) (z i) _ (ih w hw x hx)
      simp only [e.apply_symm_apply] at h'
      exact h'
  exact fun z => ha Finset.univ z (by simp)

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : ι → Measure G) [∀ i, SigmaFinite (μ i)] (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hc : ∀ x, Continuous (fun g => π g x)) (f : ι → G → ℂ)

/-- Integrated test in a single coordinate of a finite power. -/
def coordinateTest (i : ι) : E →L[ℂ] E :=
  integrate (μ i) (coordinateAction π i) (fun g => hn (Pi.mulSingle i g))
    (fun x => ((hc x).comp (continuous_mulSingle i)).aestronglyMeasurable) (f i)

private theorem ordered_integral {n : ℕ} (e : Fin n ≃ ι) :
    integrate (Measure.pi μ) π hn (fun x => (hc x).aestronglyMeasurable)
      (fun z => ∏ i, f i (z i)) =
    ((List.finRange n).map fun j => coordinateTest π μ hn hc f (e j)).prod := by
  let D : (Fin n → G) ≃ₜ* (ι → G) :=
    { toFun := fun z i => z (e.symm i)
      invFun := fun z j => z (e j)
      left_inv := by intro z; ext j; simp
      right_inv := by intro z; ext i; simp
      map_mul' := by intros; rfl
      continuous_toFun := continuous_pi fun i => continuous_apply _
      continuous_invFun := continuous_pi fun j => continuous_apply _ }
  have hD : Measure.map D (Measure.pi (fun j => μ (e j))) = Measure.pi μ := by
    have he : ⇑D = ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => G) e) := by
      funext z i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      change z (e.symm (e j)) = z j
      rw [e.symm_apply_apply]
    rw [he]
    exact (measurePreserving_piCongrLeft μ e).map_eq
  have hf : (fun z : ι → G => ∏ i, f i (z i)) ∘ D =
      fun z => ∏ j, f (e j) (z j) := by
    funext z
    rw [Function.comp_apply, ← e.prod_comp]
    simp [D]
  rw [integrate_equiv D _ _ hD π hn hc, hf]
  refine (integrate_finProduct n (fun _ => G) (fun j => μ (e j)) (π.comp D.toMonoidHom)
    (fun z => hn (D z)) (fun x => (hc x).comp D.continuous) (fun j => f (e j))).trans ?_
  congr 2
  funext j
  have he : (π.comp D.toMonoidHom).comp (MonoidHom.mulSingle (fun _ => G) j) =
      coordinateAction π (e j) := by
    ext1 g
    change π (D (Pi.mulSingle j g)) = π (Pi.mulSingle (e j) g)
    apply congrArg π
    funext i
    change (Pi.mulSingle j g : Fin n → G) (e.symm i) = (Pi.mulSingle (e j) g : ι → G) i
    by_cases hij : i = e j
    · subst i; simp
    · rw [Pi.mulSingle_eq_of_ne (mt e.symm_apply_eq.mp hij), Pi.mulSingle_eq_of_ne hij]
  unfold coordinateTest
  exact integrate_congr_action _ _ _ _ _ he _ _ _

/-- Product detection for an irreducible unitary representation of a finite power. -/
theorem integrated_product_trace_ne (hi : IsTopologicallyIrreducible π)
    (Y : E →L[ℂ] E) (hy : Function.Bijective Y)
    (ho : ∀ i, Nonempty (TwistedOccurrence (coordinateAction π i) (coordinateTest π μ hn hc f i) Y)) :
    let T := integrate (Measure.pi μ) π hn (fun x => (hc x).aestronglyMeasurable)
      (fun z => ∏ i, f i (z i))
    IsTraceClass T ∧ operatorTrace (T.comp Y) ≠ 0 := by
  let e := (Fintype.equivFin ι).symm
  let ρ := fun j => coordinateAction π (e j)
  have hu (j) (g : G) (x y : E) : inner ℂ (ρ j g x) (ρ j g y) = inner ℂ x y :=
    (show E →ₗᵢ[ℂ] E from ⟨(ρ j g).toLinearMap, hn (Pi.mulSingle (e j) g)⟩).inner_map_map x y
  have hcom (i j) (h : i ≠ j) (g a : G) : Commute (ρ i g) (ρ j a) := by
    change Commute (π (Pi.mulSingle (e i) g)) (π (Pi.mulSingle (e j) a))
    apply Commute.map _ π
    apply Pi.mulSingle_commute (e.injective.ne h)
  have hX (i j) (h : i ≠ j) (a : G) : Commute (coordinateTest π μ hn hc f (e i)) (ρ j a) :=
    (commute_integrate _ _ _ _ _ (fun g => (hcom i j h g a).symm) _).symm
  have hnz : Y ≠ 0 := by
    let _ := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    intro hz
    exact hx (hy.injective (by rw [hz]; rfl))
  obtain ⟨ht, htr⟩ := (joint_coordinates π e hi).trace_ne hu hcom
    (fun i => coordinateTest π μ hn hc f (e i)) hX Y hnz (fun i => ho (e i))
  let U := ContinuousLinearEquiv.ofBijective Y (LinearMap.ker_eq_bot.mpr hy.1)
    (LinearMap.range_eq_top.mpr hy.2)
  have cancel (B : E →L[ℂ] E) : (B * Y).comp U.symm.toContinuousLinearMap = B := by
    ext1 x
    exact congrArg B (U.apply_symm_apply x)
  dsimp only
  rw [ordered_integral π μ hn hc f e]
  have h := isTraceClass_precomp _ U.symm.toContinuousLinearMap ht
  rw [cancel] at h
  exact ⟨h, htr⟩

end Langlands.Shimura.HarrisClozel
