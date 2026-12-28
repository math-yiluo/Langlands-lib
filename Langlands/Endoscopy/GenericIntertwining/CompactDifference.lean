import Langlands.Endoscopy.GenericIntertwining.BlockCompactJacquet
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction

/-! # Compact differences on a line of unramified twists -/

noncomputable section
open Filter MeasureTheory Topology
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

namespace Langlands.Endoscopy.GenericIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {K : Subgroup G}

omit [LocallyCompactSpace G] in
/-- Choose a parabolic factor constant on each coset `gK`.
This needs no triviality of a height on the overlap. -/
theorem Parabolic.locallyConstant_factor (ho : IsOpen (K : Set G))
    (hi : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val) :
    ∃ p : G → D.P, IsLocallyConstant p ∧ ∀ g : G, (p g : G)⁻¹ * g ∈ K := by
  have hp (x : G ⧸ K) : ∃ p : D.P, ((p : G) : G ⧸ K) = x := by
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨p,k,rfl⟩ := hi g
      exact ⟨p, QuotientGroup.eq.mpr (by simp)⟩
  choose p he using hp
  refine ⟨fun g => p (g : G ⧸ K), ?_, fun g => QuotientGroup.eq.mp (he _)⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have h : ContinuousAt (fun x => g⁻¹ * x) g := by fun_prop
  filter_upwards [h.preimage_mem_nhds (ho.mem_nhds (show g⁻¹ * g ∈ K by simp))] with x hx
  exact congrArg p (QuotientGroup.eq.mpr hx).symm

/-- Right translate minus the original section. -/
def Parabolic.difference (D : Parabolic G) (σ : Representation ℂ D.M V)
    (g : G) (f : D.sections σ) : D.sections σ := D.ind σ g f - f

theorem Parabolic.difference_eval (σ : Representation ℂ D.M V)
    (g : G) (f : D.sections σ) (x : G) :
    D.eval σ (D.difference σ g f) x = D.eval σ f (x * g) - D.eval σ f x := rfl

namespace JacquetCell.Continues

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {c : JacquetCell U}
    {χ : U →* ℂˣ} {ω : Module.Dual ℂ V} {S B : Set ℂ}
    {ι : Type*} [Fintype ι] {H : D.M →* Multiplicative (ι → ℤ)}
    {q : ℝ} {s : ℂ → ι → ℂ} {π : Representation ℂ D.M V}

variable {τ : ℂ → Representation ℂ D.M V} {Ω : ∀ z, Whittaker.functionals U χ (D.ind (τ z))}
    (h : c.Continues χ D K τ ω Ω S B)
    (hτ : τ = fun z => unramifiedTwist π H q (s z))
    (hs : ∀ i, AnalyticOnNhd ℂ (fun z => s z i) Set.univ)
    (ht : D.toLevi.HasFlatExtensions K τ)

include h hτ hs ht in
/-- A compact scalar restriction at `z` suffices for evaluation there.
The section need not be supported on a compact part of the cell. -/
theorem compact_integral {z : ℂ} (hz : z ∈ S) (f : D.sections (τ z))
    (hc : HasCompactSupport (c.integrand χ D (τ z) ω f)) :
    c.HasIntegral χ D (τ z) ω f ((Ω z).val f) := by
  obtain ⟨p, hp, hk⟩ := Parabolic.locallyConstant_factor h.isOpen h.iwasawa
  obtain ⟨F, hF, he⟩ := ht z f
  let m (n : c.domain) := D.split.projection (p (c.long⁻¹ * (n : G)))
  let a (n : c.domain) (t : ℂ) := unramifiedCharacter H q (s t - s z) (m n)
  have hl : IsLocallyConstant a :=
    (hp.comp_continuous (show Continuous (fun n : c.domain => c.long⁻¹ * (n : G)) by
      fun_prop)).comp (fun b t => unramifiedCharacter H q (s t - s z) (D.split.projection b))
  have ha (n : c.domain) : AnalyticOnNhd ℂ (fun t => (a n t : ℂ)) Set.univ := by
    intro t ht'
    change AnalyticAt ℂ (fun u => Complex.exp
      (-(∑ i, (s u i - s z i) * (((H (m n)).toAdd i : ℤ) : ℂ)) * (Real.log q : ℂ))) t
    apply AnalyticAt.cexp
    refine AnalyticAt.mul (AnalyticAt.neg (Finset.analyticAt_fun_sum _ ?_)) analyticAt_const
    exact fun i _ => ((hs i t ht').sub analyticAt_const).mul analyticAt_const
  have hev (t : ℂ) (g : G) :
      D.eval (τ t) (F t) g =
        (unramifiedCharacter H q (s t - s z) (D.split.projection (p g)) : ℂ) •
          D.eval (τ z) f g := by
    subst τ
    let k := (p g : G)⁻¹ * g
    have e : (p g : G) * k = g := mul_inv_cancel_left _ _
    have e₁ := D.toLevi.eval_unramifiedTwist_mul π H q (s t) (F t) (p g) k
    have e₂ := D.toLevi.eval_unramifiedTwist_mul π H q (s z) (F z) (p g) k
    rw [e, hF t z k (hk g)] at e₁
    rw [e] at e₂
    rw [← he, e₁, e₂]
    simp only [smul_smul]
    congr 1
    rw [unramifiedCharacter_val_eq_mul H q (s t) (s z)]
    ring
  let b := c.integrand χ D (τ z) ω f
  have eq (t : ℂ) : c.integrand χ D (τ t) ω (F t) =
      fun n => (a n t : ℂ) * b n := by
    funext n
    unfold b integrand
    rw [hev, map_smul, smul_eq_mul, mul_assoc]
  obtain ⟨u, hu⟩ := h.nonempty
  have hi := (h.integral u hu (F u)).1
  rw [eq] at hi
  obtain ⟨hint, han⟩ := BlockModels.compactTwistIntegral c.μ hc hl ha hi
  have evalue : (Ω z).val (F z) = ∫ n, (a n z : ℂ) * b n ∂c.μ := by
    apply (h.analytic F (fun t => hF t 0)).eqOn_of_preconnected_of_eventuallyEq
      (han.mono (Set.subset_univ _)) h.connected (h.region hu) _ hz
    filter_upwards [h.openRegion.mem_nhds hu] with t ht'
    have hval := (h.integral t ht' (F t)).2
    rw [eq] at hval
    exact hval.symm
  unfold HasIntegral
  rw [← he, eq, evalue]
  exact ⟨hint z, rfl⟩

include h hτ hs ht in
/-- A shift in the Whittaker subgroup computes the continued functional
through an ordinary absolutely convergent integral of its difference. -/
theorem difference_integral {z : ℂ} (hz : z ∈ S) (u : U) (f : D.sections (τ z))
    (hc : HasCompactSupport (c.integrand χ D (τ z) ω (D.difference _ u f))) :
    c.HasIntegral χ D (τ z) ω (D.difference _ u f)
      (((χ u : ℂ) - 1) * (Ω z).val f) := by
  have hi := h.compact_integral hτ hs ht hz _ hc
  have he : (Ω z).val (D.difference _ u f) = ((χ u : ℂ) - 1) * (Ω z).val f := by
    rw [Parabolic.difference, map_sub, (Ω z).property u f, sub_mul, one_mul]
  rwa [he] at hi

end JacquetCell.Continues
end Langlands.Endoscopy.GenericIntertwining
