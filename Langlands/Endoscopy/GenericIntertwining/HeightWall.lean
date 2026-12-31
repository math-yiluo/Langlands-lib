import Langlands.Endoscopy.GenericIntertwining.EntryHeightPeriod
import Langlands.Endoscopy.GenericIntertwining.WallSectionExtension
import Langlands.Endoscopy.GenericIntertwining.RegularDirections
import Langlands.Endoscopy.GenericIntertwining.CompactFibres

/-! # Normalization at a wall detected by Iwasawa heights -/

noncomputable section

open Filter Topology MeasureTheory Set
namespace Langlands.Endoscopy.GenericIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ι : Type*} [Fintype ι] {H : M →* _root_.Multiplicative (ι → ℤ)}
  {ρ : Representation ℂ M V} {q : ℝ} {t : ι → ℂ}
  {L : (ι → ℂ) →L[ℂ] ℂ}

/-- All source heights of the target radical pair trivially with the
kernel of a single nonzero linear functional. -/
structure LeviParabolic.HeightWall (P Q : LeviParabolic M) (K : Subgroup G)
    (H : M →* _root_.Multiplicative (ι → ℤ)) (L : (ι → ℂ) →L[ℂ] ℂ) : Prop where
  nonzero : ∃ v, L v ≠ 0
  annihilates : ∀ δ, L δ = 0 → P.AnnihilatesHeights Q K H δ

variable {S : Set (LeviParabolic M)}
  [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
  {μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)}
  {J : ∀ u, SameLeviFamily M (unramifiedTwist ρ H q u)}
  {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ}

/-- On the common convergence region, the compact restrictions factor
locally through the wall coordinate. -/
theorem LeviParabolic.HeightWall.localFibres (h : P.HeightWall Q K H L)
    (hr : SameLeviFamily.RealizesOn S (unramifiedTwist ρ H q) μ J)
    (hp : P ∈ S) (hq : Q ∈ S)
    (hM : IsClosed (M : Set G)) (hH : IsOpen (H.ker : Set M)) (hρ : IsSmooth ρ) :
    P.LocalFibres Q K (unramifiedTwist ρ H q) L (fun u => J u P Q) := by
  obtain ⟨U, ho, ⟨a, ha⟩, hU⟩ := hr P hp Q hq
  refine ⟨a, ?_⟩
  filter_upwards [(ho.prod ho).eventually_mem (show (a, a) ∈ U ×ˢ U from ⟨ha, ha⟩)]
    with x hx he f hf
  funext k
  have hxy := h.annihilates (x.1 - x.2) (by rw [map_sub, he, sub_self])
  exact hxy.integral (A := fun u => J u P Q) hM hH hρ (hU _ hx.1) (hU _ hx.2) hf k.2

namespace SameLeviFamily

/-- The real directions transverse to `L` that avoid an entire exceptional
divisor at the point `t + v` form a dense set. -/
theorem dense_transverse_at_one {D : (ι → ℂ) → ℂ} (hD : AnalyticOnNhd ℂ D univ)
    (hn : ∃ s, D s ≠ 0) (hL : ∃ v, L v ≠ 0) (t : ι → ℂ) :
    Dense {a : ι → ℝ | let v := fun i => (a i : ℂ)
      L v ≠ 0 ∧ D (t + v) ≠ 0} := by
  have ha : AnalyticOnNhd ℂ (fun v => D (t + v)) univ :=
    hD.comp (fun _ _ => analyticAt_const.add analyticAt_id) (mapsTo_univ _ _)
  have hb : ∃ v, D (t + v) ≠ 0 := by
    obtain ⟨u, hu⟩ := hn
    exact ⟨u - t, by simpa using hu⟩
  have hc : AnalyticOnNhd ℂ L univ := fun v _ => L.analyticAt v
  obtain ⟨v, hv⟩ := (isOpen_dense_ne_zero hc hL ha hb).2.nonempty
  apply (dense_real_ne (hc.mul ha) ⟨v, mul_ne_zero hv.1 hv.2⟩).mono
  exact fun _ h => mul_ne_zero_iff.mp h

/-- Bounded tests and meromorphic scalar factors on a dense set of
real directions suffice when the integral heights and scalar factor
both depend only on one wall coordinate. -/
theorem hasNormalizedEntryAt_of_heightWall
    (hm : SameLeviFamily.MeromorphicOn K S (unramifiedTwist ρ H q) J)
    (hr : RealizesOn S (unramifiedTwist ρ H q) μ J)
    (hp : P ∈ S) (hq : Q ∈ S)
    (hM : IsClosed (M : Set G)) (hH : IsOpen (H.ker : Set M)) (hρ : IsSmooth ρ)
    (hP : P.HeightData K H) (hQ : Q.HeightData K H) (hw : P.HeightWall Q K H L)
    (hc : ∀ s u, L s = L u → r s P Q = r u P Q)
    (hb : Dense {a : ι → ℝ | let σ := fun z : ℂ => t + z • fun i => (a i : ℂ)
      MeromorphicAt (fun z => r (σ z) P Q) 0 ∧
        CompactTesting.BoundedTests (fun z => (r (σ z) P Q)⁻¹ •
          (hP.picture ρ q σ).operator (hQ.picture ρ q σ) (fun u => J (σ u) P Q) z)}) :
    HasNormalizedEntryAt K (unramifiedTwist ρ H q) J r P Q t := by
  obtain ⟨D, hD, hn, hcurve, he⟩ := hm.height_periods hr hp hq hM hH hρ
  let W := {a : ι → ℝ | let v := fun i => (a i : ℂ)
    L v ≠ 0 ∧ D (t + v) ≠ 0}
  have hW : IsOpen W := by
    have hv : Continuous (fun a : ι → ℝ => fun i => (a i : ℂ)) := by fun_prop
    exact (isOpen_ne_fun (L.continuous.comp hv) continuous_const).inter
      (isOpen_ne_fun (hD.continuous.comp (continuous_const.add hv)) continuous_const)
  have hnW : W.Nonempty := (dense_transverse_at_one hD hn hw.nonzero t).nonempty
  obtain ⟨a, ha, htest⟩ := (dense_iff_inter_open.mp hb) W hW hnW
  let v := fun i => (a i : ℂ)
  let σ := fun z : ℂ => t + z • v
  let θ := fun s => (L s - L t) / L v
  have hv : L v ≠ 0 := ha.1
  have hσ : AnalyticOnNhd ℂ σ univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hθ : AnalyticOnNhd ℂ θ univ :=
    fun s _ => ((L.analyticAt s).sub analyticAt_const).div analyticAt_const hv
  have hs (z : ℂ) : θ (σ z) = z := by
    simp only [θ, σ, map_add, map_smul, smul_eq_mul, add_sub_cancel_left, mul_div_cancel_right₀ _ hv]
  have hL (s) : L (σ (θ s)) = L s := by
    simp only [θ, σ, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    abel
  have h₁ : D (σ 1) ≠ 0 := by simpa [σ] using (show D (t + v) ≠ 0 from ha.2)
  have hdσ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) ≠ 0 := by
    by_contra h
    have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) = 0 := h
    exact h₁ (congrFun ((hD.comp hσ (mapsTo_univ _ _)).eq_of_frequently_eq
      (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) 1)
  let B (s) := D s * D (σ (θ s))
  have hB : AnalyticOnNhd ℂ B univ :=
    hD.mul (hD.comp (hσ.comp hθ (mapsTo_univ _ _)) (mapsTo_univ _ _))
  obtain ⟨ho, hd⟩ := isOpen_dense_ne_zero hθ ⟨σ 1, by rw [hs]; exact one_ne_zero⟩
    hB ⟨σ 1, by simp only [B, hs]; exact mul_ne_zero h₁ h₁⟩
  have ht : Tendsto σ (𝓝[≠] (0 : ℂ)) (𝓝 t) := by
    simpa [σ] using (hσ 0 trivial).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hme := (hcurve σ hdσ).meromorphic hσ
    (unramifiedFlat P K ρ H q hP.isOpen hP.iwasawa hP.trivial) (hP.picture ρ q σ).iwasawa
  refine hasNormalizedEntryAt_of_curve hP hQ isOpen_univ (mem_univ _)
    (fun s _ => hd s) ho hθ (by simp [θ]) (fun _ h => h.1) ht ?_ hme htest.1 htest.2 ?_
  · filter_upwards [hdσ, self_mem_nhdsWithin] with z hz hnz
    exact ⟨by rw [hs]; exact hnz, by simp only [B, hs]; exact mul_ne_zero hz hz⟩
  · intro f hf g s hs' k hk
    obtain ⟨h₁', h₂'⟩ := mul_ne_zero_iff.mp hs'.2
    have hδ := hw.annihilates (s - σ (θ s)) (by rw [map_sub, hL, sub_self])
    change (r s P Q)⁻¹ • Q.toParabolic.eval _ (J s P Q (f s)) k =
      (r (σ (θ s)) P Q)⁻¹ • Q.toParabolic.eval _ (J (σ (θ s)) P Q (f (σ (θ s)))) k
    rw [hc _ _ (hL s), he _ _ h₁' h₂' hδ f hf k hk]

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
