import Langlands.Endoscopy.GenericIntertwining.IwasawaLevels
import Langlands.Endoscopy.GenericIntertwining.AmbientShift

/-! # Equal-weight comparison directly on the integration radical -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P Q : LeviParabolic M}
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] {μ : Measure (WeylQuotient P.N Q.N 1)}

/-- In the maximal case one can compare fibres by a twist of the ambient group. -/
theorem LocalFibres.of_ambientShift
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {ρ : Λ → Representation ℂ M V} {p : Λ →L[ℂ] ℂ}
    {J : ∀ s, (P.toParabolic.ind (ρ s)).IntertwiningMap (Q.toParabolic.ind (ρ s))}
    (hM : IsClosed (M : Set G)) (hs : ∀ s, IsSmooth (ρ s))
    (hi : ∀ g : G, ∃ (a : P.P) (k : K), g = a.val * k.val)
    (hd : ∀ s t, p s = p t → Nonempty (P.AmbientShift Q K (ρ s) (ρ t)))
    {u : Λ} (hJ : ∀ᶠ s in 𝓝 u, P.IntegralAtOne Q (ρ s) μ (J s)) : P.LocalFibres Q K ρ p J := by
  refine ⟨u, ?_⟩
  filter_upwards [((continuous_fst.tendsto (u, u)).eventually hJ),
    ((continuous_snd.tendsto (u, u)).eventually hJ)] with x h₁ h₂
  intro hx f hf
  obtain ⟨d⟩ := hd x.1 x.2 hx
  have he : d.induce P d.source (f x.1) = f x.2 := by
    apply P.toParabolic.restrictTo_injective K hi
    funext k
    exact (d.eval_compact P d.source (f x.1) k.val k.2).trans (hf x.1 x.2 _ k.2)
  rw [d.eq_transport (J x.1) hM (hs x.2) h₁ h₂, ← he, d.transport_induce]
  exact funext fun k => (d.eval_compact Q d.target (J x.1 (f x.1)) k.val k.2).symm

variable {ι : Type*} [Fintype ι] {H : M →* Multiplicative (ι → ℤ)}
    {d : P.HeightData K H} {p : (ι → ℂ) →L[ℂ] ℂ}
    {π : Representation ℂ M V} {q : ℝ}

/-- All source heights on the target radical annihilate the kernel of the weight. -/
def HeightData.RadicalHeight (d : P.HeightData K H) (Q : LeviParabolic M)
    (p : (ι → ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ n ∈ Q.N, ∀ s : ι → ℂ, p s = 0 → ∑ i, s i * ((d.level n).toAdd i : ℂ) = 0

namespace HeightData.RadicalHeight

omit [MeasurableSpace (WeylQuotient P.N Q.N 1)] in
theorem eval_eq (h : d.RadicalHeight Q p) {s t : ι → ℂ} (hst : p s = p t)
    {f : ∀ s, P.toParabolic.sections (unramifiedTwist π H q s)}
    (hf : P.Flat K (unramifiedTwist π H q) f) (n : Q.N) (k : K) :
    P.toParabolic.eval _ (f s) (n.val * k.val) = P.toParabolic.eval _ (f t) (n.val * k.val) := by
  have h₀ := h n.val n.property (s - t) (by rw [map_sub, hst, sub_self])
  have h₁ : (unramifiedCharacter (MonoidHom.id _) q (s - t) (d.level n.val) : ℂ) = 1 := by
    change Complex.exp (-(∑ i, (s - t) i * ((d.level n.val).toAdd i : ℂ)) * (Real.log q : ℂ)) = 1
    rw [h₀, neg_zero, zero_mul, Complex.exp_zero]
  rw [d.eval_level hf s t, d.level_right _ k.property, h₁, one_smul]

set_option maxHeartbeats 850000
variable {J : ∀ s, (P.toParabolic.ind ((unramifiedTwist π H q) s)).IntertwiningMap (Q.toParabolic.ind ((unramifiedTwist π H q) s))}

/-- The common weak integral can be tested in the smooth dual of the base
representation, using the open kernel of each twist. -/
theorem compact_eq (h : d.RadicalHeight Q p) (hM : IsClosed (M : Set G)) (hπ : IsSmooth π)
    {s t : ι → ℂ} (hst : p s = p t) (hs : P.IntegralAtOne Q ((unramifiedTwist π H q) s) μ (J s))
    (ht : P.IntegralAtOne Q ((unramifiedTwist π H q) t) μ (J t)) {f : ∀ s, P.toParabolic.sections ((unramifiedTwist π H q) s)}
    (hf : P.Flat K (unramifiedTwist π H q) f) : Q.toParabolic.restrictTo K ((unramifiedTwist π H q) s) (J s (f s)) =
      Q.toParabolic.restrictTo K ((unramifiedTwist π H q) t) (J t (f t)) := by
  funext k
  obtain ⟨a, ha, h₁⟩ := hs.realizes (f s) k.val
  obtain ⟨b, hb, h₂⟩ := ht.realizes (f t) k.val
  have h₃ : a = b := by
    funext y
    induction y using Quotient.inductionOn with
    | h n =>
      rw [ha, hb, inv_one, one_mul]
      exact h.eval_eq hst hf n k
  rw [← h₃] at h₂
  have ha' : HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π μ a
      (Q.toParabolic.eval _ (J s (f s)) k.val) := fun l =>
    h₁ ((smoothContragredientTwistEquiv _ π (d.open_character (q := q) s)).symm l)
  have hb' : HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π μ a
      (Q.toParabolic.eval _ (J t (f t)) k.val) := fun l =>
    h₂ ((smoothContragredientTwistEquiv _ π (d.open_character (q := q) t)).symm l)
  exact ha'.unique (Plancherel.StandardIntertwining.compactCofinal hM) hπ hb'

theorem localFibres (h : d.RadicalHeight Q p) (hM : IsClosed (M : Set G)) (hπ : IsSmooth π)
    {u : ι → ℂ} (hJ : ∀ᶠ s in 𝓝 u, P.IntegralAtOne Q ((unramifiedTwist π H q) s) μ (J s)) :
    P.LocalFibres Q K (unramifiedTwist π H q) p J := by
  refine ⟨u, ?_⟩
  filter_upwards [(continuous_fst.tendsto (u, u)).eventually hJ,
    (continuous_snd.tendsto (u, u)).eventually hJ] with x h₁ h₂
  exact fun hx _ hf => h.compact_eq (J := J) hM hπ hx h₁ h₂ hf

end HeightData.RadicalHeight
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
