import Langlands.BaseChange.Unitary.SimilitudeAntidominantPullback
import Langlands.BaseChange.Unitary.PrincipalSeriesFixedMultiplicity

/-! # The coefficient selecting antidominant characters in elementary trace sums -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open Langlands.Group.RelativeWeyl

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {B : BorelData G} {B₀ : BorelData H} {σ : CyclicBorelAction B}
  {T : TorusCoordinates B} {R : RootData T} {T₀ : TorusCoordinates B₀} {R₀ : RootData T₀}

theorem RootData.IsAntidominant.of_norm_eq {χ ψ : B.UnramifiedCharacter}
    (hχ : R.IsAntidominant χ) (h : ∀ t, ‖(χ.toMonoidHom t : ℂ)‖ = ‖(ψ.toMonoidHom t : ℂ)‖) :
    R.IsAntidominant ψ := by
  intro i hi
  unfold TorusCoordinates.mu
  rw [← h]
  exact hχ i hi

theorem BorelData.UnramifiedCharacter.absoluteStabilizer_eq_of_norm_eq
    {χ ψ : B.UnramifiedCharacter}
    (h : ∀ t, ‖(χ.toMonoidHom t : ℂ)‖ = ‖(ψ.toMonoidHom t : ℂ)‖) :
    χ.absoluteStabilizer = ψ.absoluteStabilizer := by
  ext w
  simp only [absoluteStabilizer, Set.mem_ofPred_eq, weylCharacter, MonoidHom.comp_apply, h]

theorem BorelData.UnramifiedCharacter.one_mem_absoluteStabilizer (χ : B.UnramifiedCharacter) :
    (1 : B.W) ∈ χ.absoluteStabilizer := by
  intro t
  simp [weylCharacter]

namespace CyclicBorelAction.NormComparison

variable (N : σ.NormComparison B₀)

/-- The properties of the norm and the chambers used to compare multiplicities. -/
structure CompatibleChambers (R₀ : RootData T₀) (R : RootData T) : Prop where
  reflect : ∀ χ ψ : B₀.borel.M →* ℂˣ,
    (∀ u, ‖(χ (N.norm u) : ℂ)‖ = ‖(ψ (N.norm u) : ℂ)‖) →
      ∀ t, ‖(χ t : ℂ)‖ = ‖(ψ t : ℂ)‖
  pull : ∀ χ, R₀.IsAntidominant χ → R.IsAntidominant (N.pullback χ)
  lower : ∀ χ ψ, R₀.IsAntidominant χ → R₀.IsAntidominant ψ →
    ∀ w, χ.weylCharacter w = ψ.toMonoidHom → w ∈ χ.absoluteStabilizer
  upper : ∀ χ ψ, R.IsAntidominant χ → R.IsAntidominant ψ →
    ∀ w, χ.weylCharacter w = ψ.toMonoidHom → w ∈ χ.absoluteStabilizer
  reps : ∀ w : B₀.W, ∃ r : B₀.WeylRepresentative, r.classOf = w

/-- Antidominant base characters above a specified character of the upper torus. -/
def HasAntidominantLift (R₀ : RootData T₀) (η : B.borel.M →* ℂˣ) : Prop :=
  ∃ χ, R₀.IsAntidominant χ ∧ (N.pullback χ).toMonoidHom = η

/-- Divide the desired eigenvalue by the number of labels in the absolute stabilizer.
The value is zero off pullbacks of antidominant base parameters. -/
noncomputable def sphericalCoefficient (R₀ : RootData T₀) (a : (B.borel.M →* ℂˣ) → ℂ)
    (η : B.borel.M →* ℂˣ) : ℂ := by
  classical
  exact if h : N.HasAntidominantLift R₀ η then a η / (h.choose.absoluteStabilizer.ncard : ℂ) else 0

variable {N} {χ : B₀.UnramifiedCharacter} {a : (B.borel.M →* ℂˣ) → ℂ}

theorem lift_of_coefficient_ne_zero {η : B.borel.M →* ℂˣ}
    (h : N.sphericalCoefficient R₀ a η ≠ 0) : N.HasAntidominantLift R₀ η := by
  by_contra hn
  apply h
  rw [sphericalCoefficient, dite_eq_right hn]

variable (hc : N.CompatibleChambers R₀ R)

include hc

theorem CompatibleChambers.pullback_antidominant {ψ : B₀.UnramifiedCharacter}
    (h : N.HasAntidominantLift R₀ (N.pullback ψ).toMonoidHom) : R₀.IsAntidominant ψ := by
  obtain ⟨ξ, hξ, he⟩ := h
  exact hξ.of_norm_eq (hc.reflect _ _ (fun u => congrArg (fun z : ℂˣ => ‖(z : ℂ)‖)
    (DFunLike.congr_fun he u)))

theorem CompatibleChambers.coefficient_pullback (hχ : R₀.IsAntidominant χ) :
    N.sphericalCoefficient R₀ a (N.pullback χ).toMonoidHom =
      a (N.pullback χ).toMonoidHom / (χ.absoluteStabilizer.ncard : ℂ) := by
  have h : N.HasAntidominantLift R₀ (N.pullback χ).toMonoidHom := ⟨χ, hχ, rfl⟩
  have he : h.choose.absoluteStabilizer = χ.absoluteStabilizer :=
    BorelData.UnramifiedCharacter.absoluteStabilizer_eq_of_norm_eq (hc.reflect _ _
      (fun u => congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (DFunLike.congr_fun h.choose_spec.2 u)))
  rw [sphericalCoefficient, dite_eq_left h, he]

open Classical in
/-- On the base orbit only the absolute stabilizer contributes. -/
theorem CompatibleChambers.coefficient_weyl (hχ : R₀.IsAntidominant χ) (w : B₀.W) :
    N.sphericalCoefficient R₀ a ((χ.weylCharacter w).comp N.norm) =
      if w ∈ χ.absoluteStabilizer then
        a ((χ.weylCharacter w).comp N.norm) / (χ.absoluteStabilizer.ncard : ℂ) else 0 := by
  obtain ⟨r, rfl⟩ := hc.reps w
  split
  · rename_i hw
    have hψ : R₀.IsAntidominant (r.translate χ) := hχ.of_norm_eq (fun t => (hw t).symm)
    have he : (r.translate χ).absoluteStabilizer = χ.absoluteStabilizer :=
      BorelData.UnramifiedCharacter.absoluteStabilizer_eq_of_norm_eq hw
    exact (hc.coefficient_pullback (a := a) hψ).trans (by rw [he]; rfl)
  · rename_i hw
    by_contra hn
    have hψ := hc.pullback_antidominant (ψ := r.translate χ) (lift_of_coefficient_ne_zero hn)
    exact hw (hc.lower _ _ hχ hψ _ rfl)

/-- The selected terms in a labelled ordinary sum contribute one copy of the value. -/
theorem CompatibleChambers.sum_lower (hχ : R₀.IsAntidominant χ)
    {S : Finset B₀.W} (hS : χ.absoluteStabilizer ⊆ (S : Set B₀.W)) {z : ℂ}
    (ha : ∀ w ∈ χ.absoluteStabilizer, a ((χ.weylCharacter w).comp N.norm) = z) :
    ∑ w ∈ S, N.sphericalCoefficient R₀ a ((χ.weylCharacter w).comp N.norm) = z := by
  classical
  let L := S.filter (· ∈ χ.absoluteStabilizer)
  have he : (L : Set B₀.W) = χ.absoluteStabilizer := by
    ext w
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hS h, h⟩⟩
  have hL : L.card ≠ 0 := (Finset.card_pos.mpr
    ⟨1, show (1 : B₀.W) ∈ (L : Set B₀.W) from he.symm ▸ χ.one_mem_absoluteStabilizer⟩).ne'
  have hn : (L.card : ℂ) ≠ 0 := by exact_mod_cast hL
  simp only [hc.coefficient_weyl hχ, ← Finset.sum_filter]
  change ∑ w ∈ L, a ((χ.weylCharacter w).comp N.norm) / (χ.absoluteStabilizer.ncard : ℂ) = z
  rw [Finset.sum_congr rfl (fun w hw => congrArg (· / (χ.absoluteStabilizer.ncard : ℂ))
    (ha w (Finset.mem_filter.mp hw).2)), Finset.sum_const, nsmul_eq_mul,
    show χ.absoluteStabilizer.ncard = L.card from (congrArg Set.ncard he.symm).trans
      (Set.ncard_coe_finset L), mul_div_cancel₀ _ hn]

/-- On an upper antidominant orbit, selection forces equality of absolute values. -/
theorem CompatibleChambers.mem_absoluteStabilizer_of_ne_zero (hχ : R₀.IsAntidominant χ)
    {w : B.W} (h : N.sphericalCoefficient R₀ a ((N.pullback χ).weylCharacter w) ≠ 0) :
    w ∈ (N.pullback χ).absoluteStabilizer := by
  obtain ⟨ξ, hξ, he⟩ := lift_of_coefficient_ne_zero h
  exact hc.upper _ _ (hc.pull _ hχ) (hc.pull _ hξ) w he.symm

open Classical in
/-- Fixed labels give the base orbit under the norm comparison. -/
theorem CompatibleChambers.sum_fixed_labels [Finite B₀.W] (hχ : R₀.IsAntidominant χ)
    {S : Finset B.W} (hS : (N.pullback χ).absoluteStabilizer ⊆ (S : Set B.W)) {z : ℂ}
    (ha : ∀ w ∈ (N.pullback χ).absoluteStabilizer, a ((N.pullback χ).weylCharacter w) = z) :
    ∑ w ∈ S.filter (· ∈ σ.fixedWeyl),
      N.sphericalCoefficient R₀ a ((N.pullback χ).weylCharacter w) = z := by
  classical
  let _ := Fintype.ofFinite B₀.W
  let L := Finset.univ.filter (fun v : B₀.W => (N.fixedEquiv v).val ∈ S)
  have he (v : B₀.W) : (N.pullback χ).weylCharacter (N.fixedEquiv v).val =
      (χ.weylCharacter v).comp N.norm := by
    ext t : 1
    rw [N.pullback_weylCharacter_fixed, MulEquiv.symm_apply_apply]
    rfl
  have hm (v) (hv : v ∈ χ.absoluteStabilizer) :
      (N.fixedEquiv v).val ∈ (N.pullback χ).absoluteStabilizer := by
    intro t
    rw [he]
    exact hv (N.norm t)
  have hL : χ.absoluteStabilizer ⊆ (L : Set B₀.W) :=
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS (hm v hv)⟩
  refine Eq.trans (Eq.symm ?_) (hc.sum_lower (a := a) hχ hL
    (fun v hv => (congrArg a (he v).symm).trans (ha _ (hm v hv))))
  refine Finset.sum_bij (fun v _ => (N.fixedEquiv v).val) ?_ ?_ ?_ ?_
  · exact fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, (N.fixedEquiv v).property⟩
  · exact fun _ _ _ _ h => N.fixedEquiv.injective (Subtype.ext h)
  · intro w hw
    obtain ⟨hw, hσ⟩ := Finset.mem_filter.mp hw
    obtain ⟨v, hv⟩ := N.fixedEquiv.surjective ⟨w, hσ⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact hw⟩,
      congrArg Subtype.val hv⟩
  · intro v _
    rw [he]

/-- Repeated labels are counted by the fixed multiplicities in the twisted formula. -/
theorem CompatibleChambers.sum_upper [Finite B₀.W] (hχ : R₀.IsAntidominant χ)
    {S : Finset B.W} (hS : (N.pullback χ).absoluteStabilizer ⊆ (S : Set B.W)) {z : ℂ}
    (ha : ∀ w ∈ (N.pullback χ).absoluteStabilizer, a ((N.pullback χ).weylCharacter w) = z)
    {b : (B.borel.M →* ℂˣ) → ℂ}
    (hb : ∀ η ∈ N.fixedJacquetCharacters χ S,
      (∀ t, ‖(η t : ℂ)‖ = ‖((N.pullback χ).toMonoidHom t : ℂ)‖) →
        b η = (N.fixedWeightMultiplicity χ S η : ℂ)) :
    ∑ η ∈ N.fixedJacquetCharacters χ S, b η * N.sphericalCoefficient R₀ a η = z := by
  classical
  let L := S.filter (· ∈ σ.fixedWeyl)
  let ψ := (N.pullback χ).weylCharacter
  have hL (w) (hw : w ∈ L) : ψ w ∈ N.fixedJacquetCharacters χ S := by
    obtain ⟨hw, hσ⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, N.fixed_of_fixedWeyl χ ⟨w, hσ⟩⟩
  refine Eq.trans ?_ (hc.sum_fixed_labels hχ hS ha)
  rw [← Finset.sum_fiberwise_of_maps_to (s := L) (g := ψ) hL]
  refine Finset.sum_congr rfl fun η hη => ?_
  rw [Finset.sum_congr rfl (fun w hw => congrArg (N.sphericalCoefficient R₀ a)
    (show ψ w = η from (Finset.mem_filter.mp hw).2)), Finset.sum_const, nsmul_eq_mul]
  by_cases hn : N.sphericalCoefficient R₀ a η = 0
  · rw [hn, mul_zero, mul_zero]
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hη).1
  have ha' : ∀ t, ‖(η t : ℂ)‖ = ‖((N.pullback χ).toMonoidHom t : ℂ)‖ := by
    rw [← hw] at hn ⊢
    exact hc.mem_absoluteStabilizer_of_ne_zero hχ hn
  rw [hb η hη ha', fixedWeightMultiplicity, ← Finset.filter_filter]

end CyclicBorelAction.NormComparison

end Langlands.BaseChange.Unitary.PrincipalSeries

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open PrincipalSeries

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
  {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}

/-- The norm of the similitude torus satisfies the comparison hypotheses. -/
theorem compatibleChambers
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none) :
    D.normComparison.CompatibleChambers R₀ R := by
  have h2 := (two_ne_zero (α := F)).isUnit
  have h2' : IsUnit (2 : D.extension.L) := by
    have h := h2.map (algebraMap F D.extension.L)
    rwa [map_ofNat] at h
  obtain ⟨τ₀, hp₀⟩ := (D.base.fullMatrixChart h2).exists_regularPositive hR₀
  obtain ⟨τ, hp⟩ := (D.upper.fullMatrixChart h2').exists_regularPositive hR
  exact ⟨D.norm_character_eq_of_torusNorm, fun _ => D.antidominant_pullback hR₀ hR,
    fun _ _ hχ hψ _ => (D.base.hasReflectionDescent h2 hR₀).absoluteStabilizer_of_antidominant
      hp₀ hχ hψ,
    fun _ _ hχ hψ _ => (D.upper.hasReflectionDescent h2' hR).absoluteStabilizer_of_antidominant
      hp hχ hψ,
    fun w => ⟨_, D.base.classOf_weylRepresentative h2 w⟩⟩

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
