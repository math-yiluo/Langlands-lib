import Langlands.Endoscopy.Weighted.UnitVanishing

/-! # Proof of the vanishing of the unit integral off the conjugates of the unit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration
open scoped Pointwise

universe u v w s l r t

section Compact

variable {Hov : Type t} [Group Hov] [TopologicalSpace Hov] [IsTopologicalGroup Hov]
  [T2Space Hov]

/-- A conjugate of a compact element is compact. -/
theorem isCompactElement_conj {z : Hov} (hz : IsCompactElement z) (h : Hov) :
    IsCompactElement (h * z * h⁻¹) := by
  unfold IsCompactElement at hz ⊢
  have hc : Continuous (fun x : Hov => h * x * h⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have himg := hz.image hc
  refine himg.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg.isClosed)
  intro y hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact ⟨z ^ n, subset_closure (Subgroup.zpow_mem_zpowers z n), conj_zpow.symm⟩

/-- Compactness is invariant under conjugation. -/
theorem isCompactElement_conj_iff (z h : Hov) :
    IsCompactElement (h * z * h⁻¹) ↔ IsCompactElement z := by
  refine ⟨fun hz => ?_, fun hz => isCompactElement_conj hz h⟩
  have := isCompactElement_conj hz h⁻¹
  rwa [inv_inv, show h⁻¹ * (h * z * h⁻¹) * h = z by group] at this

/-- If `c` is compact and normalizes a compact subgroup `A`, every element of
the coset `A c` is compact: its powers lie in the compact set `A · closure ⟨c⟩`. -/
theorem isCompactElement_mul_of_mem_normalizer {A : Subgroup Hov}
    (hA : IsCompact (A : Set Hov)) {c : Hov} (hc : IsCompactElement c)
    (hcn : c ∈ Subgroup.normalizer (A : Set Hov)) {a : Hov} (ha : a ∈ A) : IsCompactElement (a * c) := by
  unfold IsCompactElement at hc ⊢
  have hZ : Subgroup.zpowers c ≤ Subgroup.normalizer (A : Set Hov) := Subgroup.zpowers_le.mpr hcn
  have hS : IsCompact ((A : Set Hov) * closure (Subgroup.zpowers c : Set Hov)) := hA.mul hc
  refine hS.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS.isClosed)
  have hmem : a * c ∈ A ⊔ Subgroup.zpowers c :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left ha)
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))
  have hle : Subgroup.zpowers (a * c) ≤ A ⊔ Subgroup.zpowers c := Subgroup.zpowers_le.mpr hmem
  intro y hy
  have hy' : y ∈ ((A ⊔ Subgroup.zpowers c : Subgroup Hov) : Set Hov) := hle hy
  rw [Subgroup.coe_mul_of_right_le_normalizer_left A _ hZ] at hy'
  exact Set.mul_subset_mul subset_rfl subset_closure hy'

end Compact

section Realization

variable {G : Type u} {X : Type v} {Hov : Type t} [Group G] [TopologicalSpace G]
  [Group Hov] [TopologicalSpace Hov] [IsTopologicalGroup Hov] [T2Space Hov]
  {B : TwistedSpace G X} {i : G →* Hov} {j : X → Hov}

/-- Compactness of points is invariant under conjugation. -/
theorem realization_isCompactElement_conj_iff (hR : TwistedRealization B i j) (g : G)
    (x : X) : IsCompactElement (j (B.conj g x)) ↔ IsCompactElement (j x) := by
  have e : j (B.conj g x) = (i g)⁻¹ * j x * ((i g)⁻¹)⁻¹ := by
    rw [TwistedSpace.conj, hR.right, hR.left, map_inv, inv_inv]
  rw [e, isCompactElement_conj_iff]

omit [IsTopologicalGroup Hov] [T2Space Hov] in
/-- The origin of a twisted unit normalizes the image of its subgroup. -/
theorem realization_origin_mem_normalizer (hR : TwistedRealization B i j)
    (U : TwistedUnit B) : j U.origin ∈ Subgroup.normalizer ((U.K.map i : Subgroup Hov) : Set Hov) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hmem : B.right U.origin k ∈ (fun k => B.left k U.origin) '' (U.K : Set G) := by
      rw [U.normalizes]; exact ⟨k, hk, rfl⟩
    obtain ⟨k', hk', e⟩ := hmem
    have e' := congrArg j e
    simp only [hR.left, hR.right] at e'
    refine ⟨k', hk', ?_⟩
    calc i k' = i k' * j U.origin * (j U.origin)⁻¹ := by group
      _ = j U.origin * i k * (j U.origin)⁻¹ := by rw [e']
  · rintro ⟨k', hk', e⟩
    have hmem : B.left k' U.origin ∈ B.right U.origin '' (U.K : Set G) := by
      rw [← U.normalizes]; exact ⟨k', hk', rfl⟩
    obtain ⟨k, hk, e2⟩ := hmem
    have e2' := congrArg j e2
    simp only [hR.left, hR.right] at e2'
    refine ⟨k, hk, ?_⟩
    calc i k = (j U.origin)⁻¹ * (j U.origin * i k) := by group
      _ = (j U.origin)⁻¹ * (i k' * j U.origin) := by rw [e2']
      _ = (j U.origin)⁻¹ * (j U.origin * h * (j U.origin)⁻¹) * j U.origin := by
          rw [e]; group
      _ = h := by group

/-- If the origin is compact, every point of the coset of the unit is compact. -/
theorem realization_unit_isCompactElement (hR : TwistedRealization B i j)
    (U : TwistedUnit B) (h0 : IsCompactElement (j U.origin)) {k : G} (hk : k ∈ U.K) :
    IsCompactElement (j (B.left k U.origin)) := by
  rw [hR.left]
  have hA : IsCompact ((U.K.map i : Subgroup Hov) : Set Hov) := by
    rw [Subgroup.coe_map]
    exact U.isCompact.image hR.embedding.continuous
  exact isCompactElement_mul_of_mem_normalizer hA h0
    (realization_origin_mem_normalizer hR U) ⟨k, hk, rfl⟩

end Realization

/-- The integrand vanishes identically when no conjugate of `δ` lies in the
coset of the unit; compactness is transported through the realization; the
transferred sum then vanishes term by term. -/
theorem unitIntegralVanishingStatement_holds :
    UnitIntegralVanishingStatement.{u, v, w, s, l, r, t} := by
  intro G X Hov _ _ _ _ _ _ B i j F _ _ _ _ L _ _ _ U E _ _ _ roots a height ω
  have pointwise : ∀ (σ : L ≃ₗ[F] L) (δ : X) (H : Subgroup G) (hH : H ≤ B.centralizer δ)
      [MeasurableSpace (LeftQuotient H)] (ν : Measure (LeftQuotient H))
      (hω : ∀ h : H, ω h = 1)
      (hv : ∀ h : H, ∀ g, twistedWeight roots a (height (h.val * g)) =
        twistedWeight roots a (height g)),
      (∀ g : G, B.conj g δ ∉ (fun k => B.left k U.origin) '' (U.K : Set G)) →
      twistedUnitIntegral B F σ U δ H hH ν ω hω roots a height hv = 0 := by
    intro σ δ H hH _ ν hω hv hδ
    have hzero : twistedIntegrand B δ H hH ω hω (U.test B)
        (fun g => twistedWeight roots a (height g)) hv = fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h g =>
        change U.test B (B.conj g δ) * (ω g : ℂ) * twistedWeight roots a (height g) = 0
        rw [TwistedUnit.test, Set.indicator_of_notMem (hδ g), zero_mul, zero_mul]
    unfold twistedUnitIntegral
    rw [hzero, integral_zero, mul_zero]
  refine ⟨pointwise, fun hR => ⟨realization_isCompactElement_conj_iff hR,
    fun h0 k hk => realization_unit_isCompactElement hR U h0 hk⟩, ?_⟩
  intro Q _ M locus δ connected hH _ ν σ hω hv Δ γCompact diagram hR h0 hreps hcompact
    hdiagram
  refine ⟨fun hγ => ?_, fun hD => ?_⟩
  · refine Finset.sum_eq_zero fun q _ => ?_
    have hq : ¬ IsCompactElement (j (δ q)) := fun hq => hγ (hcompact (δ q) (hreps.mem q) hq)
    have hmiss : ∀ g : G, B.conj g (δ q) ∉ (fun k => B.left k U.origin) '' (U.K : Set G) := by
      rintro g ⟨k, hk, e⟩
      have hc := realization_unit_isCompactElement hR U h0 hk
      have e' : B.left k U.origin = B.conj g (δ q) := e
      rw [e', realization_isCompactElement_conj_iff hR] at hc
      exact hq hc
    beta_reduce
    rw [pointwise (σ q) (δ q) (connected q) (hH q) (ν q) (hω q) (hv q) hmiss, mul_zero,
      zero_div]
  · refine Finset.sum_eq_zero fun q _ => ?_
    exact absurd (hdiagram ⟨δ q, hreps.mem q⟩) hD

end Langlands.Endoscopy.Weighted
