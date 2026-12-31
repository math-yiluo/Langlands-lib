import Langlands.Endoscopy.GenericIntertwining.FlatSectionExtension
import Langlands.Endoscopy.GenericIntertwining.AdjointTests

/-! # Removability for flat expansions through a single wall coordinate -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

namespace CompactTesting

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem remove_on_span {n : ℕ} {v : Fin n → V} {a : Fin n → ℂ → ℂ} {D : Set ℂ}
    (ha : ∀ i, MeromorphicAt (a i) 0)
    (hd : ∀ i, ∀ z ∈ D, z ≠ 0 → AnalyticAt ℂ (a i) z)
    (hb : ∀ x : V, x ≠ 0 → ∃ L : Module.Dual ℂ V, L x ≠ 0 ∧
      ∃ C : ℝ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖L (∑ i, a i z • v i)‖ ≤ C) :
    ∃ (m : ℕ) (b : Fin m → ℂ → ℂ) (w : Fin m → V),
      (∀ i, AnalyticOnNhd ℂ (b i) D) ∧
      ∀ z, z ≠ 0 → ∑ i, a i z • v i = ∑ i, b i z • w i := by
  classical
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let F (z : ℂ) := ∑ i, a i z • v i
  have hW (z : ℂ) : F z ∈ W :=
    Submodule.sum_mem _ fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hs : Separates W F := by
    intro x _ hx
    obtain ⟨L, hL, c, hc⟩ := hb x hx
    refine ⟨L, hL, ?_, c, hc⟩
    have h : MeromorphicAt (fun z => ∑ i, a i z * L (v i)) 0 :=
      MeromorphicAt.fun_sum fun i _ => (ha i).mul analyticAt_const.meromorphicAt
    simpa only [F, map_sum, map_smul, smul_eq_mul] using h
  obtain ⟨g, hg, he⟩ := hs.extend (Eventually.of_forall hW)
  let B := Module.finBasis ℂ W
  let L (i : Fin (Module.finrank ℂ W)) := (B.coord i).comp W.subtype.leftInverse
  refine ⟨_, fun i z => L i (g z), fun i => (B i).val, ?_, ?_⟩
  · intro i z hz
    by_cases h : z = 0
    · subst z
      exact hg.test (L i)
    have h' : AnalyticAt ℂ (fun z => ∑ j, a j z * L i (v j)) z :=
      Finset.analyticAt_fun_sum _ fun j _ => (hd j z hz h).mul analyticAt_const
    apply h'.congr
    filter_upwards [eventually_ne_nhds h] with u hu
    simp only [he u hu, F, map_sum, map_smul, smul_eq_mul]
  · intro z hz
    simp only [he z hz]
    have e := congrArg W.subtype (B.sum_repr (W.subtype.leftInverse (F z)))
    have e' : W.subtype (W.subtype.leftInverse (F z)) = F z :=
      congrArg W.subtype (LinearMap.leftInverse_apply_of_inj W.ker_subtype (⟨F z, hW z⟩ : W))
    rw [e'] at e
    simpa only [L, LinearMap.comp_apply, Module.Basis.coord_apply,
      Submodule.subtype_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower] using e.symm

end CompactTesting

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
  {π : Λ → Representation ℂ M V} {O U : Set Λ} {t : Λ}
  {θ : Λ → ℂ} {D : Set ℂ}

namespace LeviParabolic

/-- An expansion on `O` through one complex coordinate, with coefficients
meromorphic at zero and analytic at the other points of `D`. -/
def WallExpansion (Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (θ : Λ → ℂ) (O : Set Λ) (D : Set ℂ) (f : ∀ s, Q.toParabolic.sections (π s)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (B : Fin n → ∀ s, Q.toParabolic.sections (π s)),
    (∀ i, MeromorphicAt (a i) 0) ∧ (∀ i, ∀ z ∈ D, z ≠ 0 → AnalyticAt ℂ (a i) z) ∧
    (∀ i, Q.Flat K π (B i)) ∧ ∀ s ∈ O, f s = ∑ i, a i (θ s) • B i s

/-- Linear tests of restrictions to `K` which are bounded on accumulating
subsets of `O` separate the sections at `t`. -/
def BoundedSectionTests (Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (O : Set Λ) (t : Λ) (f : ∀ s, Q.toParabolic.sections (π s)) : Prop :=
  ∀ x : Q.toParabolic.sections (π t), x ≠ 0 →
    ∃ L : Module.Dual ℂ (K → V), L (Q.toParabolic.restrictTo K (π t) x) ≠ 0 ∧
      ∃ C : ℝ, ∃ᶠ s in 𝓝 t, s ∈ O ∧ ‖L (Q.toParabolic.restrictTo K (π s) (f s))‖ ≤ C

omit [NormedSpace ℂ Λ] in
/-- The bounded tests can be supplied on one curve. In particular the
compact-picture criterion `CompactTesting.AdjointTests.bounded` applies. -/
theorem boundedSectionTests_of_curve {σ : ℂ → Λ}
    (ht : Tendsto σ (𝓝[≠] (0 : ℂ)) (𝓝 t)) (ho : ∀ᶠ z in 𝓝[≠] (0 : ℂ), σ z ∈ O)
    (X : P.FlatPicture K (π ∘ σ)) (Y : Q.FlatPicture K (π ∘ σ))
    (hq : Q.HasFlatExtensions K π)
    {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    {r : Λ → ℂ}
    (hb : CompactTesting.BoundedTests (fun z => (r (σ z))⁻¹ •
      X.operator Y (fun u => A (σ u)) z))
    {f : ∀ s, P.toParabolic.sections (π s)} (hf : P.Flat K π f) :
    Q.BoundedSectionTests K π O t (fun s => ((r s)⁻¹ • A s) (f s)) := by
  let R (s : Λ) := Q.toParabolic.restrictTo K (π s)
  have hi (s : Λ) : Function.Injective (R s) :=
    Q.toParabolic.restrictTo_injective K Y.iwasawa _
  intro x hx
  obtain ⟨b, hB, rfl⟩ := hq t x
  have hR : R t (b t) = R (σ 0) (b (σ 0)) := funext fun k => hB t (σ 0) k k.property
  have hne : b (σ 0) ≠ 0 := by
    intro he
    apply hx
    apply hi t
    rw [hR, he, map_zero, map_zero]
  obtain ⟨L, hL, C, hc⟩ := hb (f (σ 0)) (b (σ 0)) hne
  let T := (R (σ 0)).leftInverse
  have hT (u : Q.toParabolic.sections (π (σ 0))) : T (R (σ 0) u) = u :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hi _)) u
  refine ⟨L.comp T, ?_, C, ?_⟩
  · change L (T (R t (b t))) ≠ 0
    rwa [hR, hT]
  · have hF : P.Flat K (π ∘ σ) (fun z => f (σ z)) := fun z w => hf (σ z) (σ w)
    intro h
    apply hc
    filter_upwards [ho, ht.eventually h] with z hz hu
    intro hb'
    apply hu
    refine ⟨hz, ?_⟩
    let u := A (σ z) (f (σ z))
    have hY : R (σ z) u = R (σ 0) ((Y.fiber z).symm u) := by
      obtain ⟨c, hC, hc'⟩ := Y.extensions z u
      rw [← hc', Y.symm_apply hC]
      exact funext fun k => hC z 0 k k.property
    change ‖L (T (R (σ z) ((r (σ z))⁻¹ • u)))‖ ≤ C
    rw [map_smul, hY, map_smul, hT]
    change ‖L ((r (σ z))⁻¹ • (Y.fiber z).symm
      (A (σ z) (X.fiber z (f (σ 0)))))‖ ≤ C at hb'
    rw [X.fiber_apply hF z] at hb'
    exact hb'

/-- The expanded section extends across the wall without shrinking the
agreement set or the domain of the analytic coefficients. -/
theorem WallExpansion.remove {f : ∀ s, Q.toParabolic.sections (π s)}
    (hw : Q.WallExpansion K π θ O D f) (hb : Q.BoundedSectionTests K π O t f)
    (hQ : ∀ x : G, ∃ p ∈ Q.P, ∃ k ∈ K, x = p * k) (hq : Q.HasFlatExtensions K π)
    (ht : t ∈ U) (hθ : AnalyticOnNhd ℂ θ U) (hz : θ t = 0)
    (hD : Set.MapsTo θ U D) (hne : ∀ s ∈ O, θ s ≠ 0) :
    Q.FlatExpansion K π O U f := by
  obtain ⟨n, a, B, ha, hd, hB, he⟩ := hw
  let R (s : Λ) := Q.toParabolic.restrictTo K (π s)
  let v (i : Fin n) := B i t
  have hv (i : Fin n) (s : Λ) : R t (v i) = R s (B i s) :=
    funext fun k => hB i t s k k.property
  have bound (x : Q.toParabolic.sections (π t)) (hx : x ≠ 0) :
      ∃ L : Module.Dual ℂ (Q.toParabolic.sections (π t)), L x ≠ 0 ∧
        ∃ C : ℝ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖L (∑ i, a i z • v i)‖ ≤ C := by
    obtain ⟨L, hL, C, hc⟩ := hb x hx
    refine ⟨L.comp (R t), hL, C, ?_⟩
    have hlim : Tendsto θ (𝓝 t) (𝓝 0) := hz ▸ (hθ t ht).continuousAt
    intro h
    apply hc
    filter_upwards [hlim.eventually (eventually_nhdsWithin_iff.mp h)] with s hs
    rintro ⟨ho, hc'⟩
    apply hs (hne s ho)
    change ‖L (R t (∑ i, a i (θ s) • v i))‖ ≤ C
    change ‖L (R s (f s))‖ ≤ C at hc'
    simpa only [he s ho, map_sum, map_smul, fun i => hv i s] using hc'
  obtain ⟨m, b, w, hh, e⟩ := CompactTesting.remove_on_span ha hd bound
  choose C hC eC using fun i => hq t (w i)
  refine ⟨m, fun i => b i ∘ θ, C, fun i s hs => (hh i _ (hD hs)).comp (hθ s hs), hC, ?_⟩
  intro s hs
  have eq := congrArg (R t) (e (θ s) (hne s hs))
  have hc (i : Fin m) : R t (w i) = R s (C i s) := by
    rw [← eC i]
    exact funext fun k => hC i t s k k.property
  apply Q.sections_ext_of_eval_eq hQ
  intro k hk
  have eq' : R s (f s) = R s (∑ i, b i (θ s) • C i s) := by
    simpa only [he s hs, map_sum, map_smul, fun i => hv i s, hc] using eq
  exact congrFun eq' ⟨k, hk⟩

omit [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] in
/-- A meromorphic entry on a curve gives expansions on a common punctured
neighborhood for all inputs whose normalized images factor through the curve
on `K`. The neighborhood depends on the common denominator and the scalar. -/
theorem MeromorphicEntry.wallExpansion {σ : ℂ → Λ}
    {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}
    {r : Λ → ℂ} (hm : P.MeromorphicEntry Q K (π ∘ σ) (fun z => A (σ z)))
    (hr : MeromorphicAt (fun z => r (σ z)) 0)
    (hQ : ∀ x : G, ∃ p ∈ Q.P, ∃ k ∈ K, x = p * k) (hq : Q.HasFlatExtensions K π) :
    ∃ D : Set ℂ, IsOpen D ∧ 0 ∈ D ∧
      ∀ (θ : Λ → ℂ) (O : Set Λ), Set.MapsTo θ O D → (∀ s ∈ O, θ s ≠ 0) →
      ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      let g := fun s => ((r s)⁻¹ • A s) (f s)
      (∀ s ∈ O, ∀ k ∈ K, Q.toParabolic.eval _ (g s) k =
        Q.toParabolic.eval _ (g (σ (θ s))) k) →
      Q.WallExpansion K π θ O D g := by
  obtain ⟨d, hd, ⟨w, hw⟩, hA⟩ := hm
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), d z ≠ 0 := by
    by_contra hh
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), d z = 0 := hh
    exact hw (congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) w)
  obtain ⟨D, hD, ho, hzero⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hn.and hr.inv.eventually_analyticAt))
  refine ⟨D, ho, hzero, ?_⟩
  intro θ O hθ hne f hf g he
  obtain ⟨n, a, B, ha, hB, e⟩ := hA (fun z => f (σ z)) (fun z u => hf (σ z) (σ u))
  choose C hC ec using fun i => hq (σ 0) (B i 0)
  let b (i : Fin n) (z : ℂ) := (r (σ z))⁻¹ * ((d z)⁻¹ * a i z)
  refine ⟨n, b, C, fun i => hr.inv.mul
    ((hd 0 trivial).meromorphicAt.inv.mul (ha i 0 trivial).meromorphicAt), ?_, hC, ?_⟩
  · intro i z hz hz'
    obtain ⟨hdz, hrz⟩ := hD hz hz'
    exact hrz.mul (((hd z trivial).inv hdz).mul (ha i z trivial))
  · intro s hs
    have hx : g (σ (θ s)) = ∑ i, b i (θ s) • B i (θ s) := by
      have hdz := (hD (hθ hs) (hne s hs)).1
      change (r (σ (θ s)))⁻¹ • A (σ (θ s)) (f (σ (θ s))) = _
      rw [← inv_smul_smul₀ hdz (A (σ (θ s)) (f (σ (θ s)))), e (θ s) hdz,
        Finset.smul_sum, Finset.smul_sum]
      simp only [b, smul_smul]
    apply Q.sections_ext_of_eval_eq hQ
    intro k hk
    rw [he s hs k hk, hx, Parabolic.eval_sum_smul, Parabolic.eval_sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hC i s (σ 0) k hk, ec]
    exact congrArg (b i (θ s) • ·) (hB i (θ s) 0 k hk)

end LeviParabolic

/-- A one-coordinate meromorphic expansion with bounded separating tests
suffices for a holomorphic normalized entry of an unramified family. -/
theorem SameLeviFamily.hasNormalizedEntryAt_of_wall
    {ι : Type*} [Fintype ι] {H : M →* _root_.Multiplicative (ι → ℤ)}
    {ρ : Representation ℂ M V} {q : ℝ} {O U : Set (ι → ℂ)} {t : ι → ℂ}
    {θ : (ι → ℂ) → ℂ}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}
    {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ}
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (hU : IsOpen U) (ht : t ∈ U) (hcl : U ⊆ closure O) (ho : IsOpen O) (hO : O ⊆ U)
    (hθ : AnalyticOnNhd ℂ θ U) (hz : θ t = 0) (hD : Set.MapsTo θ U D)
    (hne : ∀ s ∈ O, θ s ≠ 0)
    (hA : ∀ f : ∀ s, P.toParabolic.sections (unramifiedTwist ρ H q s),
      P.Flat K (unramifiedTwist ρ H q) f →
      let g := fun s => ((r s P Q)⁻¹ • J s P Q) (f s)
      Q.WallExpansion K (unramifiedTwist ρ H q) θ O D g ∧
        Q.BoundedSectionTests K (unramifiedTwist ρ H q) O t g) :
    HasNormalizedEntryAt K (unramifiedTwist ρ H q) J r P Q t := by
  apply hasNormalizedEntryAt_unramified hP hQ hU ht hcl ho hO
  intro f hf
  obtain ⟨hw, hb⟩ := hA f hf
  exact hw.remove hb hQ.iwasawa (unramifiedFlat Q K ρ H q hQ.isOpen hQ.iwasawa hQ.trivial)
    ht hθ hz hD hne

/-- To remove a wall singularity it suffices to check meromorphy and
bounded tests on a single curve and agreement after projection to that
curve on compact restrictions of normalized images. -/
theorem SameLeviFamily.hasNormalizedEntryAt_of_curve
    {ι : Type*} [Fintype ι] {H : M →* _root_.Multiplicative (ι → ℤ)}
    {ρ : Representation ℂ M V} {q : ℝ} {O U : Set (ι → ℂ)} {t : ι → ℂ}
    {θ : (ι → ℂ) → ℂ} {σ : ℂ → ι → ℂ}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)}
    {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ}
    (hP : P.HeightData K H) (hQ : Q.HeightData K H)
    (hU : IsOpen U) (ht : t ∈ U) (hcl : U ⊆ closure O) (ho : IsOpen O)
    (hθ : AnalyticOnNhd ℂ θ U) (hz : θ t = 0) (hne : ∀ s ∈ O, θ s ≠ 0)
    (hσ : Tendsto σ (𝓝[≠] (0 : ℂ)) (𝓝 t)) (hO : ∀ᶠ z in 𝓝[≠] (0 : ℂ), σ z ∈ O)
    (hm : P.MeromorphicEntry Q K (unramifiedTwist ρ H q ∘ σ) (fun z => J (σ z) P Q))
    (hr : MeromorphicAt (fun z => r (σ z) P Q) 0)
    (hb : CompactTesting.BoundedTests (fun z => (r (σ z) P Q)⁻¹ •
      (hP.picture ρ q σ).operator (hQ.picture ρ q σ) (fun u => J (σ u) P Q) z))
    (he : ∀ f : ∀ s, P.toParabolic.sections (unramifiedTwist ρ H q s),
      P.Flat K (unramifiedTwist ρ H q) f →
      let g := fun s => ((r s P Q)⁻¹ • J s P Q) (f s)
      ∀ s ∈ O, ∀ k ∈ K, Q.toParabolic.eval _ (g s) k =
        Q.toParabolic.eval _ (g (σ (θ s))) k) :
    HasNormalizedEntryAt K (unramifiedTwist ρ H q) J r P Q t := by
  have hq := unramifiedFlat Q K ρ H q hQ.isOpen hQ.iwasawa hQ.trivial
  obtain ⟨D, hd, h0, hw⟩ := LeviParabolic.MeromorphicEntry.wallExpansion
    (A := fun s => J s P Q) (r := fun s => r s P Q) (σ := σ) hm hr hQ.iwasawa hq
  let W := U ∩ θ ⁻¹' D
  have hW : IsOpen W := hθ.continuousOn.isOpen_inter_preimage hU hd
  have htW : t ∈ W := ⟨ht, show θ t ∈ D by rwa [hz]⟩
  have hclW : W ⊆ closure (W ∩ O) := fun s hs => hW.inter_closure ⟨hs, hcl hs.1⟩
  have hne' : ∀ s ∈ W ∩ O, θ s ≠ 0 := fun s hs => hne s hs.2
  apply hasNormalizedEntryAt_of_wall hP hQ hW htW hclW (hW.inter ho) Set.inter_subset_left
    (fun s hs => hθ s hs.1) hz (D := D) (fun _ hs => hs.2) hne'
  intro f hf
  refine ⟨hw θ _ (fun _ hs => hs.1.2) hne' f hf (fun s hs => he f hf s hs.2), ?_⟩
  exact LeviParabolic.boundedSectionTests_of_curve (A := fun s => J s P Q) (r := fun s => r s P Q)
    hσ ((hσ.eventually (hW.eventually_mem htW)).and hO) (hP.picture ρ q σ)
    (hQ.picture ρ q σ) hq hb hf

end Langlands.Endoscopy.GenericIntertwining
