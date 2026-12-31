import Langlands.Endoscopy.GenericIntertwining.HeightWall

/-! # Specializing an adjacent Plancherel identity on transverse lines -/

noncomputable section
open Filter Topology MeasureTheory Set

namespace Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {S : Set (LeviParabolic M)}
  {ι : Type*} [Fintype ι] {t : ι → ℂ} {L : (ι → ℂ) →L[ℂ] ℂ}
  {π : (ι → ℂ) → Representation ℂ M V}
  {J : ∀ s, SameLeviFamily M (π s)}
  {r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ}

/-- A single denominator gives regularity of the entry off its zeros
and supplies meromorphic expansions along curves avoiding its zeros. -/
theorem MeromorphicOn.entry_domain (hm : SameLeviFamily.MeromorphicOn K S π J)
    (hp : P ∈ S) (hq : Q ∈ S) :
    ∃ D : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ D univ ∧ (∃ s, D s ≠ 0) ∧
      (∀ σ : ℂ → ι → ℂ, (∀ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) ≠ 0) →
        P.AlongCurve Q K π σ (fun s => J s P Q)) ∧
      ∀ s, D s ≠ 0 → P.HolomorphicEntryAt Q K π (fun u => J u P Q) s := by
  obtain ⟨D, hD, hn, he⟩ := hm P hp Q hq
  refine ⟨D, hD, hn, fun _ h => ⟨D, hD, h, he⟩, ?_⟩
  intro s hs f hf
  obtain ⟨n, a, g, ha, hg, e⟩ := he f hf
  refine ⟨n, fun i u => (D u)⁻¹ * a i u, g,
    fun i => ((hD s trivial).inv hs).mul (ha i s trivial), hg, ?_⟩
  filter_upwards [(hD s trivial).continuousAt.eventually_ne hs] with u hu
  simpa only [inv_smul_smul₀ hu, Finset.smul_sum, smul_smul] using
    congrArg (fun v => (D u)⁻¹ • v) (e u hu)

private theorem return_at
    (hP : P.HasFlatExtensions K π)
    (hi : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k)
    (hf : P.HolomorphicEntryAt Q K π (fun s => J s P Q) t)
    (hg : Q.HolomorphicEntryAt P K π (fun s => J s Q P) t)
    (ha : AnalyticAt ℂ (fun s => r s P Q) t)
    (hb : AnalyticAt ℂ (fun s => r s Q P) t)
    (h : ∃ᶠ s in 𝓝 t, ∀ f, J s Q P (J s P Q f) = (r s Q P * r s P Q) • f) :
    ∀ f, J t Q P (J t P Q f) = (r t Q P * r t P Q) • f := by
  have hId : P.HolomorphicEntryAt P K π
      (fun s => Representation.IntertwiningMap.id (P.toParabolic.ind (π s))) t := by
    intro f hflat
    exact ⟨1, fun _ _ => 1, fun _ => f, fun _ => analyticAt_const, fun _ => hflat,
      Eventually.of_forall fun s => by simp⟩
  have he := (hg.comp hf).eq_of_frequently (hId.smul (hb.mul ha)) hP hi
    (h.mono fun s hs => Representation.IntertwiningMap.ext (LinearMap.ext (hs)))
  exact fun f => congrArg (fun T => T f) he

private theorem analytic_of_fibres {v : ι → ℂ} {c : (ι → ℂ) → ℂ} (hv : L v ≠ 0)
    (hc : ∀ s u, L s = L u → c s = c u)
    (hm : MeromorphicAt (fun z : ℂ => c (t + z • v)) 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ c (t + z • v) := by
  let θ := fun s => (L s - L t) / L v
  have hθ (s) : AnalyticAt ℂ θ s :=
    ((L.analyticAt s).sub analyticAt_const).div analyticAt_const hv
  have he : (fun z : ℂ => c (t + z • v)) ∘ θ = c := by
    funext s
    apply hc
    simp only [θ, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    abel
  filter_upwards [hm.eventually_analyticAt] with z hz
  have hz' : θ (t + z • v) = z := by
    simp only [θ, map_add, map_smul, smul_eq_mul, add_sub_cancel_left, mul_div_cancel_right₀ _ hv]
  rw [← hz'] at hz
  exact he ▸ hz.comp (hθ (t + z • v))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- On one line the scalar factors are meromorphic at zero. At points
accumulating at zero they have equal absolute values and the two
unnormalized operators are adjoint in fixed inner product spaces. -/
def LineAdjointTests (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (π : (ι → ℂ) → Representation ℂ M V)
    (J : ∀ s, SameLeviFamily M (π s))
    (r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ)
    (σ : ℂ → ι → ℂ)
    (X : P.FlatPicture K (π ∘ σ)) (Y : Q.FlatPicture K (π ∘ σ)) : Prop :=
  MeromorphicAt (fun z => r (σ z) P Q) 0 ∧ MeromorphicAt (fun z => r (σ z) Q P) 0 ∧
    ∃ (e : P.toParabolic.sections (π (σ 0)) →ₗ[ℂ] E)
      (f : Q.toParabolic.sections (π (σ 0)) →ₗ[ℂ] F), Function.Injective f ∧
      CompactTesting.AdjointTests e f (X.operator Y (fun z => J (σ z) P Q))
        (Y.operator X (fun z => J (σ z) Q P)) (fun z => r (σ z) P Q) (fun z => r (σ z) Q P)

private theorem LineAdjointTests.bounded {v : ι → ℂ}
    (X : P.FlatPicture K (π ∘ fun z : ℂ => t + z • v))
    (Y : Q.FlatPicture K (π ∘ fun z : ℂ => t + z • v))
    (ha : LineAdjointTests E F π J r (fun z : ℂ => t + z • v) X Y)
    (hv : L v ≠ 0)
    (hc : ∀ s u, L s = L u → r s P Q = r u P Q)
    (hd : ∀ s u, L s = L u → r s Q P = r u Q P)
    (hp : P.HasFlatExtensions K π) (hq : Q.HasFlatExtensions K π)
    (hJ : P.AlongCurve Q K π (fun z : ℂ => t + z • v) (fun s => J s P Q))
    (hJ' : Q.AlongCurve P K π (fun z : ℂ => t + z • v) (fun s => J s Q P))
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      P.HolomorphicEntryAt Q K π (fun s => J s P Q) (t + z • v) ∧
      Q.HolomorphicEntryAt P K π (fun s => J s Q P) (t + z • v))
    (hprod : ∃ U : Set (ι → ℂ), Dense U ∧ ∀ s ∈ U,
      ∀ f, J s Q P (J s P Q f) = (r s Q P * r s P Q) • f) :
    CompactTesting.BoundedTests (fun z => (r (t + z • v) P Q)⁻¹ •
      X.operator Y (fun u => J (t + u • v) P Q) z) := by
  obtain ⟨hm, hm', e, f, hf, hadj⟩ := ha
  have hσ : AnalyticOnNhd ℂ (fun z : ℂ => t + z • v) univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  refine hadj.bounded hf (X.meromorphicVectors Y _ (hJ.meromorphic hσ hp X.iwasawa))
    (Y.meromorphicVectors X _ (hJ'.meromorphic hσ hq Y.iwasawa)) hm hm' ?_
  obtain ⟨U, hU, he⟩ := hprod
  apply Eventually.frequently
  filter_upwards [hr, analytic_of_fibres hv hc hm, analytic_of_fibres hv hd hm'] with z hz h₁ h₂ x
  have hi : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k := by
    intro g
    obtain ⟨p, k, e⟩ := X.iwasawa g
    exact ⟨p, p.2, k, k.2, e⟩
  have he' := return_at hp hi hz.1 hz.2 h₁ h₂
    ((mem_closure_iff_frequently.mp (hU (t + z • v))).mono he)
  change (X.fiber z).symm (J _ Q P (Y.fiber z ((Y.fiber z).symm (J _ P Q (X.fiber z x))))) = _
  rw [LinearEquiv.apply_symm_apply, he', map_smul, LinearEquiv.symm_apply_apply]

/-- On an ordered pair with a single height wall, a dense Plancherel
identity and adjoint tests on a dense set of real directions give a
normalized entry over the full parameter space. -/
theorem hasNormalizedEntryAt_of_heightWall_adjoint
    {H : M →* _root_.Multiplicative (ι → ℤ)} {ρ : Representation ℂ M V} {q : ℝ}
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    {μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1)}
    {A : ∀ u, SameLeviFamily M (unramifiedTwist ρ H q u)}
    (hm : SameLeviFamily.MeromorphicOn K S (unramifiedTwist ρ H q) A)
    (hr : RealizesOn S (unramifiedTwist ρ H q) μ A)
    (hp : P ∈ S) (hq : Q ∈ S)
    (hM : IsClosed (M : Set G)) (hH : IsOpen (H.ker : Set M)) (hρ : IsSmooth ρ)
    (hP : P.HeightData K H) (hQ : Q.HeightData K H) (hw : P.HeightWall Q K H L)
    (hc : ∀ s u, L s = L u → r s P Q = r u P Q)
    (hd : ∀ s u, L s = L u → r s Q P = r u Q P)
    (hprod : ∃ U : Set (ι → ℂ), Dense U ∧ ∀ s ∈ U,
      ∀ f, A s Q P (A s P Q f) = (r s Q P * r s P Q) • f)
    (ha : Dense {a : ι → ℝ | let σ := fun z : ℂ => t + z • fun i => (a i : ℂ)
      LineAdjointTests E F (unramifiedTwist ρ H q) A r σ
        (hP.picture ρ q σ) (hQ.picture ρ q σ)}) :
    HasNormalizedEntryAt K (unramifiedTwist ρ H q) A r P Q t := by
  refine hasNormalizedEntryAt_of_heightWall hm hr hp hq hM hH hρ hP hQ hw hc ?_
  obtain ⟨D, hD, hn, hC, hA⟩ := hm.entry_domain hp hq
  obtain ⟨B, hB, hb, hC', hA'⟩ := hm.entry_domain hq hp
  obtain ⟨s, hs⟩ := (isOpen_dense_ne_zero hD hn hB hb).2.nonempty
  have hDB := hD.mul hB
  have hdir := dense_transverse_at_one hDB ⟨s, mul_ne_zero hs.1 hs.2⟩ hw.nonzero t
  have ho : IsOpen {a : ι → ℝ | let v := fun i => (a i : ℂ)
      L v ≠ 0 ∧ D (t + v) * B (t + v) ≠ 0} := by
    have hv : Continuous (fun a : ι → ℝ => fun i => (a i : ℂ)) := by fun_prop
    exact (isOpen_ne_fun (L.continuous.comp hv) continuous_const).inter
      (isOpen_ne_fun (hDB.continuous.comp (continuous_const.add hv)) continuous_const)
  apply (hdir.inter_of_isOpen_left ha ho).mono
  intro a h
  let v := fun i => (a i : ℂ)
  let σ := fun z : ℂ => t + z • v
  have hσ : AnalyticOnNhd ℂ σ univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₁ : D (σ 1) * B (σ 1) ≠ 0 := by
    simpa [σ] using (show D (t + v) * B (t + v) ≠ 0 from h.1.2)
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) ≠ 0 ∧ B (σ z) ≠ 0 := by
    by_contra hn'
    have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), D (σ z) * B (σ z) = 0 := by
      simp only [← mul_ne_zero_iff] at hn'
      exact hn'
    exact h₁ (congrFun ((hDB.comp hσ (mapsTo_univ _ _)).eq_of_frequently_eq
      (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) 1)
  refine ⟨h.2.1, LineAdjointTests.bounded (hP.picture ρ q σ) (hQ.picture ρ q σ)
    h.2 h.1.1 hc hd (unramifiedFlat P K ρ H q hP.isOpen hP.iwasawa hP.trivial)
    (unramifiedFlat Q K ρ H q hQ.isOpen hQ.iwasawa hQ.trivial)
    (hC σ (hne.mono fun _ hz => hz.1)) (hC' σ (hne.mono fun _ hz => hz.2)) ?_ hprod⟩
  exact hne.mono fun _ hz => ⟨hA _ hz.1, hA' _ hz.2⟩

end Langlands.Endoscopy.GenericIntertwining.SameLeviFamily
