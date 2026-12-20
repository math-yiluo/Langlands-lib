import Langlands.Endoscopy.Weighted.OrbitalSlices
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # Equisingular orbital integrals in stages: proof -/

noncomputable section
open Filter Topology MeasureTheory Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.LocalField ProbabilityTheory
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v s e t l

/-! ## The relative discriminant -/

section Discriminant

variable {F : Type*} [Field F] {L N : Type*} [AddCommGroup L] [Module F L]
  [FiniteDimensional F L] [AddCommGroup N] [Module F N] [FiniteDimensional F N]

/-- With an invertible transverse block, the kernel of `1 - (α ⊕ β)` is the
kernel of `1 - α`, and the determinant modulo the kernel factors. -/
theorem twistedDiscriminant_prodCongr (α : L ≃ₗ[F] L) (β : N ≃ₗ[F] N)
    (hβ : (1 - β.toLinearMap).det ≠ 0) :
    twistedDiscriminant F (α.prodCongr β) =
      twistedDiscriminant F α * (1 - β.toLinearMap).det := by
  have hinj : Function.Injective ⇑((1 : Module.End F N) - β.toLinearMap) :=
    ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hβ))).1
  have h : (1 : Module.End F (L × N)) - (α.prodCongr β).toLinearMap =
      (1 - α.toLinearMap).prodMap (1 - β.toLinearMap) := by
    refine LinearMap.ext fun z => Prod.ext ?_ ?_ <;> simp
  change detModuloKernel (1 - (α.prodCongr β).toLinearMap) =
    detModuloKernel (1 - α.toLinearMap) * _
  rw [h, LeviDiscriminant.detModuloKernel_prodMap _ _ hinj]

/-- The square-root discriminant factor of `α ⊕ β` is that of `α` times
`|det (1 - β)|^{1/2}`. -/
theorem twistedDiscriminantFactor_prodCongr [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (α : L ≃ₗ[F] L) (β : N ≃ₗ[F] N)
    (hβ : (1 - β.toLinearMap).det ≠ 0) :
    (twistedDiscriminantFactor F (α.prodCongr β) : ℂ) =
      (twistedDiscriminantFactor F α : ℂ) *
        (Real.sqrt (residueNormalizedAbsoluteValue F (1 - β.toLinearMap).det) : ℂ) := by
  rw [twistedDiscriminantFactor, twistedDiscriminantFactor, twistedDiscriminant_prodCongr α β hβ,
    map_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _), Complex.ofReal_mul]

end Discriminant

/-- The normalized absolute value is locally constant away from zero. -/
theorem eventually_residueNormalizedAbsoluteValue_eq {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {a : F} (ha : a ≠ 0) :
    ∀ᶠ z in 𝓝 a, residueNormalizedAbsoluteValue F z = residueNormalizedAbsoluteValue F a := by
  have hpos : 0 < residueNormalizedAbsoluteValue F a := (residueNormalizedAbsoluteValue F).pos ha
  have hcont : Continuous fun z => residueNormalizedAbsoluteValue F (z - a) :=
    (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (continuous_id.sub continuous_const)
  have ht : Tendsto (fun z => residueNormalizedAbsoluteValue F (z - a)) (𝓝 a) (𝓝 0) := by
    simpa only [sub_self, map_zero] using hcont.tendsto a
  filter_upwards [ht.eventually (gt_mem_nhds hpos)] with z hz
  apply le_antisymm
  · calc residueNormalizedAbsoluteValue F z
        = residueNormalizedAbsoluteValue F ((z - a) + a) := by rw [sub_add_cancel]
      _ ≤ max (residueNormalizedAbsoluteValue F (z - a)) (residueNormalizedAbsoluteValue F a) :=
          residueNormalizedAbsoluteValue_add_le_max F _ _
      _ = residueNormalizedAbsoluteValue F a := max_eq_right hz.le
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : residueNormalizedAbsoluteValue F a ≤
        max (residueNormalizedAbsoluteValue F (a - z)) (residueNormalizedAbsoluteValue F z) := by
      simpa only [sub_add_cancel] using residueNormalizedAbsoluteValue_add_le_max F (a - z) z
    rw [(residueNormalizedAbsoluteValue F).map_sub a z] at h1
    exact absurd h1 (not_le.2 (max_lt hz hlt))

/-- A compact subset of the target of an open surjection from a weakly locally
compact space is covered by the image of a compact set. -/
theorem exists_isCompact_image_superset {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [WeaklyLocallyCompactSpace X] {f : X → W} (hf : IsOpenMap f) (hs : Function.Surjective f)
    {Q : Set W} (hQ : IsCompact Q) : ∃ C : Set X, IsCompact C ∧ Q ⊆ f '' C := by
  choose x hx using hs
  choose K hK hKn using fun w => exists_compact_mem_nhds (x w)
  obtain ⟨T, -, hT⟩ := hQ.elim_nhds_subcover (fun w => f '' K w) (fun w _ => by
    simpa only [hx] using hf.image_mem_nhds (hKn w))
  refine ⟨⋃ w ∈ T, K w, T.isCompact_biUnion fun w _ => hK w, fun q hq => ?_⟩
  obtain ⟨w, hw, z, hz, rfl⟩ := Set.mem_iUnion₂.1 (hT hq)
  exact ⟨z, Set.mem_iUnion₂.2 ⟨w, hw, hz⟩, rfl⟩

/-! ## Integration in stages at the chosen representatives -/

section Stages

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Z H : Subgroup G}
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  [MeasurableSpace (LeftQuotient (Z.subgroupOf H))] [BorelSpace (LeftQuotient (Z.subgroupOf H))]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μZ : Measure Z} [μZ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZ] [μZ.IsOpenPosMeasure]
  {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH] [SFinite μH]
  {μZH : Measure (Z.subgroupOf H)} [μZH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μZH]
  {νZ : Measure (LeftQuotient Z)} {νH : Measure (LeftQuotient H)}
  {νZH : Measure (LeftQuotient (Z.subgroupOf H))}

/-- Disintegration of an integrable function on `Z \ G` along `H \ G`, with
the fiber integral over `H g` computed at the chosen representative `g`:
the fiber integrals form an integrable function on `H \ G` whose integral is
the integral on `Z \ G`. -/
theorem integrable_integral_in_stages_out
    (hνZ : IsCompatible Z μG μZ νZ)
    (hZ : IsClosed (Z : Set G)) (hH : IsClosed (H : Set G)) (hZH : Z ≤ H)
    (hμZ : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) μZH = μZ)
    (hνH : IsCompatible H μG μH νH) (hνZH : IsCompatible (Z.subgroupOf H) μH μZH νZH)
    (Φ : LeftQuotient Z → ℂ) (hΦ : StronglyMeasurable Φ) (hiΦ : Integrable Φ νZ) :
    Integrable (fun p : LeftQuotient H =>
        ∫ q, Φ (relativeLeftQuotientMap Z H p.out q) ∂νZH) νH ∧
      ∫ p, (∫ q, Φ (relativeLeftQuotientMap Z H p.out q) ∂νZH) ∂νH = ∫ q, Φ q ∂νZ := by
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction Z hZ μZ
  let κ := quotientInStagesKernel (Z := Z) (μH := μH) hH ρ
  have hcomp : κ ∘ₘ νH = νZ := hνZ.quotientInStagesKernel_comp hZ hH hνH hρ
  have hκ : ∀ p : LeftQuotient H,
      (∫ q, Φ (relativeLeftQuotientMap Z H p.out q) ∂νZH) = ∫ q, Φ q ∂κ p := by
    intro p
    have hp : leftQuotientMap H p.out = p := Quotient.out_eq p
    conv_rhs => rw [← hp]
    rw [show κ (leftQuotientMap H p.out) = _ from
        hνZH.quotientInStagesKernel_mk hZ hH hZH hμZ hρ p.out,
      integral_map_of_stronglyMeasurable
        (continuous_relativeLeftQuotientMap Z H p.out).measurable hΦ]
  have hi : Integrable Φ ((κ ∘ₖ Kernel.const Unit νH) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply, hcomp]
  simp_rw [hκ]
  refine ⟨?_, ?_⟩
  · simpa only [Kernel.const_apply] using hi.integral_comp
  · have h := Kernel.integral_comp hi
    simp only [Kernel.const_apply, Kernel.comp_const, hcomp] at h
    exact h.symm

end Stages

namespace LeviSlices

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p} (D : LeviSlices.{u,v,s,e} R O)

/-! ## The integrand on the fibers over the Levi quotient -/

/-- The inverse of the Levi element corresponding to `h` acts on the class
space by conjugation by `h` in the ambient space. -/
theorem incl_symm_inv_smul (h : D.M) (x : O.X) :
    D.incl ((D.groupEquiv.symm h)⁻¹ • x) = R.space.conj h.val (D.incl x) := by
  rw [D.conjugation, map_inv, MulEquiv.apply_symm_apply, Subgroup.coe_inv, inv_inv]

/-- The weight is invariant under left translation by the centralizing subgroup. -/
theorem weight_mul_left (H : D.OrbitMeasures) (z : H.Z) (g : R.G) :
    twistedWeight D.Φ D.a (D.height (z.val * g)) = twistedWeight D.Φ D.a (D.height g) := by
  simpa only [mul_one] using D.invariant ⟨z.val, H.sub z.property⟩ g 1 (one_mem _)

/-- On the fiber over `M g` the ambient integrand of the unit is the Levi
integrand of the restricted unit `D.test g`, times the character and the
weight at `g`. -/
theorem twistedIntegrand_relativeLeftQuotientMap (H : D.OrbitMeasures) (x : O.X)
    (hZ : H.Z ≤ R.space.centralizer (D.incl x)) (hω : ∀ z : H.Z, D.ω z = 1)
    (hv : ∀ z : H.Z, ∀ g, twistedWeight D.Φ D.a (D.height (z.val * g)) =
      twistedWeight D.Φ D.a (D.height g))
    (g : R.G) (q : LeftQuotient (H.Z.subgroupOf D.M)) :
    twistedIntegrand R.space (D.incl x) H.Z hZ D.ω hω (R.coset.indicator fun _ => 1)
        (fun g => twistedWeight D.Φ D.a (D.height g)) hv
        (relativeLeftQuotientMap H.Z D.M g q) =
      D.leviOrbit H x (D.test g) q *
        ((D.ω g : ℂ) * twistedWeight D.Φ D.a (D.height g)) := by
  have hq : leftQuotientMap (H.Z.subgroupOf D.M) q.out = q := Quotient.out_eq q
  conv_lhs => rw [← hq, relativeLeftQuotientMap_mk]
  change R.coset.indicator (fun _ => (1 : ℂ)) (R.space.conj (q.out.val * g) (D.incl x)) *
      (D.ω (q.out.val * g) : ℂ) * twistedWeight D.Φ D.a (D.height (q.out.val * g)) = _
  have hw : twistedWeight D.Φ D.a (D.height (q.out.val * g)) =
      twistedWeight D.Φ D.a (D.height g) := by
    simpa only [mul_one] using D.invariant q.out g 1 (one_mem _)
  rw [leviOrbit, D.unit, D.incl_symm_inv_smul, ← R.space.conj_mul, map_mul, Units.val_mul, hw]
  ring

/-- The weighted Levi integral of the restricted unit at a representative is
the discriminant of the Levi block times the fiber integral. -/
theorem integrand_out_eq (H : D.OrbitMeasures) (x : O.X) (τ : Dist A) (d : ℂ)
    (hlevi : ∀ f, τ (O.test f) = d * ∫ q, D.leviOrbit H x f q ∂H.νM)
    (φ : LeftQuotient H.Z → ℂ)
    (hφ : ∀ g q, φ (relativeLeftQuotientMap H.Z D.M g q) =
      D.leviOrbit H x (D.test g) q * ((D.ω g : ℂ) * twistedWeight D.Φ D.a (D.height g)))
    (g : R.G) :
    D.integrand τ g = d * ∫ q, φ (relativeLeftQuotientMap H.Z D.M g q) ∂H.νM := by
  simp_rw [hφ]
  rw [integral_mul_const, integrand, hlevi]
  ring

/-! ## Orbital presentations give generators -/

/-- An orbital presentation of `τ` at `y` places `τ` among the generators of
the sliced integration formula at `y`. -/
theorem mem_generators [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [T2Space R.G] [LocallyCompactSpace R.G] [SFinite D.dm] [SFinite D.ν]
    (hM : IsClosed (D.M : Set R.G)) (Δ : Y → F) (y : Y) (hΔ : Δ y ≠ 0)
    (hratio : D.ratio y = (Real.sqrt (residueNormalizedAbsoluteValue F (Δ y)) : ℂ))
    (τ : Dist A) (hτ : D.Orbital.{u,v,s,e,t,l} F Δ y τ) : τ ∈ D.generators y := by
  obtain ⟨x, hx, H, hZ, hω, L, N, _, _, _, _, _, _, α, β, hβ, hlevi, hφm, hφi, hr⟩ := hτ
  have := D.sc
  have := D.right
  have := D.haar
  have := H.haar
  have := H.haarM
  have := R.measure.haar
  have hsupp : τ ∈ geometricAt A (classFilter p y) := by
    have h := (O.fiberSupport (Set.finite_singleton y) τ).2 (fun f hf => by
      change τ (O.test f) = 0
      have h0 : D.leviOrbit H x f = fun _ => 0 := by
        funext q
        rw [leviOrbit, hf _ (by rw [Set.mem_preimage, Set.mem_singleton_iff, O.invariant, hx]),
          zero_mul]
      rw [(hlevi f).2, h0, integral_zero, mul_zero])
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left] using h
  have hdisc := twistedDiscriminantFactor_prodCongr α β (hβ ▸ hΔ)
  rw [hβ, ← hratio] at hdisc
  obtain ⟨hint, heq⟩ := integrable_integral_in_stages_out H.ambient H.closed hM H.sub H.same
    D.compatible H.levi _ hφm hφi
  have hpt := D.integrand_out_eq H x τ _ (fun f => (hlevi f).2) _
    (D.twistedIntegrand_relativeLeftQuotientMap H x hZ hω (D.weight_mul_left H))
  refine ⟨hsupp, ?_, ?_⟩
  · simp_rw [hpt]
    exact hint.const_mul _
  · simp_rw [hpt]
    rw [integral_const_mul, heq, hr, hdisc]
    ring

/-! ## Proper incidence and local generation give the slice criterion -/

/-- Properness of the incidence over a neighborhood, local constancy of the
discriminant and local generation by orbital presentations give `AtClass`. -/
theorem atClass_of_orbitData [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (c : Y) (hc : D.OrbitData.{u,v,s,e,t,l} F c) : D.AtClass c := by
  obtain ⟨_, _, hM, _, _, ⟨U, hU, hprop⟩, Δ, hΔc, hΔ0, hev⟩ := hc
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  have hC' : IsCompact ((Subtype.val : U → Y) ⁻¹' C) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hCU]
    exact hCc
  have hQ : IsCompact ((fun z : D.incidence U => z.val.2) ''
      ((fun z : D.incidence U => z.val.1) ⁻¹' ((Subtype.val : U → Y) ⁻¹' C))) :=
    (hprop.isCompact_preimage hC').image (continuous_snd.comp continuous_subtype_val)
  obtain ⟨K, hK, hQK⟩ := exists_isCompact_image_superset
    (leftQuotient_isOpenQuotientMap D.M).isOpenMap
    (leftQuotient_isOpenQuotientMap D.M).surjective hQ
  refine ⟨K, hK, ?_⟩
  have habs : ∀ᶠ y in 𝓝 c, residueNormalizedAbsoluteValue F (Δ y) =
      residueNormalizedAbsoluteValue F (Δ c) :=
    hΔc.eventually (eventually_residueNormalizedAbsoluteValue_eq hΔ0)
  have hcr := hev.self_of_nhds.1
  filter_upwards [hC, habs, hev] with y hyC hyabs hy
  obtain ⟨hyr, hyspan⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · intro g x hx hmem
    have hz : ((⟨y, hCU hyC⟩ : U), leftQuotientMap D.M g) ∈ D.incidence U :=
      ⟨g, x, rfl, hx, hmem⟩
    obtain ⟨k, hk, hkg⟩ := hQK ⟨⟨_, hz⟩, hyC, rfl⟩
    have hrel : g * k⁻¹ ∈ D.M := QuotientGroup.rightRel_apply.mp (Quotient.exact hkg)
    refine ⟨⟨(g * k⁻¹)⁻¹, D.M.inv_mem hrel⟩, ?_⟩
    simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right] using hk
  · rw [hyr, hcr, hyabs]
  · have hΔy : Δ y ≠ 0 := by
      intro h0
      apply hΔ0
      rw [← (residueNormalizedAbsoluteValue F).eq_zero, ← hyabs, h0, map_zero]
    exact hyspan.trans (Submodule.span_mono fun τ hτ => D.mem_generators F hM Δ y hΔy hyr τ hτ)

end LeviSlices

/-- The three assertions of `OrbitalSlicesStatement`. -/
theorem orbitalSlices : OrbitalSlicesStatement.{u,v,s,e,t,l} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ L N _ _ _ _ _ _ α β hβ
    exact twistedDiscriminant_prodCongr α β hβ
  · intro F _ _ _ _ A Y _ _ _ _ p R O D _ _ _ _ hM Δ y hΔ hratio τ hτ
    exact D.mem_generators F hM Δ y hΔ hratio τ hτ
  · intro F _ _ _ _ A Y _ _ _ _ p R O D c hc
    exact D.atClass_of_orbitData F c hc

end Langlands.Endoscopy.Weighted.Unramified
