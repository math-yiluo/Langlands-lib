import Langlands.Endoscopy.Weighted.UnitSlice
import Langlands.Endoscopy.Weighted.OrbitValuesProof
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.Endoscopy.Weighted.UnitParabolicProof
import Langlands.Endoscopy.Weighted.ParabolicIncidenceProof
import Langlands.Endoscopy.Weighted.UnitIntegrabilityProof

/-! # Equisingular unit slices from point integrals in a parabolic chart: proof -/

noncomputable section
open Filter Topology MeasureTheory Langlands.LocalField Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s e l

/-- A subgroup whose left coset space is Hausdorff is closed: it is the preimage of
the point `H 1` under the continuous projection. -/
theorem isClosed_of_t2Space_leftQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [T2Space (LeftQuotient H)] :
    IsClosed (H : Set G) := by
  have h : IsClosed (leftQuotientMap H ⁻¹' {leftQuotientMap H 1}) :=
    isClosed_singleton.preimage (leftQuotient_isOpenQuotientMap H).continuous
  have heq : (H : Set G) = leftQuotientMap H ⁻¹' {leftQuotientMap H 1} := by
    ext g
    constructor
    · intro hg
      change Quotient.mk _ g = Quotient.mk _ 1
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using H.inv_mem hg))
    · intro hg
      have h1 := QuotientGroup.rightRel_apply.mp (Quotient.exact hg)
      simpa using h1
  rw [heq]
  exact h

/-- `LeviFiberIntegrabilityStatement` for the Levi `H` itself, identified with
itself by the identity, with arbitrary Borel structures on the three coset spaces
and the same Haar measure on `Z` inside `G` and inside `H`. -/
theorem integrable_twistedIntegrand_of_leviFiber
    (hL : LeviFiberIntegrabilityStatement.{u,v,u})
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {H Z : Subgroup G} (hH : IsClosed (H : Set G)) (hZ : IsClosed (Z : Set G)) (hZH : Z ≤ H)
    [mH : MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [mZ : MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
    [mA : MeasurableSpace (LeftQuotient (Z.subgroupOf H))]
    [BorelSpace (LeftQuotient (Z.subgroupOf H))]
    {dg : Measure G} [dg.IsHaarMeasure]
    {dm : Measure H} [dm.IsHaarMeasure] [dm.IsMulRightInvariant] {ν : Measure (LeftQuotient H)}
    (hν : IsCompatible H dg dm ν)
    {dz : Measure Z} [dz.IsHaarMeasure] [dz.IsMulRightInvariant] {νZ : Measure (LeftQuotient Z)}
    (hνZ : IsCompatible Z dg dz νZ)
    {dzH : Measure (Z.subgroupOf H)} [dzH.IsHaarMeasure] [dzH.IsMulRightInvariant]
    {νA : Measure (LeftQuotient (Z.subgroupOf H))}
    (hνA : IsCompatible (Z.subgroupOf H) dm dzH νA)
    (hsame : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH) dzH = dz)
    {X : Type v} (B : TwistedSpace G X) (p : X) (hp : Z ≤ B.centralizer p)
    (ω : G →* ℂˣ) (hω : ∀ z : Z, ω z = 1) (f : X → ℂ) (v : G → ℂ)
    (hv : ∀ z : Z, ∀ g, v (z.val * g) = v g) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (hωK : ∀ k ∈ K, ω k = 1)
    (hfK : ∀ k ∈ K, ∀ x, f (B.conj k x) = f x)
    (hvK : ∀ m : H, ∀ g k, k ∈ K → v (m.val * g * k) = v g)
    (hT : ∃ T : Set (LeftQuotient H), IsCompact T ∧
      ∀ g, f (B.conj g p) ≠ 0 → leftQuotientMap H g ∈ T)
    (hfib : ∀ g, Integrable (fun q : LeftQuotient (Z.subgroupOf H) =>
      f (B.conj (q.out.val * g) p) * (ω q.out.val : ℂ)) νA) :
    StronglyMeasurable (twistedIntegrand B p Z hp ω hω f v hv) ∧
      Integrable (twistedIntegrand B p Z hp ω hω f v hv) νZ := by
  obtain rfl : mH = borel _ := BorelSpace.measurable_eq
  obtain rfl : mZ = borel _ := BorelSpace.measurable_eq
  obtain rfl : mA = borel _ := BorelSpace.measurable_eq
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set G))
  have hA : IsClosed ((Z.subgroupOf H : Subgroup H) : Set H) :=
    hZ.preimage continuous_subtype_val
  let O : OrbitMeasure dg H := { closed := hH, dh := dm, ν := ν, compat := hν }
  let R : OrbitMeasure dg Z := { closed := hZ, dh := dz, ν := νZ, compat := hνZ }
  let L : OrbitMeasure dm (Z.subgroupOf H) := { closed := hA, dh := dzH, ν := νA, compat := hνA }
  let P : OuterMeasures O (ContinuousMulEquiv.refl H) R L :=
    { sub := hZH
      large := MeasurePreserving.id dm
      i := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH
      small := ⟨(HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZH).continuous.measurable,
        hsame⟩
      comm := fun _ => rfl }
  exact hL P B p hp ω hω f v hv K hK hωK hfK hvK hT hfib

namespace LeviSlices

variable {A : Tests.{u,v}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {R : Ordinary A} {O : OrbitalSpace A p} (D : LeviSlices.{u,v,s,e} R O)

/-- The closed chart of a contracting radical is injective on the Levi points. -/
theorem incl_injective_of_contractingRadical [TopologicalSpace R.X] {N : Subgroup R.G} {a : R.G}
    (h : ContractingRadical R.space D.incl N a) : Function.Injective D.incl := by
  intro x x' hx
  have h1 := h.chart.injective (a₁ := (x, 1)) (a₂ := (x', 1)) (by
    change R.space.left 1 (D.incl x) = R.space.left 1 (D.incl x')
    rw [R.space.one_left, R.space.one_left, hx])
  exact congrArg Prod.fst h1

/-- The Levi Haar measure is σ-finite, the Levi being a closed subgroup of a
σ-compact group. -/
theorem sFinite_dm [LocallyCompactSpace R.G] (hM : IsClosed (D.M : Set R.G)) : SFinite D.dm := by
  have := D.sc
  have := D.haar
  have : SigmaCompactSpace D.M := hM.sigmaCompactSpace
  infer_instance

/-- The quotient measure is σ-finite, being finite on compact sets of the
σ-compact coset space. -/
theorem sFinite_ν [LocallyCompactSpace R.G] : SFinite D.ν := by
  have := D.sc
  have := D.right
  have := D.compatible.regular
  have : SecondCountableTopology (LeftQuotient D.M) :=
    (leftQuotient_isOpenQuotientMap D.M).secondCountableTopology
  have : LocallyCompactSpace (LeftQuotient D.M) := leftQuotient_locallyCompactSpace D.M
  infer_instance

/-- At a point of a neighborhood over which the incidence is proper, the point
integrals give the point formulas: the kernel vanishing and the uniqueness of the
Levi distribution come from the surjectivity of the test map, and the ambient
integrand is strongly measurable and integrable by the Levi fiber integrability. -/
theorem pointFormulas_of_pointIntegrals (hL : LeviFiberIntegrabilityStatement.{u,u,u})
    [T2Space R.G] [LocallyCompactSpace R.G] (hM : IsClosed (D.M : Set R.G))
    (hinj : Function.Injective D.incl) (hcont : Continuous D.groupEquiv.symm)
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Δ : Y → F} {U : Set Y} (hprop : IsProperMap (fun z : D.incidence U => z.val.1))
    {y : Y} (hy : y ∈ U) (h : D.PointIntegrals.{u,v,t,s,e,l} F Δ y) :
    D.PointFormulas.{u,v,s,t,l,e} F Δ y := by
  have := D.sc
  have := D.haar
  have := D.right
  have := R.measure.haar
  refine ⟨hinj, hcont, fun x hx hstab => ?_⟩
  obtain ⟨H, hZ, hω, L, N, i1, i2, i3, i4, i5, i6, α, β, τ, hβ, hα, hlevi, hr⟩ := h x hx hstab
  have := H.haar
  have := H.haarM
  have hα' : (twistedDiscriminantFactor F α : ℂ) ≠ 0 := by exact_mod_cast hα
  refine ⟨H, hZ, hω, L, N, i1, i2, i3, i4, i5, i6, α, β, hβ, hα,
    fun f => ⟨(hlevi f).1, fun hf => ?_⟩, fun τ' hτ' => ?_⟩
  · have h0 := (hlevi f).2
    rw [hf, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hα'
  · have hττ : τ' = τ := by
      apply LinearMap.ext
      intro q
      obtain ⟨f, rfl⟩ := O.onto q
      rw [hτ' f, (hlevi f).2]
    subst hττ
    let K : OpenSubgroup R.G := ⟨R.measure.K, R.measure.isOpen⟩
    have hfK : ∀ k ∈ K, ∀ q : R.X,
        R.coset.indicator (fun _ => (1 : ℂ)) (R.space.conj k q) =
          R.coset.indicator (fun _ => (1 : ℂ)) q := by
      intro k hk q
      classical
      simp only [Set.indicator_apply, R.conj_mem_coset_iff_via_chart (k := k) hk q]
    have hT : ∃ T : Set (LeftQuotient D.M), IsCompact T ∧
        ∀ g, R.coset.indicator (fun _ => (1 : ℂ)) (R.space.conj g (D.incl x)) ≠ 0 →
          leftQuotientMap D.M g ∈ T := by
      refine ⟨(fun z : D.incidence U => z.val.2) ''
          ((fun z : D.incidence U => z.val.1) ⁻¹' {⟨y, hy⟩}),
        (hprop.isCompact_preimage isCompact_singleton).image
          (continuous_snd.comp continuous_subtype_val), fun g hg => ?_⟩
      have hmem : R.space.conj g (D.incl x) ∈ R.coset := (Set.indicator_apply_ne_zero.mp hg).1
      exact ⟨⟨(⟨y, hy⟩, leftQuotientMap D.M g), g, x, rfl, hx, hmem⟩, rfl, rfl⟩
    have hfib : ∀ g, Integrable (fun q : LeftQuotient (H.Z.subgroupOf D.M) =>
        R.coset.indicator (fun _ => (1 : ℂ)) (R.space.conj (q.out.val * g) (D.incl x)) *
          (D.ω q.out.val : ℂ)) H.νM := by
      intro g
      refine (hlevi (D.test g)).1.congr (Filter.Eventually.of_forall fun q => ?_)
      change D.test g _ * _ = _
      rw [D.unit, D.incl_symm_inv_smul, ← R.space.conj_mul]
    have hint := integrable_twistedIntegrand_of_leviFiber hL hM H.closed H.sub D.compatible
      H.ambient H.levi H.same R.space (D.incl x) hZ D.ω hω (R.coset.indicator fun _ => 1)
      (fun g => twistedWeight D.Φ D.a (D.height g)) (fun z g => D.weight_mul_left H z g)
      K R.measure.isCompact D.unramified hfK D.invariant hT hfib
    exact ⟨hint.1, hint.2, hr⟩

end LeviSlices

/-- The slice statement from the slice incidence and the Levi fiber
integrability. -/
theorem unitSlice_of (hS : SliceIncidenceStatement.{u,v,s,e})
    (hL : LeviFiberIntegrabilityStatement.{u,u,u}) :
    UnitSliceStatement.{u,v,t,s,e,l} := by
  intro F _ _ _ _ A Y _ _ _ _ p R _ _ _ _ O D N a c Δ hB hcont hunit hCR hiso hdec hΔc hΔ0 hev
  have hM : IsClosed (D.M : Set R.G) := isClosed_of_t2Space_leftQuotient D.M
  obtain ⟨U, hU, hprop⟩ := hS D N a c hB hCR hiso hdec
  have hinj := D.incl_injective_of_contractingRadical hCR
  have hdata : D.UnitData.{u,v,t,e,l,s} F c :=
    ⟨inferInstance, inferInstance, hM, D.sFinite_dm hM, D.sFinite_ν, ⟨U, hU, hprop⟩, Δ, hΔc, hΔ0,
      (hev.and (Filter.eventually_of_mem hU fun y hy => hy)).mono fun y hy =>
        ⟨hy.1.1, D.pointFormulas_of_pointIntegrals hL hM hinj hcont hprop hy.2 hy.1.2⟩⟩
  refine ⟨hdata, ?_⟩
  obtain ⟨-, -, hM', hdm, hν, hinc, Δ', hΔc', hΔ0', hev'⟩ := hdata
  exact orbitalSlices.2.2 F A Y p R O D c ⟨inferInstance, inferInstance, hM', hdm, hν, hinc, Δ',
    hΔc', hΔ0', hev'.mono fun y hy =>
      ⟨hy.1, (orbitValues.2.2.2 A Y p O hunit).2 F R D Δ' y hy.2⟩⟩

/-- **Equisingular unit slices from point integrals in a parabolic chart.** -/
theorem unitSlice : UnitSliceStatement.{u,v,t,s,e,l} :=
  unitSlice_of parabolicIncidenceStatement.{u,v,u,s,e}.2.1 leviFiberIntegrability

end Langlands.Endoscopy.Weighted.Unramified
