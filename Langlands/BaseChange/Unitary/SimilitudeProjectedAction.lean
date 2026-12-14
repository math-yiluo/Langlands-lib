import Langlands.BaseChange.Unitary.SimilitudeLevelSummand
import Langlands.Representation.Smooth.SmoothPart.BasicProof
import Langlands.Representation.Unitary.FixedVectorOperatorAlgebra
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace
import Langlands.Analysis.CompactCharacterTrace

/-! # Local action with a fixed outside operator -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Langlands.BaseChange.Unitary

open MeasureTheory HarmonicAnalysis UnitaryOccurrence Analysis.OperatorIdeals

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
  [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃* G) (R : SchwartzBruhat G → H →L[ℂ] H)

/-- A family of local convolutions composed with a fixed twisted operator. -/
structure ProjectedAction where
  π : G →* H →L[ℂ] H
  isometry : ∀ g x, ‖π g x‖ = ‖x‖
  continuous : ∀ x, Continuous (fun g => π g x)
  outside : H →L[ℂ] H
  twist : ∀ g x, outside (π g x) = π (θ g) (outside x)
  inverseContinuous : Continuous θ.symm
  integral : ∀ f x, R f x = ∫ g, f g • π g (outside x) ∂μ
  finite : ∀ f, FiniteDimensional ℂ (R f).toLinearMap.range

namespace ProjectedAction

variable {μ θ R} (A : ProjectedAction μ θ R)

/-- Smooth vectors lying in the actual image of the outside operator. -/
def space : Subrepresentation (toRep A.π) where
  toSubmodule := smoothVectors (toRep A.π) ⊓ A.outside.toLinearMap.range
  apply_mem_toSubmodule g := by
    rintro x ⟨hx, y, rfl⟩
    refine ⟨isSmoothVector_apply g hx, A.π (θ.symm g) y, ?_⟩
    change A.outside (A.π (θ.symm g) y) = A.π g (A.outside y)
    rw [A.twist, θ.apply_symm_apply]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [BorelSpace G]
  [CompleteSpace H] [μ.IsHaarMeasure] in
/-- The subrepresentation inherits the invariant positive definite form. -/
theorem unitary : IsUnitarizable A.space.toRepresentation := by
  have hu : IsUnitarizable (toRep A.π) :=
    ⟨⟨InnerProductSpace.toCore, fun g =>
      (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (A.π g)).mp (A.isometry g)⟩⟩
  let i : A.space.toRepresentation.IntertwiningMap (toRep A.π) :=
    ⟨A.space.toSubmodule.subtype, fun _ => rfl⟩
  exact hu.of_injective i Subtype.val_injective

/-- The outside operator restricts to a twisted endomorphism of its smooth image. -/
def twistMap : A.space.toRepresentation.IntertwiningMap
    (A.space.toRepresentation.comp θ.toMonoidHom) where
  toLinearMap := (A.outside.toLinearMap.comp A.space.toSubmodule.subtype).codRestrict
    A.space.toSubmodule (by
      intro x
      refine ⟨?_, x.val, rfl⟩
      obtain ⟨K, hK⟩ := x.property.1
      refine ⟨K.comap θ.symm.toMonoidHom A.inverseContinuous, fun k => ?_⟩
      have h : A.π (θ.symm k.val) x.val = x.val := hK ⟨_, k.property⟩
      change A.π k.val (A.outside x.val) = A.outside x.val
      have he := A.twist (θ.symm k.val) x.val
      rw [h, θ.apply_symm_apply] at he
      exact he.symm)
  isIntertwining' g := by
    ext x
    exact A.twist g x.val

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [μ.IsHaarMeasure] in
private theorem subgroup_apply (K : OpenSubgroup G) (hc : IsCompact (K : Set G))
    (x : H) (hx : ∀ g ∈ K, A.π g (A.outside x) = A.outside x) :
    R (Hecke.TestFunction.subgroupIndicator K hc) x = μ.real (K : Set G) • A.outside x := by
  rw [A.integral, ← integral_indicator_const (A.outside x) K.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with g
  by_cases hg : g ∈ K
  · simp [hx g hg, hg]
  · simp [hg]

/-- Applying the subgroup operator to preimages controls the entire fixed space. -/
theorem admissible : IsAdmissible A.space.toRepresentation := by
  constructor
  · intro x
    obtain ⟨K, hK⟩ := x.property.1
    exact ⟨K, fun k => Subtype.ext (hK k)⟩
  intro U
  obtain ⟨K, hKU, hc, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
  let F := fixedVectors A.space.toRepresentation U.toSubgroup
  let B := R (Hecke.TestFunction.subgroupIndicator K hc)
  let i : F →ₗ[ℂ] H := A.space.toSubmodule.subtype.comp F.subtype
  have hr (x : F) : i x ∈ B.toLinearMap.range := by
    obtain ⟨y, hy⟩ := x.val.property.2
    change A.outside y = i x at hy
    have he : B y = μ.real (K : Set G) • i x := by
      rw [← hy]
      apply A.subgroup_apply
      intro g hg
      rw [hy]
      exact congrArg Subtype.val (x.property ⟨g, hKU hg⟩)
    have hp : (μ.real (K : Set G) : ℂ) ≠ 0 := Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hc
    rw [← Complex.coe_smul] at he
    refine ⟨(μ.real (K : Set G) : ℂ)⁻¹ • y, ?_⟩
    change B (_ • y) = i x
    rw [map_smul, he, inv_smul_smul₀ hp]
  let j := i.codRestrict B.toLinearMap.range hr
  let : FiniteDimensional ℂ B.toLinearMap.range := A.finite _
  apply Module.Finite.of_injective j
  intro x y h
  have he : i x = i y := congrArg (fun z : B.toLinearMap.range => z.val) h
  exact Subtype.ext (Subtype.ext he)

variable {K : OpenSubgroup G} {J : Subgroup G} {f : SchwartzBruhat G}

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem in_image (f : SchwartzBruhat G) (x : H) : R f x ∈ A.outside.toLinearMap.range := by
  have hi : Integrable (fun g => f g • A.π (θ.symm g) x) μ :=
    (f.continuous.smul ((A.continuous x).comp A.inverseContinuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right f.hasCompactSupport)
  refine ⟨∫ g, f g • A.π (θ.symm g) x ∂μ, ?_⟩
  change A.outside _ = R f x
  rw [← A.outside.integral_comp_comm hi, A.integral]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul, A.twist, θ.apply_symm_apply]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem in_fixed (hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup J) (x : H) :
    R f x ∈ (fixedVectors A.space.toRepresentation K.toSubgroup).map A.space.toSubmodule.subtype := by
  have hx : R f x ∈ fixedVectors (toRep A.π) K.toSubgroup := by
    intro k
    rw [A.integral]
    have hi : Integrable (fun g => f g • A.π g (A.outside x)) μ :=
      (f.continuous.smul (A.continuous _)).integrable_of_hasCompactSupport
        (HasCompactSupport.smul_right f.hasCompactSupport)
    change A.π k.val _ = _
    rw [← (A.π k.val).integral_comp_comm hi]
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) (fun g => f g • A.π g (A.outside x)) k.val)
    apply integral_congr_ae
    filter_upwards with g
    rw [map_smul, hf.1 k, map_mul]
    rfl
  exact ⟨⟨R f x, ⟨K, hx⟩, A.in_image f x⟩, fun k => Subtype.ext (hx k), rfl⟩

private theorem apply_space (f : SchwartzBruhat G) (v : A.space.toSubmodule) :
    R f v.val = A.space.toSubmodule.subtype
      (Hecke.integratedAction μ A.space.toRepresentation A.admissible.1 f (A.twistMap v)) := by
  have hi : Integrable (fun g => f g • A.π g (A.outside v.val)) μ :=
    (f.continuous.smul (A.continuous _)).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right f.hasCompactSupport)
  apply ext_inner_left ℂ
  intro x
  let L := (innerSL ℂ x).toLinearMap.comp A.space.toSubmodule.subtype
  change innerSL ℂ x (R f v.val) = L _
  rw [A.integral, ← (innerSL ℂ x).integral_comp_comm hi, Hecke.integratedAction_dual]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul, smul_eq_mul]
  rfl

/-- The Hilbert trace equals the twisted distribution on the algebraic smooth image. -/
theorem operatorTrace_eq (hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup J) :
    operatorTrace (R f) = twistedDistribution μ A.space.toRepresentation A.admissible
      A.twistMap.toLinearMap f := by
  let S := fixedVectors A.space.toRepresentation K.toSubgroup
  let : FiniteDimensional ℂ S := A.admissible.2 K
  let : FiniteDimensional ℂ (R f).toLinearMap.range := A.finite f
  have hc := Analysis.isTraceClass_of_range_le (R f).toLinearMap.range (R f) (fun x => ⟨x, rfl⟩)
  rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ S
    ((LinearMap.range_comp_le_range _ _).trans
      (Hecke.integratedAction_range_le_fixedVectors μ A.space.toRepresentation A.admissible.1 hf))]
  exact TraceFormula.IsotypicTrace.operatorTrace_eq_trace_of_range (R f) hc
    A.space.toSubmodule.subtype Subtype.val_injective S _ (A.in_fixed hf)
    (fun v => A.apply_space f v.val)

include A in
/-- A single finitely generated trace model suffices for all tests at the given level. -/
theorem exists_model (U : OpenSubgroup G) :
    ∃ B : UnitaryTraceModel θ, ∀ b ∈ Hecke.TestFunction.biInvariant U.toSubgroup U.toSubgroup,
      operatorTrace (R b) = B.distribution μ b := by
  obtain ⟨P⟩ := exists_levelSummand _ U A.admissible A.unitary
  exact ⟨P.model A.twistMap A.admissible A.unitary, fun _ hb =>
    (A.operatorTrace_eq hb).trans (P.distribution_eq A.twistMap μ A.admissible A.unitary hb)⟩

end ProjectedAction

open Langlands.Shimura (CompactOpenLevel)
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- Simultaneous fixed-level expansions of ordinary and twisted projected actions. -/
theorem exists_projected_spectrum
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    {r : SchwartzBruhat E.base.G → H →L[ℂ] H} {s : SchwartzBruhat E.upper.G → M →L[ℂ] M}
    (a : ProjectedAction E.base.normalizedHaar (MulEquiv.refl E.base.G) r)
    (b : ProjectedAction E.upper.normalizedHaar E.action s)
    (JF : CompactOpenLevel E.base.G) (JL : CompactOpenLevel E.upper.G) :
    ∃ t : SimilitudeFiniteTraceSpectrum E, t.IsNormalized ∧
      (∀ f ∈ Hecke.TestFunction.biInvariant JF.subgroup JF.subgroup,
        operatorTrace (r f) = ∑ i, t.lowerCoefficient i *
          Character.distribution E.base.normalizedHaar (t.lower i).ρ (t.lowerAdmissible i) f) ∧
      (∀ φ ∈ Hecke.TestFunction.biInvariant JL.subgroup JL.subgroup,
        operatorTrace (s φ) = ∑ j, t.upperCoefficient j *
          twistedDistribution E.upper.normalizedHaar ((t.upper j).ρ.comp SemidirectProduct.inl)
            (t.upperAdmissible j) ((t.upper j).ρ (SemidirectProduct.inr (cyclicGenerator E.degree))) φ) := by
  obtain ⟨B, hB⟩ := a.exists_model JF.openSubgroup
  obtain ⟨C, hC⟩ := b.exists_model JL.openSubgroup
  obtain ⟨t, ht, he, hf⟩ := exists_normalized_spectrum E (unitaryTrace_mem_ordinarySpan E B)
    (unitaryTrace_mem_cyclicSpan E C)
  exact ⟨t, ht, fun f h => (hB f h).trans (he f), fun φ h => (hC φ h).trans (hf φ)⟩

end Langlands.BaseChange.Unitary
