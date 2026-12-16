import Langlands.Covering.KazhdanPatterson.KPSectionCartanSupport
import Langlands.Covering.KazhdanPatterson.KPTraceNonEllipticAverage
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPCoveredRadicalDescent
import Langlands.Covering.KazhdanPatterson.SphericalConvolution

/-! # Linearity of regular star orbital matching for spherical tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Topology _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula (orbitalIntegral twistedOrbitFunction twistedOrbitalIntegral twistedCentralizer)
open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))

section Spherical

variable {E C : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group C] {J : Subgroup E} {ζ : C →* E} {χ : C →* ℂˣ} {φ : E → ℂ}

theorem IsSphericalHeckeFunction.continuous_of_isOpen (hφ : IsSphericalHeckeFunction J ζ χ φ)
    (ho : IsOpen (J : Set E)) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous fun y : E => x⁻¹ * y := continuous_const.mul continuous_id
  apply (continuousAt_const (y := φ x)).congr
  filter_upwards [h.continuousAt (ho.mem_nhds (show x⁻¹ * x ∈ J by simp))] with y hy
  simpa only [mul_inv_cancel_left] using (hφ.right_mul x (k := x⁻¹ * y) hy).symm

/-- A spherical test whose central translations project to scalars has projected support
contained in the scalar translates of a compact set. -/
theorem IsSphericalHeckeFunction.compact_mod_scalars [TopologicalSpace F]
    (hφ : IsSphericalHeckeFunction J ζ χ φ) (hk : IsCompact (J : Set E))
    (π : E →* G) (hπ : Continuous π) (hz : ∀ c, ∃ a : Fˣ, π (ζ c) = scalar a) :
    ∃ B : Set G, IsCompact B ∧ ∀ y, φ y ≠ 0 → ∃ a : Fˣ, scalar a * π y ∈ B := by
  obtain ⟨S, hS⟩ := hφ.2.2
  let t (p : E × E × E) := π (p.1 * p.2.1 * p.2.2)
  have ht : Continuous t := hπ.comp ((continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd)
  refine ⟨_, (hk.prod (S.finite_toSet.isCompact.prod hk)).image ht, ?_⟩
  intro y hy
  obtain ⟨s, hs, k, hk', l, hl, c, rfl⟩ := hS y hy
  obtain ⟨a, ha⟩ := hz c
  refine ⟨a⁻¹, (k, s, l), ⟨hk', hs, hl⟩, ?_⟩
  have he : Commute (scalar a) (π (k * s)) := Matrix.GeneralLinearGroup.scalar_commute _ _
  simp only [t, map_mul π, ha, map_inv] at he ⊢
  rw [← he.eq, mul_assoc (scalar a), inv_mul_cancel_left]

end Spherical

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

private theorem integrable_mod_scalars (hr : 0 < r) {x : G} (hx : IsRegularSemisimple x)
    {T : Subgroup G} (he : glCentralizer x = T) (ν : Measure (LeftQuotient T))
    [IsFiniteMeasureOnCompacts ν] {f : LeftQuotient T → ℂ} (hf : Continuous f)
    {B : Set G} (hb : IsCompact B)
    (hs : ∀ q, f q ≠ 0 → ∃ a : Fˣ, scalar a * (q.out⁻¹ * x * q.out) ∈ B) : Integrable f ν := by
  subst T
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x hx).symm.t2Space
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (((kpTraceLocalScalarOrbit_proper hr hx).isCompact_preimage hb).image continuous_fst)
  intro q hq
  obtain ⟨a, ha⟩ := hs q hq
  refine ⟨(q,a), ?_, rfl⟩
  change scalar a * twistedOrbitFunction (MonoidHom.id G) x id q ∈ B
  rw [← Quotient.out_eq q]
  exact ha

/-- Absolute convergence on an ordinary regular orbit for any spherical test
with fixed central character and compact open subgroup. -/
theorem IsSphericalHeckeFunction.integrable_orbit (hr : 0 < r) {x : G}
    (hx : IsRegularSemisimple x) (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν]
    {J : OpenSubgroup G} (hk : IsCompact (J : Set G)) {χ : Fˣ →* ℂˣ} {φ : G → ℂ}
    (hφ : IsSphericalHeckeFunction J.toSubgroup scalar χ φ) :
    Integrable (twistedOrbitFunction (MonoidHom.id G) x φ) ν := by
  obtain ⟨B, hb, hs⟩ := hφ.compact_mod_scalars hk (MonoidHom.id G) continuous_id (fun a => ⟨a, rfl⟩)
  refine integrable_mod_scalars hr hx rfl ν ?_ hb ?_
  · have hc := (hφ.continuous_of_isOpen J.isOpen).comp
      ((kpTraceLocalScalarOrbit_proper hr hx).continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : Fˣ)))))
    apply hc.congr
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      change φ (scalar (1 : Fˣ) * (g⁻¹ * x * g)) = φ (g⁻¹ * x * g)
      rw [map_one, one_mul]
  · intro q hq
    rw [← Quotient.out_eq q] at hq
    exact hs (q.out⁻¹ * x * q.out) hq

variable (hn : (n : F) ≠ 0) {κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
local notation "τ" => κ.pointwiseMul (determinantTwist H c)

/-- Absolute convergence on a star orbit. The projected orbit lies over the power,
which has the same centralizer as the original element. -/
theorem IsSphericalHeckeFunction.integrable_coverOrbit
    (hr : 0 < r) {x : G} (hx : IsRegularSemisimple (x ^ n)) (ν : Measure (Q x))
    [IsFiniteMeasureOnCompacts ν] {D : LocalSplitData (projection (τ))}
    (hk : @IsCompact (τ).Extension D.topology (D.lift.range : Set (τ).Extension))
    {χt : Subgroup.center (τ).Extension →* ℂˣ} {φ : (τ).Extension → ℂ}
    (hφ : IsSphericalHeckeFunction D.lift.range (Subgroup.center (τ).Extension).subtype χt φ) :
    Integrable (fun q : Q x =>
      φ ((sectionMap (τ) q.out)⁻¹ * kpTwistedStarMap hn κ H c x * sectionMap (τ) q.out)) ν := by
  let := D.topology
  let := D.isTopologicalGroup
  obtain ⟨B, hb, hs⟩ := hφ.compact_mod_scalars hk (projection (τ)) D.continuous_projection (by
    intro z
    have hz := (τ).right_mem_center z.property
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, ha⟩ := hz
    exact ⟨a, ha.symm⟩)
  refine integrable_mod_scalars hr hx (glCentralizer_pow_of_regular hx) ν ?_ hb ?_
  · have hδ : ∀ z ∈ glCentralizer x, Commute (sectionMap (τ) z) (kpTwistedStarMap hn κ H c x) := by
      intro z hz
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hz
      exact commute_kpTwistedStarMap_of_commute_projection hn κ H c
        (by rw [projection_sectionMap]; exact hz)
    apply (continuous_coverOrbitFunction (τ) D x (kpTwistedStarMap hn κ H c x) hδ
      (hφ.continuous_of_isOpen D.isOpenEmbedding_lift.isOpen_range)).congr
    intro q
    exact congrArg (coverOrbitFunction (τ) x (kpTwistedStarMap hn κ H c x) hδ φ) (Quotient.out_eq q).symm
  · intro q hq
    obtain ⟨a, ha⟩ := hs _ hq
    rw [map_mul (projection (τ)), map_mul (projection (τ)), map_inv (projection (τ)),
      projection_sectionMap, projection_kpTwistedStarMap] at ha
    exact ⟨a, ha⟩

local notation "A" => twistedOrbitFunction (MonoidHom.id G) (A := ℂ)

/-- For a linear transfer map, the spherical tests whose transfers are spherical and
match on every regular star orbit form a submodule. -/
def kpSphericalOrbitalSubmodule (hr : 0 < r) (J : OpenSubgroup G) (hk : IsCompact (J : Set G))
    (D : LocalSplitData (projection (τ)))
    (hd : @IsCompact (τ).Extension D.topology (D.lift.range : Set (τ).Extension))
    (χ : Fˣ →* ℂˣ) (χt : Subgroup.center (τ).Extension →* ℂˣ)
    (T : (G → ℂ) →ₗ[ℂ] ((τ).Extension → ℂ)) : Submodule ℂ (G → ℂ) where
  carrier := {φ | φ ∈ sphericalHeckeSubmodule J.toSubgroup scalar χ ∧
    T φ ∈ sphericalHeckeSubmodule D.lift.range (Subgroup.center (τ).Extension).subtype χt ∧
    KPStarOrbitalMatch hn κ H c φ (T φ)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    refine ⟨Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    intro x _ ν _ _
    have he : (A) x 0 = 0 := by
      funext q
      induction q using Quotient.inductionOn with | h g => rfl
    simp only [coverOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral, he, Pi.zero_apply,
      integral_zero, mul_zero]
  add_mem' {φ ψ} hf hg := by
    obtain ⟨hf, hf', hm⟩ := hf
    obtain ⟨hg, hg', hm'⟩ := hg
    simp only [Set.mem_ofPred_eq, map_add]
    refine ⟨Submodule.add_mem _ hf hg, Submodule.add_mem _ hf' hg', ?_⟩
    intro x hx ν hν hi
    have he : (A) x (φ + ψ) = fun q => (A) x φ q + (A) x ψ q := by
      funext q
      induction q using Quotient.inductionOn with | h g => rfl
    have hlin : orbitalIntegral x ν (φ + ψ) = orbitalIntegral x ν φ + orbitalIntegral x ν ψ := by
      unfold orbitalIntegral twistedOrbitalIntegral
      simp only [he]
      exact integral_add
        (IsSphericalHeckeFunction.integrable_orbit hr (kpRegular_of_regular_pow hx) ν hk hf)
        (IsSphericalHeckeFunction.integrable_orbit hr (kpRegular_of_regular_pow hx) ν hk hg)
    have hcov : coverOrbitalIntegral (τ) x (kpTwistedStarMap hn κ H c x) ν (T φ + T ψ) =
        coverOrbitalIntegral (τ) x (kpTwistedStarMap hn κ H c x) ν (T φ) +
        coverOrbitalIntegral (τ) x (kpTwistedStarMap hn κ H c x) ν (T ψ) := by
      exact integral_add (IsSphericalHeckeFunction.integrable_coverOrbit hn hr hx ν hd hf')
        (IsSphericalHeckeFunction.integrable_coverOrbit hn hr hx ν hd hg')
    rw [hlin, hcov, mul_add, mul_add, hm x hx ν hν hi, hm' x hx ν hν hi]
  smul_mem' a φ hf := by
    obtain ⟨hf, hf', hm⟩ := hf
    simp only [Set.mem_ofPred_eq, map_smul]
    refine ⟨Submodule.smul_mem _ a hf, Submodule.smul_mem _ a hf', ?_⟩
    intro x hx ν hν hi
    have he : (A) x (a • φ) = fun q => a * (A) x φ q := by
      funext q
      induction q using Quotient.inductionOn with | h g => rfl
    specialize hm x hx ν hν hi
    simp only [orbitalIntegral, twistedOrbitalIntegral, coverOrbitalIntegral, he,
      Pi.smul_apply, smul_eq_mul, integral_const_mul] at hm ⊢
    rw [mul_left_comm, hm, mul_left_comm]

end Langlands.KazhdanPatterson
