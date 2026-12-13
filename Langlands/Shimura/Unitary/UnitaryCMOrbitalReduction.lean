import Langlands.Shimura.Unitary.UnitaryCMKernelCharts
import Langlands.Shimura.Unitary.UnitaryRegularUnitFundamentalLemmaProof
import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification
import Langlands.BaseChange.Unitary.SimilitudeChartSpherical

/-! # Reduction of unitary regular matching to the product Satake identity -/
noncomputable section

set_option maxRecDepth 8000
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

open NumberField Topology
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.UnitaryFundamentalLemma
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.Hecke.TestFunction
open MeasureTheory Langlands.TraceFormula RelativeProduct
open CentralSimpleUnitaryData (unitaryLevel)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Lift

variable {P G : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J K : Subgroup P} {L : Subgroup G}
  (j : G ≃ₜ* J) (hL : ∀ x, x ∈ L ↔ (j x).val ∈ K) (f : LevelHecke.LevelHeckeAlgebra ℚ L)

/-- A rational Hecke element in chart coordinates and its ambient extension. -/
structure ChartLift (j : G ≃ₜ* J) (K : Subgroup P) (f : LevelHecke.LevelHeckeAlgebra ℚ L) where
  test : SchwartzBruhat J
  ambient : SchwartzBruhat P
  extension : IsChartSphericalExtension J K test ambient
  onChart : test ∘ j = complexHeckeFunction f

include hL in
theorem nonempty_chartLift (hJ : IsClosed (J : Set P)) (hKo : IsOpen (K : Set P))
    (hKc : IsCompact (K : Set P)) (hres : AmbientDoubleCosetRestricts J K) :
    Nonempty (ChartLift j K f) := by
  classical
  have hLo : IsOpen (L : Set G) := by
    rw [show (L : Set G) = (fun x => (j x).val) ⁻¹' (K : Set P) from Set.ext hL]
    exact hKo.preimage (continuous_subtype_val.comp j.continuous)
  have : DiscreteTopology (G ⧸ L) := QuotientGroup.discreteTopology hLo
  let g : J → ℂ := complexHeckeFunction f ∘ j.symm
  have hg : IsLocallyConstant g := (IsLocallyConstant.of_discrete
    (fun q : G ⧸ L => (f.1 q : ℂ))).comp_continuous (QuotientGroup.continuous_mk.comp j.symm.continuous)
  have hkc : IsCompact (K.subgroupOf J : Set J) := hJ.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
  have hc : HasCompactSupport g := by
    refine hasCompactSupport_of_finite_translates hkc (f.1.support.image (fun q => j q.out)) g ?_
    intro x hx
    let q : G ⧸ L := QuotientGroup.mk (j.symm x)
    have hq : q ∈ f.1.support := Finsupp.mem_support_iff.mpr fun h => hx (by
      change (f.1 q : ℂ) = 0
      rw [h, Rat.cast_zero])
    refine ⟨j q.out, Finset.mem_image_of_mem _ hq, ?_⟩
    have hh := (hL _).mp (show q.out⁻¹ * j.symm x ∈ L from QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
    rwa [map_mul, map_inv, j.apply_symm_apply] at hh
  let t : SchwartzBruhat J := ⟨g, hg, hc⟩
  have hi : t ∈ biInvariant (K.subgroupOf J) (K.subgroupOf J) := by
    have hl (k : K.subgroupOf J) : j.symm k.val ∈ L := (hL _).mpr (by
      rw [j.apply_symm_apply]
      exact k.property)
    constructor
    · intro k x
      change complexHeckeFunction f (j.symm (k.val * x)) = complexHeckeFunction f (j.symm x)
      rw [map_mul, complexHeckeFunction_mul_left f (hl k)]
    · intro k x
      change complexHeckeFunction f (j.symm (x * k.val)) = complexHeckeFunction f (j.symm x)
      rw [map_mul, complexHeckeFunction_mul_right f _ (hl k)]
  obtain ⟨a, ha⟩ := exists_isChartSphericalExtension hKo hKc hres t hi
  refine ⟨t, a, ha, funext fun x => ?_⟩
  exact congrArg (complexHeckeFunction f) (j.symm_apply_apply x)

omit [IsTopologicalGroup P] [T2Space P] [IsTopologicalGroup G] in
include hL in
theorem chart_volume [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]
    (hKo : IsOpen (K : Set P)) (mu : Measure G) (hmu : mu (L : Set G) = 1) :
    mu.map j (K.subgroupOf J).carrier = 1 := by
  have hm : MeasurableSet (K.subgroupOf J : Set J) := hKo.measurableSet.preimage measurable_subtype_coe
  refine Eq.trans (Measure.map_apply (f := j) j.continuous.measurable hm) ?_
  exact (congrArg (fun s => mu s) (Set.ext fun x => (hL x).symm)).trans hmu

end Lift
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {p n : ℕ} [Fact p.Prime] [NeZero n] {D : CentralSimpleUnitaryData E K A n}

attribute [local instance] cmCharZero cmValRel cmLocal

local notation "V" => FinitePlacesAbove E (rationalPrimePlace p)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

local notation "R" => cmRelative c hp

theorem nonempty_ordinaryLift (f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)) :
    Nonempty (ChartLift (cmOrdinary c hp) (K₀ (R)) f) := by
  refine nonempty_chartLift _ (cmOrdinary_level c hp) f (isClosed_J₀ (R)) (isOpen_K₀ (R))
    (isCompact_K₀ (R)) (ambientDoubleCosetRestricts_of_central (ν₀ (R)) ⊥ _ ?_)
  intro k hk
  choose z hz _ hzc hzν using fun i => ((R) i).base.exists_central_of_mem_K (hk i (Set.mem_univ i))
  exact ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hz i, fun g => funext fun i => hzc i (g i), funext hzν⟩

private theorem upper_restrict {I : Type} {L : I → Type} [∀ i, Field (L i)]
    [∀ i, CharZero (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] (B : ∀ i, UnramifiedSimilitudeDatum (L i) n) :
    AmbientDoubleCosetRestricts (Jₑ B) (Kₑ B) := by
  refine ambientDoubleCosetRestricts_of_central (νₑ B) ⊥ _ ?_
  intro k hk
  choose z hz _ hzc hzν using fun i => (B i).upper.exists_central_of_mem_K (hk i (Set.mem_univ i))
  exact ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hz i, fun g => funext fun i => hzc i (g i), funext hzν⟩

theorem nonempty_linearLift (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) :
    Nonempty (ChartLift (cmLinear c hp) (Kₑ (R)) φ) := by
  refine nonempty_chartLift _ (cmLinear_level c hp) φ (isClosed_Jₑ (R)) (isOpen_Kₑ (R))
    (isCompact_Kₑ (R)) (upper_restrict (R))

variable [IsScalarTower E K A]
attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace scF scL
section Volumes

variable {I : Type} [Finite I] {L : I → Type} [∀ i, Field (L i)]
    [∀ i, CharZero (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] (B : ∀ i, UnramifiedSimilitudeDatum (L i) n)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] {U : Subgroup G}

private theorem ordinary_volume (j : G ≃ₜ* J₀ B) (h : ∀ x, x ∈ U ↔ (j x).val ∈ K₀ B)
    (mu : Measure G) (hm : mu (U : Set G) = 1) :
    mu.map j ((K₀ B).subgroupOf (J₀ B)).carrier = 1 :=
  chart_volume j h (isOpen_K₀ B) mu hm

private theorem linear_volume (j : G ≃ₜ* Jₑ B) (h : ∀ x, x ∈ U ↔ (j x).val ∈ Kₑ B)
    (mu : Measure G) (hm : mu (U : Set G) = 1) :
    mu.map j ((Kₑ B).subgroupOf (Jₑ B)).carrier = 1 :=
  chart_volume j h (isOpen_Kₑ B) mu hm

end Volumes

/-- The orbital part of the CM reduction for arbitrary rational spherical tests. -/
theorem unitaryRegularStableMatching_of_tensorIdentity
    (core : ∀ i f φ, IsNormPair ((R) i) f φ → RegularStableMatching ((R) i) f φ)
    {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)}
    (a : ChartLift (cmOrdinary c hp) (K₀ (R)) f) (b : ChartLift (cmLinear c hp) (Kₑ (R)) φ)
    (hab : TensorIdentity (R) a.ambient b.ambient) : UnitaryRegularStableMatching c f φ := by
  classical
  intro z hz
  obtain ⟨hs, hv, -⟩ := unitaryRegularUnitFundamentalLemma E K A n D p c hp z hz
  refine ⟨hs, hv, ?_⟩
  intro s v mu nu hmu hnu hmu' hnu' hmu₁ hnu₁ o q vol ho hq
  obtain ⟨m, hm, hF, hL⟩ := cmTransport c hp z hz vol
  have h := kernel_matching (cmOrdinary c hp) (cmLinear c hp) z core (cmOrdinary_regular c hp z hz)
    (cmLinear_twist c hp) (cmOrdinary_fibre c hp z hz) (cmLinear_fibre c hp z hz)
    (ordinary_volume (R) _ (cmOrdinary_level c hp) mu hmu₁)
    (linear_volume (R) _ (cmLinear_level c hp) nu hnu₁) s v o q m
    (fun k => hF _ (s.rep k).property _ (ho k)) (fun k => hL _ (v.rep k).property _ (hq k))
    a.extension b.extension hab
  erw [a.onChart, b.onChart] at h
  refine ⟨h.1, h.2.1, h.2.2, fun hn => ?_⟩
  change s.signedOrbitalIntegral o (fun _ => 1) (complexHeckeFunction f) = 0
  refine Eq.trans h.2.2 ?_
  exact Finset.sum_eq_zero fun i _ => (hn ⟨(v.rep i).val, (v.rep i).property⟩).elim

end Langlands.Shimura.UnitaryFundamentalLemma
