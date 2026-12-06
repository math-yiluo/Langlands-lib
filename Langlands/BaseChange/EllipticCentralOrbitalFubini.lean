import Langlands.BaseChange.CentralCharacterTwist
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyStatement
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.JacquetLanglands.EllipticConjugatorCompactness
import Langlands.Representation.Hecke.CommonInvarianceProof
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exchanging the central and orbital integrals at a regular elliptic element

For `G = GL_n(F)` with centre `Z`, a regular elliptic `x`, a continuous compactly supported
`f` and a continuous character `χ` of `Z`, the function
`(q, z) ↦ χ(z) f(z · out q · x · (out q)⁻¹)` on `G / Z × Z` is continuous with compact support,
so the two iterated integrals agree:
`centralOrbitalAverage χ μZ μQ f x = ∫_Z χ(z) ∫_{G/Z} f(z · out q · x · (out q)⁻¹) dμQ dμZ`.
Combined with the local constancy of the orbital integrals of bi-invariant compactly supported
functions modulo the centre (`EllipticHeckeOrbitalLocalConstancyStatement`), this shows that
`centralOrbitalAverage χ μZ μQ f` is locally constant on the regular elliptic set for every
test function `f`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set Filter HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration

universe u

section Descent

variable {G : Type*} [Group G]

/-- Conjugation of a fixed `x` descended to `G / Z`: the coset of `t` goes to `t x t⁻¹`. -/
def centralConj (x : G) : G ⧸ Subgroup.center G → G :=
  Quotient.lift (fun t => t * x * t⁻¹) (fun a b hab => by
    have h : a⁻¹ * b ∈ Subgroup.center G := QuotientGroup.leftRel_apply.mp hab
    have hb : b = a * (⟨a⁻¹ * b, h⟩ : Subgroup.center G).val := by simp
    change a * x * a⁻¹ = b * x * b⁻¹
    rw [hb, conj_mul_center])

theorem centralConj_mk (x t : G) :
    centralConj x (QuotientGroup.mk t : G ⧸ Subgroup.center G) = t * x * t⁻¹ := rfl

/-- The descended conjugation is conjugation by the chosen representative. -/
theorem centralConj_eq_out (x : G) (q : G ⧸ Subgroup.center G) :
    centralConj x q = Quotient.out q * x * (Quotient.out q)⁻¹ := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

theorem continuous_centralConj [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    Continuous (centralConj x) :=
  Continuous.quotient_lift ((continuous_id.mul continuous_const).mul continuous_inv) _

end Descent

section Compactness

open Plancherel

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- For `0 < n`, the central elements of `GL_n(F)` whose determinant has order in a finite set
form a compact set. -/
theorem isCompact_center_determinantOrder_mem (hn : 0 < n) {S : Set ℤ} (hS : S.Finite) :
    IsCompact {z : Subgroup.center (GeneralLinear n F) |
      (determinantOrder F n z.val).toAdd ∈ S} := by
  classical
  obtain ⟨M, hM⟩ := (hS.image abs).bddAbove
  obtain ⟨ϖ, hϖ⟩ := fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let φ : Fˣ → Subgroup.center (GeneralLinear n F) := fun a =>
    ⟨GeneralLinear.scalar a, scalar_mem_center F n a⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk (GeneralLinear.scalarContinuous (n := n) (R := F)).continuous _
  let B : Set Fˣ := ⋃ j ∈ Finset.Icc (-M) M, (fun u => ϖ ^ j * u) '' (FML.unitGroup F : Set Fˣ)
  have hB : IsCompact B := (Finset.Icc (-M) M).isCompact_biUnion fun j _ =>
    (isCompact_unitGroup F).image (continuous_const.mul continuous_id)
  have hclosed : IsClosed {z : Subgroup.center (GeneralLinear n F) |
      (determinantOrder F n z.val).toAdd ∈ S} :=
    (isClosed_discrete S).preimage
      ((continuous_determinantOrder_toAdd F n).comp continuous_subtype_val)
  refine (hB.image hφ).of_isClosed_subset hclosed ?_
  intro z hz
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n z.property
  have hdeg := determinantOrder_scalar_mul F n a 1
  rw [mul_one, map_one, toAdd_one, add_zero, ha] at hdeg
  have hzS : |(n : ℤ) * (fieldOrderUnits F a).toAdd| ≤ M := by
    rw [← hdeg]
    exact hM ⟨_, hz, rfl⟩
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hle : |(fieldOrderUnits F a).toAdd| ≤ M := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)] at hzS
    nlinarith [abs_nonneg (fieldOrderUnits F a).toAdd]
  rw [abs_le] at hle
  refine ⟨a, Set.mem_biUnion (Finset.mem_Icc.mpr hle)
    ⟨ϖ ^ (-(fieldOrderUnits F a).toAdd) * a, ?_, ?_⟩, Subtype.ext ha⟩
  · rw [SetLike.mem_coe, ← fieldOrderUnits_ker, MonoidHom.mem_ker, map_mul, map_zpow, hϖ]
    apply Multiplicative.toAdd.injective
    simp
  · simp only
    group

/-- Let `0 < n`. If a central multiple of a conjugate of an element of a compact set `U` of
regular elliptic elements lies in a compact set `K`, then the conjugator lies, modulo the centre, in a fixed compact set and
the central factor lies in a fixed compact set. -/
theorem exists_isCompact_centralConjugators (hn : 0 < n) (U K : Set (GeneralLinear n F))
    (hU : IsCompact U) (hK : IsCompact K) (hell : ∀ g ∈ U, IsRegularElliptic g) :
    ∃ (A : Set (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
      (B : Set (Subgroup.center (GeneralLinear n F))), IsCompact A ∧ IsCompact B ∧
      ∀ g ∈ U, ∀ (t : GeneralLinear n F) (z : Subgroup.center (GeneralLinear n F)),
        z.val * (t * g * t⁻¹) ∈ K → QuotientGroup.mk t ∈ A ∧ z ∈ B := by
  classical
  let d : GeneralLinear n F → ℤ := fun g => (determinantOrder F n g).toAdd
  have hd : Continuous d := continuous_determinantOrder_toAdd F n
  have hKf : (d '' K).Finite := (hK.image hd).finite_of_discrete
  have hUf : (d '' U).Finite := (hU.image hd).finite_of_discrete
  let S : Set ℤ := Set.image2 (· - ·) (d '' K) (d '' U)
  have hS : S.Finite := hKf.image2 _ hUf
  let B : Set (Subgroup.center (GeneralLinear n F)) := {z | d z.val ∈ S}
  have hB : IsCompact B := isCompact_center_determinantOrder_mem F n hn hS
  let K' : Set (GeneralLinear n F) :=
    (fun p : Subgroup.center (GeneralLinear n F) × GeneralLinear n F => p.1.val⁻¹ * p.2) ''
      (B ×ˢ K)
  have hK' : IsCompact K' := (hB.prod hK).image
    ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)
  obtain ⟨C, hC, hCmem⟩ := exists_isCompact_ellipticConjugators F n hn U K' hU hK' hell
  refine ⟨(fun c => (QuotientGroup.mk c⁻¹ :
      GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) '' C, B,
    hC.image (QuotientGroup.continuous_mk.comp continuous_inv), hB, ?_⟩
  intro g hg t z hzK
  have hzB : z ∈ B := by
    change d z.val ∈ S
    refine ⟨d (z.val * (t * g * t⁻¹)), ⟨_, hzK, rfl⟩, d g, ⟨g, hg, rfl⟩, ?_⟩
    simp only [d, map_mul, map_inv, toAdd_mul, toAdd_inv]
    ring
  refine ⟨?_, hzB⟩
  have hmem : (t⁻¹)⁻¹ * g * t⁻¹ ∈ K' :=
    ⟨(z, z.val * (t * g * t⁻¹)), ⟨hzB, hzK⟩, by simp only [inv_inv]; group⟩
  obtain ⟨a, ha⟩ := hCmem g t⁻¹ hg hmem
  refine ⟨_, ha, ?_⟩
  simp only [mul_inv_rev, inv_inv, QuotientGroup.mk_mul]
  rw [(QuotientGroup.eq_one_iff _).mpr (inv_mem (scalar_mem_center F n a)), mul_one]

end Compactness

section Fubini

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- **Exchanging the central and orbital integrals.** Let `0 < n`, let `GL_n(F)` carry its
Borel σ-algebra and `G / Z` a σ-algebra containing the open sets. At a regular elliptic `x`,
for a continuous compactly supported `f`, a continuous character `χ` of the centre and
measures `μZ` on `Z` and `μQ` on `G / Z` finite on compact sets, the central orbital average of `f` at `x` is
`∫_Z χ(z) ∫_{G/Z} f(z · out q · x · (out q)⁻¹) dμQ(q) dμZ(z)`. -/
theorem centralOrbitalAverage_eq_integral_center (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [OpensMeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (hχ : Continuous fun z => (χ z : ℂ))
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [IsFiniteMeasureOnCompacts μZ]
    (μQ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    [IsFiniteMeasureOnCompacts μQ]
    (f : GeneralLinear n F → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (x : GeneralLinear n F) (hx : IsRegularElliptic x) :
    centralOrbitalAverage χ μZ μQ f x =
      ∫ z, (χ z : ℂ) * ∫ q, f (z.val * (Quotient.out q * x * (Quotient.out q)⁻¹)) ∂μQ ∂μZ := by
  classical
  have := LocalFieldTopology.generalLinear_t2Space F n
  have : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) :=
    isClosed_center
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_isCompact_centralConjugators F n hn {x} (tsupport f)
    isCompact_singleton hfc (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact hx)
  let Φ : (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) →
      Subgroup.center (GeneralLinear n F) → ℂ :=
    fun q z => (χ z : ℂ) * f (z.val * centralConj x q)
  have hΦc : Continuous (Function.uncurry Φ) :=
    (hχ.comp continuous_snd).mul (hf.comp ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_centralConj x).comp continuous_fst)))
  have hΦs : HasCompactSupport (Function.uncurry Φ) := by
    refine HasCompactSupport.intro (hA.prod hB) ?_
    rintro ⟨q, z⟩ hp
    induction q using QuotientGroup.induction_on with
    | H t =>
      by_contra hne
      have hfne : f (z.val * (t * x * t⁻¹)) ≠ 0 := right_ne_zero_of_mul hne
      exact hp (hAB x rfl t z (subset_tsupport f hfne))
  have hswap := integral_integral_swap_of_hasCompactSupport hΦc hΦs (μ := μQ) (ν := μZ)
  unfold centralOrbitalAverage centralTwist
  simp only [Φ, centralConj_eq_out] at hswap
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact integral_const_mul _ _

/-- **Local constancy of central orbital averages.** Let `F` have characteristic zero, `0 < n`,
and let `GL_n(F)` carry its Borel σ-algebra and `G / Z` the σ-algebra
`centralQuotientMeasurableSpace F n`. Assuming the local constancy of orbital integrals modulo
the centre (`EllipticHeckeOrbitalLocalConstancyStatement`), for every test
function `f` on `GL_n(F)`, every continuous character `χ` of the centre, every measure `μZ` on
the centre finite on compact sets and every Haar measure `μQ` on `G / Z`, the central orbital
average of `f` is constant near every regular elliptic element. -/
theorem eventually_centralOrbitalAverage_eq [CharZero F]
    (hLC : EllipticHeckeOrbitalLocalConstancyStatement.{u}) (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (hχ : Continuous fun z => (χ z : ℂ))
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [IsFiniteMeasureOnCompacts μZ] :
    letI := centralQuotientMeasurableSpace F n
    ∀ (μQ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
      [μQ.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear n F)) (γ : GeneralLinear n F),
      IsRegularElliptic γ →
        ∀ᶠ x in nhds γ, centralOrbitalAverage χ μZ μQ f x = centralOrbitalAverage χ μZ μQ f γ := by
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  intro μQ _ f γ hγ
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  obtain ⟨K, -, hKc, hK⟩ :=
    Hecke.TestFunction.commonCompactOpenBiInvariance (GeneralLinear n F) {f} ⊤
  have hfK := hK f (Finset.mem_singleton_self f)
  obtain ⟨U, hUo, hγU, hU⟩ := hLC F n hn μQ γ hγ K hKc
  filter_upwards [hUo.mem_nhds hγU, (isOpen_regularElliptic F n).mem_nhds hγ] with y hyU hyE
  rw [centralOrbitalAverage_eq_integral_center F n hn χ hχ μZ μQ f f.continuous
      f.hasCompactSupport y hyE,
    centralOrbitalAverage_eq_integral_center F n hn χ hχ μZ μQ f f.continuous
      f.hasCompactSupport γ hγ]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  congr 1
  refine hU (fun y => f (z.val * y)) ?_ ?_ y hyU
  · intro h₁ hh₁ h₂ hh₂ g
    have hz : h₁ * z.val = z.val * h₁ := Subgroup.mem_center_iff.mp z.property h₁
    have hc : z.val * (h₁ * g * h₂) = h₁ * (z.val * g) * h₂ := by
      calc z.val * (h₁ * g * h₂) = z.val * h₁ * g * h₂ := by group
        _ = h₁ * z.val * g * h₂ := by rw [hz]
        _ = h₁ * (z.val * g) * h₂ := by group
    change f (z.val * (h₁ * g * h₂)) = f (z.val * g)
    rw [hc]
    exact (hfK.2 ⟨h₂, hh₂⟩ _).trans (hfK.1 ⟨h₁, hh₁⟩ _)
  · exact f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z.val)

end Fubini

end Langlands.BaseChange
