import Langlands.Covering.KazhdanPatterson.KPCoverPowerGerm
import Langlands.Covering.KazhdanPatterson.KPSemisimplePatch
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Langlands.BaseChange.ConcordantScalarTranslate

/-! # One algebra test matching all regular lifted powers -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open BaseChange (unitConjugationAlgEquiv)
open Module _root_.Polynomial

attribute [local instance] trivialCoefficientAction

variable {F R A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Ring R] [Algebra F R] [FiniteDimensional F R]
  [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [CommGroup A] {τ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection τ)}
  {n : ℕ} {μ : Measure Rˣ}

/-- The matching test at the root may be changed away from its orbit. -/
theorem KPOrbitalMatchVia.congr_root {x y : R} {g f b : SchwartzBruhat R}
    (h : KPOrbitalMatchVia (AlgHom.id F R) μ μ g f x y)
    (he : ∀ u : Rˣ, f (conjugationHomeomorph u x) = b (conjugationHomeomorph u x)) :
    KPOrbitalMatchVia (AlgHom.id F R) μ μ g b x y := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨E, hE, ?_⟩
  intro _ _ μH _ _ νA ha hA
  obtain ⟨m, hm, μJ, hj, hj', νB, hB, hp, hb, heq⟩ := h μH νA ha hA
  refine ⟨m, hm, μJ, hj, hj', νB, hB, hp, hb, ?_⟩
  have he' : orbitalIntegrand x f = orbitalIntegrand x b := by
    funext q
    induction q using Quotient.inductionOn with
    | h u =>
      rw [orbitalIntegrand_mk, orbitalIntegrand_mk]
      simpa only [conjugationHomeomorph_apply, inv_inv] using he u⁻¹
  rwa [orbitalDistribution_apply, he'] at heq

/-- The condition at a regular unit with regular power. Only the test at the
root is fixed. The auxiliary power test can depend on the orbit. -/
def KPCoverPowerMatch (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F R] [FiniteDimensional F R]
    (n : ℕ) (p : Rˣ → τ.Extension) (μ : Measure Rˣ)
    (φ : @SchwartzBruhat τ.Extension D.topology) (x : R) (f : SchwartzBruhat R) : Prop :=
  ∀ z : Rˣ, z.val = x → x ∈ regularSet F R → x ^ n ∈ regularSet F R →
    ∃ g : SchwartzBruhat R, (∀ u : τ.Extension,
      g (conjugationHomeomorph (projection τ u) (x ^ n)) = φ (u * p z * u⁻¹)) ∧
      KPOrbitalMatchVia (AlgHom.id F R) μ μ g f x (x ^ n)

variable [CharZero F] [IsSemisimpleRing R] [IsModuleTopology F R] [μ.IsHaarMeasure]

private theorem cover_condition (p : Rˣ → τ.Extension)
    (hc : ∀ (u : τ.Extension) (z : Rˣ),
      p (projection τ u * z * (projection τ u)⁻¹) = u * p z * u⁻¹)
    (φ : @SchwartzBruhat τ.Extension D.topology) :
    KPOrbitCondition (KPCoverPowerMatch F (D := D) n p μ φ) := by
  constructor
  · intro u x f h z hz hx hy
    obtain ⟨v, hv⟩ := projection_surjective τ u
    let w := u⁻¹ * z * u
    have hw : w.val = x := by
      change conjugationHomeomorph u⁻¹ z.val = x
      rw [hz, ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
    have hp : p z = v * p w * v⁻¹ := by
      rw [← hc, hv]
      simp [w, mul_assoc]
    let i := unitConjugationAlgEquiv (F := F) u
    have he (y : R) : conjugationHomeomorph u y ∈ regularSet F R ↔ y ∈ regularSet F R := by
      change i y ∈ regularSet F R ↔ _
      rw [mem_regularSet_iff, charpoly_adjointEndomorphism_algEquiv i y,
        lieAlgebraRank_algEquiv i, mem_regularSet_iff]
    rw [show (conjugationHomeomorph u x) ^ n = conjugationHomeomorph u (x ^ n) from
      (map_pow i x n).symm] at hy ⊢
    obtain ⟨g, hg, hm⟩ := h w hw ((he _).mp hx) ((he _).mp hy)
    refine ⟨g, fun a => ?_, hm.conjugate ((he _).mp hx) ((he _).mp hy) u⟩
    rw [hp, ← conjugationHomeomorph_mul, ← hv, ← map_mul, hg]
    simp only [mul_inv_rev, mul_assoc]
  · intro x f b h he z hz hx hy
    obtain ⟨g, hg, hm⟩ := h z hz hx hy
    exact ⟨g, hg, hm.congr_root he⟩

private theorem match_zero_power {x : R} (hx : x ∈ regularSet F R)
    (hy : x ^ n ∈ regularSet F R) :
    KPOrbitalMatchVia (AlgHom.id F R) μ μ 0 0 x (x ^ n) := by
  let C := Subalgebra.centralizer F ({x ^ n} : Set R)
  have hc : conjugationCentralizer x = conjugationCentralizer (x ^ n) := by
    ext u
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    refine ⟨fun h => (show Commute u.val x from h).pow_right n, fun h => ?_⟩
    let a : C := ⟨u.val, (Subalgebra.mem_centralizer_iff F).mpr (by simpa using h.symm)⟩
    let b : C := ⟨x, (Subalgebra.mem_centralizer_iff F).mpr (by
      simpa using ((Commute.refl x).pow_left n).eq)⟩
    exact congrArg Subtype.val ((regularCentralizerStructure F R _ hy).2.2.1 a b)
  refine ⟨BaseChange.subgroupContinuousMulEquivOfEq hc, fun _ => rfl,
    KPOrbitalMatchAt.of_compatible hx ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp

variable {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  {r : ℕ} {c : ℤ} {ζ : F} [Nontrivial R]

omit [IsSemisimpleRing R] in
set_option maxHeartbeats 800000 in
/-- A single test supported on units matches the covering test at all
regular roots with regular power. -/
theorem kpCoverPowerTransfer (e : R ≃ₐ[F] End F M)
    (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (μ : Measure Rˣ) [μ.IsHaarMeasure]
    (hA : ∀ a : A, a ^ n = 1) (p : Rˣ → τ.Extension)
    (hp : @Continuous Rˣ τ.Extension _ D.topology p)
    (hπ : ∀ z, projection τ (p z) = z ^ n)
    (hc : ∀ (u : τ.Extension) (z : Rˣ),
      p (projection τ u * z * (projection τ u)⁻¹) = u * p z * u⁻¹)
    (φ : @SchwartzBruhat τ.Extension D.topology) :
    ∃ f : SchwartzBruhat R, Function.support (f : R → ℂ) ⊆ {x | IsUnit x} ∧
      ∀ x, KPCoverPowerMatch F (D := D) n p μ φ x f := by
  let := D.topology
  have : IsSemisimpleRing (End F M) := IsSemisimpleRing.moduleEnd F M
  have : IsSemisimpleRing R := e.symm.toRingEquiv.isSemisimpleRing
  have hn' : n ≠ 0 := by exact_mod_cast hn
  let ω := (Units.val ∘ projection τ) '' tsupport (φ : τ.Extension → ℂ)
  have hω : IsCompact ω := φ.hasCompactSupport.isCompact.image
    (Units.continuous_val.comp D.continuous_projection)
  obtain ⟨B⟩ := kpPowerDomain_nonempty F (Nat.pos_of_ne_zero hn') ω hω
    (by rintro _ ⟨a, _, rfl⟩; exact (projection τ a).isUnit)
  have hloc : ∀ s ∈ B.domain, (_root_.Algebra.lmul F R s).IsSemisimple →
      ∃ f, ∀ᶠ x in 𝓝 s, KPCoverPowerMatch F (D := D) n p μ φ x f := by
    intro s hs hS
    let t := (B.units s hs).unit
    have ht : (e t.val).IsSemisimple := by
      apply End.isSemisimple_of_squarefree_aeval_eq_zero hS.minpoly_squarefree
      change aeval (e.toAlgHom s) _ = 0
      rw [aeval_algHom_apply, show aeval s (minpoly F (_root_.Algebra.lmul F R s)) = 0 by
        apply _root_.Algebra.lmul_injective (R := F)
        rw [← aeval_algHom_apply, minpoly.aeval, map_zero], map_zero]
    obtain ⟨g, f, hg⟩ := kpCoverPowerGerm e h hr hζ hn t ht μ hA p hp.continuousAt hπ φ
    refine ⟨f, ?_⟩
    have hV := (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F)
      (A := R)).isOpenMap.image_mem_nhds (show _ ∈ 𝓝 t from hg)
    filter_upwards [hV] with x hx
    obtain ⟨w, hw, rfl⟩ := hx
    intro z hz _ hy
    obtain rfl : z = w := Units.ext hz
    exact ⟨g, hw.1, (hw.2 hy).2⟩
  obtain ⟨f, hf, hm⟩ := (cover_condition (F := F) (D := D) (n := n) (μ := μ) p hc φ).patch F B hloc
  refine ⟨f, fun x hx => B.units x (hf hx), fun x => ?_⟩
  by_cases hb : x ∈ B.domain
  · exact hm x hb
  have hout (v : Rˣ) : conjugationHomeomorph v x ∉ B.domain := by
    intro hv
    apply hb
    simpa only [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] using
      B.stable v⁻¹ _ hv
  intro z hz hx hy
  refine ⟨0, fun u => ?_, (match_zero_power (μ := μ) hx hy).congr_root ?_⟩
  · change 0 = φ _
    symm
    by_contra hu
    apply hout (projection τ u)
    apply B.contains
    refine ⟨_, subset_tsupport _ hu, ?_⟩
    simp only [Function.comp_apply, map_mul, map_inv, hπ, Units.val_mul, Units.val_pow_eq_pow_val, hz]
    exact map_pow (unitConjugationAlgEquiv (F := F) (projection τ u)) x n
  · intro v
    exact (show f (conjugationHomeomorph v x) = 0 from
      by_contra fun hne => hout v (hf hne)).symm

end Langlands.KazhdanPatterson
