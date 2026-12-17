import Langlands.Covering.KazhdanPatterson.KPTraceSelectedRemoval
import Langlands.Covering.KazhdanPatterson.KPDegreeOneHeckeIntegrals
import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent

/-! # Invariant distributions under removal of nonelliptic classes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula HarmonicAnalysis
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open HarmonicAnalysis.Distribution
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open scoped Classical

section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
local notation "G" => GeneralLinear r F

private theorem cover_zero (σ : CentralTwoCocycle G (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    [Fintype (rootsOfUnity n F)] [MeasurableSpace G] (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (g : SchwartzBruhat σ.Extension), HasVanishingNonEllipticCoverOrbitalIntegrals σ g →
      (∀ x, IsRegularElliptic (projection σ x) → g x = 0) →
      ∀ T : Distribution σ.Extension, T.IsConjugationInvariant →
        T (antiGenuineProjection (inl σ) ε.val g) = 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro g hv he T hT
  let μ : Measure σ.Extension := Measure.haar
  have hz : KPGoodRegularOrbitalVanishing (projection σ) μ (antiGenuineProjection (inl σ) ε.val g) := by
    intro y hy hg C μC _ _ ν hν
    let : MeasurableSpace (LeftQuotient C) := borel _
    let : BorelSpace (LeftQuotient C) := ⟨rfl⟩
    have : ν.Regular := hν.regular
    let S := kpGoodRegularOrbitalDistribution σ D y hy hg ν
    have ht (a : rootsOfUnity n F) :
        S (Hecke.TestFunction.pullback (Homeomorph.mulLeft (inl σ a)) g) = 0 := by
      by_cases hel : IsRegularElliptic (projection σ y)
      · have heq : twistedOrbitFunction (MonoidHom.id σ.Extension) y (fun x => g (inl σ a * x)) =
            fun _ => 0 := by
          funext q
          induction q using Quotient.inductionOn with
          | h x =>
            change g (inl σ a * (x⁻¹ * y * x)) = 0
            apply he
            simpa only [map_mul, projection_inl, one_mul, map_inv,
              BaseChange.isRegularElliptic_conj_iff] using hel
        change (∫ q, twistedOrbitFunction (MonoidHom.id σ.Extension) y (fun x => g (inl σ a * x)) q ∂ν) = 0
        rw [heq, integral_zero]
      · exact hv.coefficientTranslate σ D y hy hel hg a ν hν.regular hν.right_invariant
    change S (antiGenuineProjection (inl σ) ε.val g) = 0
    simp only [antiGenuineProjection, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      _root_.map_sum, LinearEquiv.coe_coe, ht, smul_zero, Finset.sum_const_zero]
  have hm := (kpMem_conjugationDifferenceSpan_iff_goodRegularOrbitalVanishing σ D ε hr hn μ _
    (isAntiGenuine_antiGenuineProjection (inl σ) ε.val g)).mpr hz
  exact (mem_conjugationDifferenceSpan_iff _ _).mp hm T
    (fun f y _ => (isConjugationInvariant_iff T).mp hT y⁻¹ f)

private theorem linear_zero [MeasurableSpace G] (hr : 0 < r)
    (g : SchwartzBruhat G) (hv : HasVanishingNonEllipticOrbitalIntegrals g)
    (he : ∀ x, IsRegularElliptic x → g x = 0)
    (T : Distribution G) (hT : T.IsConjugationInvariant) : T g = 0 := by
  let σ : CentralTwoCocycle G (rootsOfUnity 1 F) := ⟨fun _ => 1, fun _ _ _ => rfl, rfl⟩
  let e := kpDegreeOneProjection σ
  let D : LocalSplitData (projection σ) := {
    base := ⊤
    lift := e.symm.toMonoidHom.comp (⊤ : OpenSubgroup G).toSubgroup.subtype
    projects := fun u => e.apply_symm_apply u.val
    conjugate_range := by
      intro x
      refine ⟨Set.univ, Filter.univ_mem, fun u _ => ?_⟩
      exact ⟨⟨e _, trivial⟩, e.symm_apply_apply _⟩ }
  let := D.topology
  have := D.isTopologicalGroup
  let E := e.toEquiv.toHomeomorphOfContinuousOpen D.continuous_projection D.isOpenMap_projection
  have h1 (a : rootsOfUnity 1 F) : a = 1 := by
    apply Subtype.ext
    change (a : Fˣ) = 1
    simpa only [mem_rootsOfUnity, pow_one] using a.property
  let ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F) :=
    ⟨1, fun a b _ => (h1 a).trans (h1 b).symm⟩
  let : Fintype (rootsOfUnity 1 F) := Fintype.ofFinite _
  let f := Hecke.TestFunction.pullback E g
  have hf : HasVanishingNonEllipticCoverOrbitalIntegrals σ f := by
    intro δ hrδ hnδ _ ν hν hinv
    exact (coverOrbitalIntegral_comp_projection σ (δ := δ) rfl ν g).trans
      (hv _ hrδ hnδ ν hν hinv)
  have hε : IsAntiGenuine (inl σ) ε.val f := by
    intro a x
    rw [h1 a, map_one, one_mul, map_one, inv_one, Units.val_one, one_mul]
  have hi : (pushforward E.symm T).IsConjugationInvariant := by
    apply (isConjugationInvariant_iff _).mpr
    intro a k
    rw [pushforward_apply, pushforward_apply, ← (isConjugationInvariant_iff T).mp hT (e a)
      (Hecke.TestFunction.pullback E.symm k)]
    congr 1
    ext x
    change k (a * e.symm x * a⁻¹) = k (e.symm (e a * x * (e a)⁻¹))
    rw [map_mul, map_mul, map_inv, e.symm_apply_apply]
  have hz := cover_zero σ D ε hr (by simp) f hf (fun x => he (e x)) _ hi
  rw [antiGenuineProjection_eq_self _ _ hε, pushforward_apply] at hz
  have heq : Hecke.TestFunction.pullback E.symm f = g := by
    ext x
    exact congrArg g.val (E.apply_symm_apply x)
  rwa [heq] at hz

end Local

namespace KPTracePlace
open private vanishing_sub from Langlands.Covering.KazhdanPatterson.KPTraceFiniteCut

/-- Invariant distributions at an auxiliary place are unchanged by the cut, with
anti-genuine averaging on the cover. -/
def RemovalDistributionStatement : Prop :=
  ∀ (r n : ℕ) [NeZero n] (c : ℤ) (p : KPTracePlace r n c) {U : Set p.Lin}
    (h : p.Removal U) (x : p.Test), HasVanishingNonEllipticOrbitalIntegrals x.1 →
    HasVanishingNonEllipticCoverOrbitalIntegrals p.G x.2 →
    (∀ T : Distribution p.Lin, T.IsConjugationInvariant → T (h.cut x).1 = T x.1) ∧
    (∀ T : Distribution p.E, T.IsConjugationInvariant →
      T (antiGenuineProjection (inl p.G) p.ε.val (h.cut x).2) =
      T (antiGenuineProjection (inl p.G) p.ε.val x.2))

theorem removalDistribution : RemovalDistributionStatement := by
  intro r n _ c p U h x hv hw
  obtain ⟨hl,hc⟩ := vanishing_sub h x hv hw
  constructor
  · intro T hT
    have hz := linear_zero (Nat.succ_pos r) _ hl (by
      intro g he
      have hn : g ^ n ∉ U := fun hu =>
        (h.regular _ hu).2 (kpTrace_elliptic_power he (h.regular _ hu).1)
      change x.1 g - (h.cut x).1 g = 0
      rw [h.linear_apply, ite_eq_right hn, sub_self]) T hT
    rw [map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro T hT
    have hz := cover_zero p.G p.D p.ε (Nat.succ_pos r) p.hn _ hc (by
      intro g he
      have hn : projection p.G g ∉ U := fun hu => (h.regular _ hu).2 he
      change x.2 g - (h.cut x).2 g = 0
      rw [h.cover_apply, ite_eq_right hn, sub_self]) T hT
    rw [map_sub, map_sub] at hz
    exact (sub_eq_zero.mp hz).symm

end KPTracePlace
end Langlands.KazhdanPatterson
