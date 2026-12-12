import Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
import Langlands.Covering.KazhdanPatterson.KPHeightPeriodization
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport
import Langlands.JacquetLanglands.DivisionMatching
import Langlands.TraceFormula.AdelicRegularConjugacy
import Langlands.TraceFormula.AdelicRegularCentralizerCompact
import Langlands.TraceFormula.GeneralLinearCompactClassFiniteness
import Langlands.TraceFormula.ProperProjectionRationalConjugacy

/-! # Rational conjugacy in the quotient by the lifted positive scalars -/

noncomputable section

open Filter Function IsDedekindDomain NumberField Set Topology
open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.CentralCover Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularElliptic IsRegularSemisimple isRegularElliptic_conj_iff)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)

/-- Image of the rational lift after dividing by the lifted positive scalars. -/
abbrev kpSplitCentreRationalSubgroup : Subgroup G := σ.range.map q

local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "P" => kpSplitCentreQuotientProjection D hr

include hσ in
theorem kpSplitCentreQuotientProjection_rational (γ : RationalGL K r) :
    (P (q (σ γ))).val = AdelicGL.rational K r γ := by
  rw [kpSplitCentreQuotientProjection_val_of_normOne, hσ]
  rw [hσ]
  exact AdelicBlockDeterminantCharacter.determinantNorm_rational K r γ

include hσ in
private theorem rational_injective (h : r ≠ 0) : Injective ((q).comp σ) := by
  intro a b hab
  apply AdelicGL.rational_injective K r
  rw [← kpSplitCentreQuotientProjection_rational D σ hσ h,
    ← kpSplitCentreQuotientProjection_rational D σ hσ h]
  exact congrArg (fun x : G => (kpSplitCentreQuotientProjection D h x).val) hab

include hσ in
private theorem rational_image : (Γ).map P = adelicDeterminantNormOneRational K r := by
  ext a
  constructor
  · rintro ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, rfl⟩
    exact ⟨γ, (kpSplitCentreQuotientProjection_rational D σ hσ hr γ).symm⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩, Subtype.ext
      ((kpSplitCentreQuotientProjection_rational D σ hσ hr γ).trans hγ)⟩

include hσ in
private theorem rational_elliptic (h : r ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (f : G → ℂ) (hell : ∀ g : D.cocycle.Extension,
      ¬ IsRegularElliptic (g.right (.inl v)) → f (q g) = 0)
    (γ : RationalGL K r) (x : G) (hx : f (x⁻¹ * q (σ γ) * x) ≠ 0) :
    IsRegularElliptic γ ∧ IsRegularElliptic ((σ γ).right (.inl v)) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) (x⁻¹ * q (σ γ) * x)
  rw [← hg] at hx
  have he := not_not.mp (mt (hell g) hx)
  rw [← kpSplitCentreQuotientProjection_eval_finite D h v g, hg, map_mul, map_mul,
    map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul,
    map_inv, isRegularElliptic_conj_iff] at he
  refine ⟨?_, by rwa [kpSplitCentreQuotientProjection_eval_finite] at he⟩
  rw [kpSplitCentreQuotientProjection_rational D σ hσ, kpAdelicGLEval_rational] at he
  let φ := algebraMap K (KTheory.placeCompletion K (.inl v))
  unfold IsRegularElliptic IsRegularSemisimple at he
  have hpoly : (Matrix.GeneralLinearGroup.map φ γ).val.charpoly = γ.val.charpoly.map φ :=
    Matrix.charpoly_map γ.val φ
  rw [hpoly] at he
  exact ⟨(Polynomial.separable_map φ).mp he.1,
    Polynomial.Monic.irreducible_of_irreducible_map φ _ γ.val.charpoly_monic he.2⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ hσ in
theorem kpSplitCentreRational_discreteTopology (h : r ≠ 0) :
    letI := D.adelicTopology
    DiscreteTopology Γ := by
  let := D.adelicTopology
  let p := kpSplitCentreQuotientProjection D h
  have hp := (kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ h).continuous
  let e (x : Γ) (i j : Fin r) : principalAdeles K := ⟨(p x).val.val i j, by
    obtain ⟨_, ⟨_, ⟨γ, rfl⟩, rfl⟩⟩ := x
    change (p (q (σ γ))).val.val i j ∈ principalAdeles K
    rw [show (p (q (σ γ))).val = _ from kpSplitCentreQuotientProjection_rational D σ hσ h γ]
    exact ⟨γ.val i j, rfl⟩⟩
  let : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  have he : Continuous e := continuous_pi fun i => continuous_pi fun j =>
    Continuous.subtype_mk ((Units.continuous_val.comp
      (continuous_subtype_val.comp (hp.comp continuous_subtype_val))).matrix_elem i j) _
  refine DiscreteTopology.of_continuous_injective he ?_
  rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩⟩ ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩⟩ hab
  have hab' : (p (q (σ a))).val = (p (q (σ b))).val :=
    Units.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun hab i) j))
  unfold p at hab'
  rw [kpSplitCentreQuotientProjection_rational D σ hσ, kpSplitCentreQuotientProjection_rational D σ hσ] at hab'
  cases AdelicGL.rational_injective K r hab'
  rfl

include hOpen hπ hσ in
/-- The nonzero conjugacy terms have pairwise inequivalent rational representatives,
regular elliptic both globally and at the specified finite place. -/
theorem kpSplitCentreRational_representatives (h : r ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (f : G → ℂ) (hell : ∀ g : D.cocycle.Extension,
      ¬ IsRegularElliptic (g.right (.inl v)) → f (q g) = 0) :
    letI := D.adelicTopology
    HasCompactSupport f →
    ∃ (m : ℕ) (γ : Fin m → RationalGL K r),
      (∀ j k, IsTwistedConjugate Γ (MonoidHom.id G) (q (σ (γ j))) (q (σ (γ k))) → j = k) ∧
      (∀ j, IsRegularElliptic (γ j) ∧ IsRegularElliptic ((σ (γ j)).right (.inl v))) ∧
      ∀ a : RationalGL K r, (∃ x : G, f (x⁻¹ * q (σ a) * x) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ (MonoidHom.id G) (q (σ (γ j))) (q (σ a)) := by
  classical
  let := D.adelicTopology
  intro hf
  let p := kpSplitCentreQuotientProjection D h
  have hp := (kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ h).continuous
  obtain ⟨R, hR⟩ := generalLinearCompactClassFiniteness K r
    ((fun x : G => (p x).val) '' tsupport f) (hf.image (continuous_subtype_val.comp hp))
  let S : Set (RationalGL K r) := {a | ∃ x : G, f (x⁻¹ * q (σ a) * x) ≠ 0}
  have hS : (ConjClasses.mk '' S).Finite := by
    refine (R.finite_toSet.image ConjClasses.mk).subset ?_
    rintro _ ⟨a, ⟨x, hx⟩, rfl⟩
    obtain ⟨b, hb, y, hy⟩ := hR a ⟨(p x).val, by
      refine ⟨_, subset_tsupport f hx, ?_⟩
      simp only [p, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        kpSplitCentreQuotientProjection_rational D σ hσ]⟩
    refine ⟨b, hb, ?_⟩
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨y, by rw [← hy]; group⟩
  let L := hS.toFinset
  let enum : Fin L.card ≃ L := L.equivFin.symm
  choose rep hrepS hrep using fun c : L => hS.mem_toFinset.1 c.2
  let γ := rep ∘ enum
  have he (j : Fin L.card) : ConjClasses.mk (γ j) = (enum j).val := hrep (enum j)
  refine ⟨L.card, γ, ?_, ?_, ?_⟩
  · rintro j k ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hjk⟩
    apply enum.injective
    apply Subtype.ext
    rw [← he, ← he, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨b⁻¹, rational_injective D σ hσ h ?_⟩
    simp only [MonoidHom.comp_apply, map_mul, map_inv, inv_inv]
    exact hjk
  · intro j
    obtain ⟨x, hx⟩ := hrepS (enum j)
    exact rational_elliptic D σ hσ h v f hell (γ j) x hx
  · intro a ha
    obtain ⟨j, hj⟩ := enum.surjective ⟨ConjClasses.mk a, hS.mem_toFinset.2 ⟨a, ha, rfl⟩⟩
    have heq : ConjClasses.mk (γ j) = ConjClasses.mk a := by rw [he, hj]
    obtain ⟨b, hb⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    refine ⟨j, q (σ b⁻¹), ⟨_, ⟨b⁻¹, rfl⟩, rfl⟩, ?_⟩
    change (q (σ b⁻¹))⁻¹ * q (σ (γ j)) * q (σ b⁻¹) = q (σ a)
    rw [← hb]
    simp only [map_mul, map_inv, inv_inv]

variable [Finite A]

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

include hOpen hπ in
theorem kpSplitCentreQuotient_countable_lc :
    letI := D.adelicTopology
    SecondCountableTopology G ∧ LocallyCompactSpace G := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).secondCountableTopology
  let := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).locallyCompactSpace
  exact ⟨inferInstance, inferInstance⟩

include hOpen hπ hσ in
/-- Closed orbit and compact rational centralizer quotient for a regular elliptic element
of the rational lift modulo the split centre. -/
theorem kpSplitCentreRational_compact_closed (h : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (γ : RationalGL K r) (he : IsRegularElliptic γ) :
    letI := D.adelicTopology
    IsCompactTwistedCentralizerQuotient Γ (ContinuousMulEquiv.refl G) (q (σ γ)) ∧
      IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) (q (σ γ))) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ h hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ h
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ h
  let := hq.secondCountableTopology
  let := hq.locallyCompactSpace
  let : T2Space (AdelicGL.determinantNormOne K r) :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hproj := isProperMap_kpSplitCentreQuotientProjection D hOpen hπ h hA
  refine rationalConjugacyGeometry_of_isProperMap hproj (rational_image D σ hσ h)
    (show q (σ γ) ∈ Γ from ⟨_, ⟨γ, rfl⟩, rfl⟩) ?_ ?_
  · rw [show kpSplitCentreQuotientProjection D h (q (σ γ)) = adelicDeterminantNormOnePoint K r γ
      from Subtype.ext (kpSplitCentreQuotientProjection_rational D σ hσ h γ)]
    exact adelicRegularCentralizerCompactQuotient K r γ he.2 he.1
  · exact isClosed_normOneRationalConjugacyOrbit K r h γ he.1 _
      (kpSplitCentreQuotientProjection_rational D σ hσ h γ)

end Langlands.KazhdanPatterson
