import Langlands.Covering.KazhdanPatterson.CoveredBlockIwahori
import Langlands.Representation.Classification.TwoBlockExponentNonUnitarizabilityProof

/-! # Admissibility and coefficient growth in covered parabolic induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect MeasureTheory
open Classification.TwoBlockExponentNonUnitarizability

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The normalized parabolic covariance representation for the covered standard parabolic. -/
abbrev kpInducingRepresentation :
    letI := D.topology
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := D.isTopologicalGroup
    ∀ A : SmoothRep.{0, u, v} ℂ (kpParabolicTriple σ D hn B).M,
      Representation ℂ (kpParabolicTriple σ D hn B).P A := by
  letI := D.topology
  letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI := D.locallyCompactSpace
  letI := D.isTopologicalGroup
  exact fun A => (trivialRadicalCharacter (kpParabolicTriple σ D hn B)).inducingRepresentation A.representation

/-- Admissibility of normalized covariance before induction, proved by pulling back fixed
spaces along the continuous Levi section of the covered parabolic. -/
theorem isAdmissible_kpInducingRepresentation :
    letI := D.topology
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := D.isTopologicalGroup
    ∀ A : SmoothRep.{0, u, v} ℂ (kpParabolicTriple σ D hn B).M,
      A.IsAdmissible → IsAdmissible (kpInducingRepresentation σ D hn B A) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro A hA
  let T := kpParabolicTriple σ D hn B
  let τ := twist T.halfModulus A.representation
  have hτ : IsAdmissible τ := (isAdmissible_twist_iff T.halfModulus A.representation
    T.isOpen_ker_halfModulus).mpr hA
  have hρ : kpInducingRepresentation σ D hn B A = τ.comp T.projection := by
    ext p v
    rw [show kpInducingRepresentation σ D hn B A p v =
      ((trivialRadicalCharacter T).inflation p * (T.halfModulus (T.projection p) : ℂ) : ℂ) •
        A.representation (T.projection p) v from rfl]
    have hp : (trivialRadicalCharacter T).inflation p = 1 := rfl
    simp only [hp, Units.val_one, one_mul]
    rfl
  rw [hρ]
  refine ⟨isSmooth_comp T.projection (continuous_kpParabolicTriple_projection σ D hn B) hτ.1, ?_⟩
  intro K
  have hsection : Continuous T.sectionM := continuous_subtype_val.subtype_mk _
  let L := K.comap T.sectionM hsection
  have hle : fixedVectors (τ.comp T.projection) K.toSubgroup ≤ fixedVectors τ L.toSubgroup := by
    intro v hv m
    have he := hv (⟨T.sectionM m.val, m.property⟩ : K)
    change τ (T.projection (T.sectionM m.val)) v = v at he
    change τ m.val v = v
    simpa only [T.projection_sectionM] using he
  let : Module.Finite ℂ (fixedVectors τ L.toSubgroup) := hτ.2 L
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Compactness of the covered flag quotient makes normalized induction of admissible
Levi data admissible. -/
theorem isAdmissible_kpNormalizedInduction :
    letI := D.topology
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B),
      A.obj.IsAdmissible → ((kpNormalizedInduction σ D hn ε B).obj A).obj.IsAdmissible := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  intro ε A hA
  let T := kpParabolicTriple σ D hn B
  let : CompactSpace (Induction.LeftQuotient T.P) := kpParabolic_compactSpace σ D hn B
  exact Induction.smoothInduced_isAdmissible_of_compactSpace T.P _
    (isAdmissible_kpInducingRepresentation σ D hn B A.obj hA)

/-- An eigenvector of a contracting lifted block scalar whose normalized eigenvalue has norm
strictly larger than one gives unbounded coefficients in the covered induction. -/
theorem not_isUnitarizable_kpNormalizedInduction_of_blockScalar :
    letI := D.topology
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := D.isTopologicalGroup
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B), A.obj.IsAdmissible →
      ∀ (a : Fin B.length → Fˣ),
        AllField.GeneralLinear.BlockShape.IsWeaklyContracting B (LocalFieldData.ofInstances F) a →
      ∀ (z : (kpParabolicTriple σ D hn B).M), projection σ z.val = B.blockScalar F a →
      ∀ (w : A.obj), w ≠ 0 → ∀ c : ℂ, 1 < ‖c‖ →
        kpInducingRepresentation σ D hn B A.obj ((kpParabolicTriple σ D hn B).sectionM z) w = c • w →
        ¬ IsUnitarizable (((kpNormalizedInduction σ D hn ε B).obj A).obj.representation) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : T2Space σ.Extension := D.t2Space
  intro ε A hA a ha z hz w hw c hc heig
  let T := kpParabolicTriple σ D hn B
  let ρ := kpInducingRepresentation σ D hn B A.obj
  have hρ := isAdmissible_kpInducingRepresentation σ D hn B A.obj hA
  have hI : IsAdmissible (Induction.smoothInduced T.P ρ) :=
    isAdmissible_kpNormalizedInduction σ D hn B ε A hA
  obtain ⟨L, hL⟩ := hρ.1 w
  obtain ⟨O, hO, hOL⟩ := isOpen_induced_iff.mp L.isOpen
  have h1O : (1 : σ.Extension) ∈ O := by
    have h1 : (1 : T.P) ∈ (L : Set T.P) := L.one_mem
    rw [← hOL] at h1
    exact h1
  obtain ⟨K, hK, hKO, hfac⟩ :=
    exists_kpBlockContracting_compactOpenSubgroup σ D hn B a ha z.val hz O hO h1O
  have hfix : w ∈ fixedVectors ρ (Induction.conjOpenSubgroup T.P K 1).toSubgroup := by
    intro q
    have hqK : q.val.val ∈ K := by
      have h := Induction.mem_conjOpenSubgroup.mp q.property
      simpa using h
    have hqL : q.val ∈ L := by
      change q.val ∈ (L : Set T.P)
      rw [← hOL]
      exact hKO hqK
    exact hL ⟨q.val, hqL⟩
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hw
  have hcofinal (S : OpenSubgroup σ.Extension) :
      ∃ V : OpenSubgroup σ.Extension, IsCompact (V : Set σ.Extension) ∧ V ≤ S := by
    obtain ⟨V, hV, hVS⟩ := compactOpenSubgroupBasis σ.Extension
      (S : Set σ.Extension) S.mem_nhds_one
    exact ⟨V, hV, fun _ hx => hVS hx⟩
  let : MeasurableSpace σ.Extension := borel σ.Extension
  let : BorelSpace σ.Extension := ⟨rfl⟩
  change ¬ IsUnitarizable (Induction.smoothInduced T.P ρ)
  exact not_isUnitarizable_of_growth T.P ρ hcofinal hI (Measure.haar : Measure σ.Extension)
    K hK _ z.val c hc w ℓ hℓ
    (eval_doubleCosetSection_mul_pow T.P ρ K hK w hfix (T.sectionM z) c heig hfac)

end Langlands.KazhdanPatterson
