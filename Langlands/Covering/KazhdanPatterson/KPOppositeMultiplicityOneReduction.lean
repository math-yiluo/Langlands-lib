import Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneStatement
import Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements
import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleProof
import Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Representation.Hecke.CompressedSubquotient
import Langlands.Representation.Twist.AlgebraProof
import Mathlib.Analysis.Real.Cardinality

/-! # The quotient of the opposite induction from generic intertwiners

From the statements `KPOppositeGenericIntertwinerStatement` and
`KPOppositeHeckeSpecializationStatement` this module derives
`KPOppositeQuotientSubrepresentationStatement`: under the two Jacquet multiplicity-one
hypotheses, every irreducible quotient of the opposite induction `ī(τ)` is isomorphic to every
irreducible subrepresentation of the induction `i(τ)`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u

/-- If a property holds, outside a finite set of real numbers, for some index of a countable
family, then one index works for infinitely many real numbers. -/
private theorem exists_index_infinite_setOf {ι : Type*} [Countable ι] {S : Set ℝ}
    (hS : S.Finite) (Q : ℝ → ι → Prop) (hQ : ∀ s ∉ S, ∃ j, Q s j) :
    ∃ j, {s | Q s j}.Infinite := by
  by_contra h
  have h' : ∀ j, {s | Q s j}.Finite := fun j => Set.not_infinite.mp fun hj => h ⟨j, hj⟩
  apply Cardinal.not_countable_real
  have hsub : (Set.univ : Set ℝ) ⊆ S ∪ ⋃ j, {s | Q s j} := by
    intro s _
    by_cases hs : s ∈ S
    · exact Or.inl hs
    · obtain ⟨j, hj⟩ := hQ s hs
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
  exact (hS.countable.union (Set.countable_iUnion fun j => (h' j).countable)).mono hsub

section Basis

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The cover of `GL_0` is discrete: the trivial subgroup is a compact open subgroup. -/
theorem exists_kpCompactOpenSubgroup_basis_zero
    (σ : CentralTwoCocycle (GeneralLinear 0 F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    ∃ L : ℕ → OpenSubgroup σ.Extension, (∀ j, IsCompact (L j : Set σ.Extension)) ∧
      ∀ N ∈ nhds (1 : σ.Extension), ∃ j, (L j : Set σ.Extension) ⊆ N := by
  let : TopologicalSpace σ.Extension := D.topology
  have hrange : Set.range D.lift = ({1} : Set σ.Extension) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have hu : u = 1 := Subtype.ext (Subsingleton.elim _ _)
      rw [hu, map_one, Set.mem_singleton_iff]
    · rintro rfl
      exact ⟨1, map_one _⟩
  have hopen : IsOpen ((⊥ : Subgroup σ.Extension) : Set σ.Extension) := by
    rw [Subgroup.coe_bot, ← hrange]
    exact D.isOpenEmbedding_lift.isOpen_range
  let L : OpenSubgroup σ.Extension := ⟨⊥, hopen⟩
  refine ⟨fun _ => L, fun _ => ?_, fun N hN => ⟨0, ?_⟩⟩
  · change IsCompact ((⊥ : Subgroup σ.Extension) : Set σ.Extension)
    rw [Subgroup.coe_bot]
    exact isCompact_singleton
  · change ((⊥ : Subgroup σ.Extension) : Set σ.Extension) ⊆ N
    rw [Subgroup.coe_bot, Set.singleton_subset_iff]
    exact mem_of_mem_nhds hN

/-- A sequence of compact open subgroups of the cover of `GL_r` that is a neighbourhood basis
of the identity. -/
theorem exists_kpCompactOpenSubgroup_basis :
    ∀ {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
      (D : LocalSplitData (projection σ)), (n : F) ≠ 0 →
      letI := D.topology
      ∃ L : ℕ → OpenSubgroup σ.Extension, (∀ j, IsCompact (L j : Set σ.Extension)) ∧
        ∀ N ∈ nhds (1 : σ.Extension), ∃ j, (L j : Set σ.Extension) ⊆ N
  | 0, σ, D, _ => exists_kpCompactOpenSubgroup_basis_zero σ D
  | _ + 1, σ, D, hn => ⟨kpLevelOpenSubgroup σ D, fun j => isCompact_kpLevelSubgroup σ D j,
      fun _ hN => (exists_isKPGoodLevel_subset σ D hn hN).imp fun _ h => h.2⟩

end Basis

section Reduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- The twist by the block character with all exponents zero is the identity. -/
def coveredLeviBlockRealPowerTwistIsoOfEqZero (β : Fin B.length → ℝ) (hβ : ∀ i, β i = 0)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    (coveredLeviBlockRealPowerTwist B σ D ε β).obj τ ≅ τ := by
  letI : TopologicalSpace σ.Extension := D.topology
  have hχ : coveredLeviBlockRealPowerCharacter B σ β = 1 := by
    ext x
    simp [coe_coveredLeviBlockRealPowerCharacter, hβ]
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq (by
    change Langlands.twist (coveredLeviBlockRealPowerCharacter B σ β)
      τ.obj.representation = τ.obj.representation
    rw [hχ, twist_one])))

include hn in
/-- An irreducible genuine representation of a covered Levi is admissible. -/
theorem kpCoveredLevi_isAdmissible_of_isIrreducible
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible → τ.obj.IsAdmissible := by
  obtain ⟨I, rfl⟩ := CuspidalSupportReduction.exists_kpRootShape_eq B
  exact kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory I τ.obj

/-- The normalized induction of an irreducible genuine representation of a covered Levi has
finite length. -/
theorem kpNormalizedInduction_obj_hasFiniteLength
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible → ((kpNormalizedInduction σ D hn ε B).obj τ).obj.HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro hτ
  let S := kpParabolicTriple σ D hn B
  have hUc := kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups S.U S.closed_U hUc
  exact SmoothRep.hasFiniteLength_of_iso (S.trivialRadicalNormalizedInductionIso hδ τ.obj).symm
    (kpParabolic_normalizedInduction_hasFiniteLength σ D hn B τ.obj hτ)

/-- **Detection of the quotient of the opposite induction.** Let `τ` be irreducible with
multiplicity one in the normalized Jacquet module of `ī(τ)`, and let `P` be an irreducible
quotient of `ī(τ)`. Every irreducible subrepresentation `E` of `i(τ)` that is a subquotient of
`ī(τ)` is isomorphic to `P`: both contain `τ` in their Jacquet modules. -/
theorem kpOppositeQuotient_iso_of_isSubquotient
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible →
      HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj
        ((kpOppositeNormalizedInduction σ D hn ε B).obj τ)).obj.obj τ.obj.obj 1 →
      ∀ P E : SmoothRep.{0, u, u} ℂ σ.Extension, P.IsIrreducible → E.IsIrreducible →
        P.IsQuotient ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj →
        E.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ).obj →
        SmoothRep.IsSubquotient E ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj →
        Nonempty (P ≅ E) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro hτ hm P E hP hE hPQ hEI hEQ
  obtain ⟨q, hq⟩ := hPQ
  obtain ⟨j, hj⟩ := hEI
  let S := kpParabolicTriple σ D hn B
  let T := kpOppositeParabolicTriple σ D hn B
  let R := kpParabolicTriple σ D hn B.reverse
  let Q := (kpOppositeNormalizedInduction σ D hn ε B).obj τ
  obtain ⟨w, hw⟩ := projection_surjective σ (B.reverseMatrix F)
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ D hn B w hw)
  let IndT := normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition T.closed_U
  let eT : Q.obj ≅ IndT.obj τ.obj := T.trivialRadicalNormalizedInductionIso hδT τ.obj
  let eR := inductionConjugationIsoApp T.isSemidirectDecomposition R.isSemidirectDecomposition
    w⁻¹ (kpParabolic_reversal_conjugation σ D hn B w hw) (kpLevi_reversal_conjugation B σ w hw)
    (kpRadical_reversal_conjugation σ D hn B w hw) T.closed_U R.closed_U τ.obj
  have hconj : ((conjugationFunctor w⁻¹ (kpLevi_reversal_conjugation B σ w hw)).obj
      τ.obj).IsIrreducible :=
    (isIrreducible_conjugationFunctor_obj_iff w⁻¹ (kpLevi_reversal_conjugation B σ w hw)
      τ.obj).mpr hτ
  have hQ : Q.obj.HasFiniteLength := SmoothRep.hasFiniteLength_of_iso (eT ≪≫ eR).symm
    (kpParabolic_normalizedInduction_hasFiniteLength σ D hn B.reverse _ hconj)
  have hUc := kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups S.U S.closed_U hUc
  let J := jacquetFunctor.{u, u} S.isSemidirectDecomposition S.closed_U
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J :=
    jacquetFunctor_mapsShortExactIntertwiners S.isSemidirectDecomposition S.closed_U hUc
  have hJT : HasJordanHolderMultiplicity (J.obj Q.obj).obj τ.obj.obj 1 := hm
  have hτP : SmoothRep.IsSubquotient τ.obj (J.obj P) := by
    let : P.representation.IsIrreducible := hP
    let : Nontrivial P := CuspidalSupport.nontrivial_of_isIrreducible P.representation
    have hq0 : eT.inv ≫ q ≠ 0 := by
      intro h0
      have hq' : q = 0 := by
        calc
          q = eT.hom ≫ (eT.inv ≫ q) := by simp
          _ = 0 := by simp [h0]
      obtain ⟨x, hx⟩ := exists_ne (0 : P)
      obtain ⟨y, rfl⟩ := hq x
      apply hx
      rw [hq']
      rfl
    exact kpUpperJacquet_hasOppositeInducingSubobject σ D hn B τ.obj hτ P (eT.inv ≫ q) hq0
  have hτE : SmoothRep.IsSubquotient τ.obj (J.obj E) := by
    let eS : ((kpNormalizedInduction σ D hn ε B).obj τ).obj ≅
        (normalizedInductionFunctor.{u, u} S.isSemidirectDecomposition S.closed_U).obj τ.obj :=
      S.trivialRadicalNormalizedInductionIso hδ τ.obj
    have hj' : Function.Injective (SmoothRep.hom (j ≫ eS.hom)) := by
      intro x y hxy
      apply hj
      have h := congrArg (SmoothRep.hom eS.inv) hxy
      change SmoothRep.hom ((j ≫ eS.hom) ≫ eS.inv) x =
        SmoothRep.hom ((j ≫ eS.hom) ≫ eS.inv) y at h
      simpa using h
    exact isSubquotient_jacquetFunctor_of_injective_induction S hδ τ.obj hτ E hE (j ≫ eS.hom) hj'
  have hPQ' : SmoothRep.IsSubquotient P Q.obj :=
    SmoothRep.isSubquotient_iff_exists.mpr ⟨Q.obj, 𝟙 Q.obj, q, Function.injective_id, hq⟩
  obtain ⟨-, hdet⟩ := SmoothRep.multiplicity_one_of_exactImage J hJ hQ hP hPQ' hτ hτP hJT
  exact hdet E hE hEQ hτE

set_option maxHeartbeats 2000000 in
/-- **A compressed map from the opposite induction.** Assume the generic intertwiner and
Hecke specialization statements, and let `τ` be irreducible. Inside every open subgroup `U`
of the cover there is a compact open subgroup `K` with a nonzero map from the `K`-fixed
vectors of `ī(τ)` to those of `i(τ)` commuting with the compressed actions. -/
theorem exists_kpOpposite_compressed_of_inputs
    (h3 : KPOppositeGenericIntertwinerStatement.{u})
    (h2 : KPOppositeHeckeSpecializationStatement.{u})
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    letI := D.isTopologicalGroup
    τ.obj.IsIrreducible → ∀ U : OpenSubgroup σ.Extension,
      ∃ (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension))
        (T : fixedVectors ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj.representation
            K.toSubgroup →ₗ[ℂ]
          fixedVectors ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation
            K.toSubgroup),
        (K : Set σ.Extension) ⊆ U ∧ T ≠ 0 ∧ ∀ g : σ.Extension,
          T ∘ₗ Jacquet.compressedAction _
              ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj.isSmooth K hK g =
            Jacquet.compressedAction _
              ((kpNormalizedInduction σ D hn ε B).obj τ).obj.isSmooth K hK g ∘ₗ T := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hirr U
  obtain ⟨L, hLc, hLb⟩ := exists_kpCompactOpenSubgroup_basis σ D hn
  let a : Fin B.length → ℤ := fun i => ((i : ℕ) : ℤ)
  have ha : Function.Injective a := fun i j h => Fin.ext (by simpa [a] using h)
  have hfin := h3 F r n σ D hn ε B τ a hirr ha
  obtain ⟨j, hj⟩ := exists_index_infinite_setOf hfin
    (fun s j => (L j : Set σ.Extension) ⊆ U ∧
      let τs := (coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ
      let X := ((kpOppositeNormalizedInduction σ D hn ε B).obj τs).obj
      let Y := ((kpNormalizedInduction σ D hn ε B).obj τs).obj
      ∃ (f : X.representation.IntertwiningMap Y.representation)
        (v : fixedVectors X.representation (L j).toSubgroup), f v ≠ 0) (by
      intro s hs
      simp only [Set.mem_ofPred_eq, not_not] at hs
      obtain ⟨f, v, hv⟩ := hs
      obtain ⟨U', hU'⟩ := ((kpOppositeNormalizedInduction σ D hn ε B).obj
        ((coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ)).obj.isSmooth v
      obtain ⟨j, hjU⟩ := hLb ((U : Set σ.Extension) ∩ U')
        (Filter.inter_mem U.mem_nhds_one U'.mem_nhds_one)
      exact ⟨j, fun x hx => (hjU hx).1, f,
        ⟨v, fixedVectors_antitone _ (fun x hx => (hjU hx).2) hU'⟩, hv⟩)
  have hLU : (L j : Set σ.Extension) ⊆ U := hj.nonempty.some_mem.1
  have hinf := hj.mono fun s hs => hs.2
  have hadm := kpCoveredLevi_isAdmissible_of_isIrreducible σ D hn ε B τ hirr
  have hspec := h2 F r n σ D hn ε B τ a (L j) (hLc j) hadm hinf 0
  simp only at hspec
  obtain ⟨T₀, hT₀, hcomm₀⟩ := hspec
  let e₀ := coveredLeviBlockRealPowerTwistIsoOfEqZero σ D ε B (fun i => 0 * (a i : ℝ))
    (fun _ => zero_mul _) τ
  let eX := (ObjectProperty.ι _).mapIso
    ((kpOppositeNormalizedInduction σ D hn ε B).mapIso e₀.symm)
  let eY := (ObjectProperty.ι _).mapIso ((kpNormalizedInduction σ D hn ε B).mapIso e₀)
  obtain ⟨T, hT, hcomm⟩ := Hecke.exists_compressed_of_iso (L j) (hLc j) eX eY T₀ hcomm₀ hT₀
  exact ⟨L j, hLc j, T, hLU, hT, hcomm⟩

/-- **The quotient of the opposite induction is the subrepresentation of the induction**,
assuming the generic intertwiner and Hecke specialization statements. -/
theorem kpOppositeQuotient_iso_subrepresentation_of_inputs
    (h3 : KPOppositeGenericIntertwinerStatement.{u})
    (h2 : KPOppositeHeckeSpecializationStatement.{u})
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj
      ((kpNormalizedInduction σ D hn ε B).obj τ)).obj.obj τ.obj.obj 1 →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj
      ((kpOppositeNormalizedInduction σ D hn ε B).obj τ)).obj.obj τ.obj.obj 1 →
    ∀ π Z : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      π.obj.IsIrreducible → Z.obj.IsIrreducible →
      π.obj.IsQuotient ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj →
      Z.obj.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ).obj →
      Nonempty (π ≅ Z) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hτ hmI hmIbar π Z hπ hZ hπQ hZI
  obtain ⟨X, -, -, hXuniq, -⟩ :=
    kpNormalizedInduction_socle_of_jacquetMultiplicityOne σ D hn ε B τ hτ hmI
  obtain ⟨eZ⟩ := hXuniq Z.obj hZ hZI
  let : Nontrivial Z.obj := CuspidalSupportReduction.nontrivial_of_isIrreducible hZ
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Z.obj)
  obtain ⟨U, hU⟩ := Z.obj.isSmooth z₀
  obtain ⟨K, hK, T, hKU, hT0, hT⟩ :=
    exists_kpOpposite_compressed_of_inputs σ D hn ε B h3 h2 τ hτ U
  have hz₀K : z₀ ∈ fixedVectors Z.obj.representation K.toSubgroup :=
    fixedVectors_antitone _ (fun x hx => hKU hx) hU
  have hfix : ∀ E : SmoothRep.{0, u, u} ℂ σ.Extension, E.IsIrreducible →
      E.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ).obj →
      ∃ w ∈ fixedVectors E.representation K.toSubgroup, w ≠ 0 := by
    intro E hE hEI
    obtain ⟨eE⟩ := hXuniq E hE hEI
    exact Hecke.exists_fixedVector_ne_zero_of_iso (eZ ≪≫ eE.symm) K.toSubgroup hz₀K hz₀
  obtain ⟨E, hE, hEI, hEQ⟩ := Hecke.exists_irreducible_subrepresentation_isSubquotient_of_compressed
    (kpNormalizedInduction_obj_hasFiniteLength σ D hn ε B τ hτ) K hK T hT hT0 hfix
  obtain ⟨eπE⟩ := kpOppositeQuotient_iso_of_isSubquotient σ D hn ε B τ hτ hmIbar π.obj E hπ hE
    hπQ hEI hEQ
  obtain ⟨eE⟩ := hXuniq E hE hEI
  exact ⟨ObjectProperty.isoMk _ (eπE ≪≫ eE ≪≫ eZ.symm)⟩

end Reduction

/-- **Reduction of the multiplicity-one comparison** to the generic intertwiner and Hecke
specialization statements. -/
theorem kpOppositeQuotientSubrepresentation_of_inputs
    (h3 : KPOppositeGenericIntertwinerStatement.{u})
    (h2 : KPOppositeHeckeSpecializationStatement.{u}) :
    KPOppositeQuotientSubrepresentationStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε B τ
  exact kpOppositeQuotient_iso_subrepresentation_of_inputs σ D hn ε B h3 h2 τ

end Langlands.KazhdanPatterson
