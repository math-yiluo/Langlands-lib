import Langlands.Covering.KazhdanPatterson.KPOppositeFamilyInputStatements
import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationStatement
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityCriterionProof
import Langlands.Covering.KazhdanPatterson.CoverPrincipalLevel
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Representation.Hecke.CompressedMapEquivalence
import Langlands.Representation.Twist.AlgebraProof
import Mathlib.Analysis.Real.Cardinality

/-! # Induction from the opposite parabolic of an irreducible induced representation

From the three statements of `KPOppositeFamilyInputStatements`, an irreducible admissible
genuine representation `τ` of a covered Levi with irreducible normalized induction `i(τ)` has
`ī(τ) ≅ i(τ)`, where `ī` is the normalized induction from the opposite parabolic. Together with
the reversal isomorphism `(πₖ × ⋯ × π₁)_ω ≅ ī((π₁ ⊗ ⋯ ⊗ πₖ)_ω)` this gives the statement
`KPIrreducibleProductCommutationStatement`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

/-- If a property holds, outside a finite set of real numbers, for some index of a countable
family, then one index works for infinitely many real numbers. -/
theorem exists_infinite_setOf_of_finite {ι : Type*} [Countable ι] {S : Set ℝ} (hS : S.Finite)
    (Q : ℝ → ι → Prop) (hQ : ∀ s ∉ S, ∃ j, Q s j) : ∃ j, {s | Q s j}.Infinite := by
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

section Comparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- The twist by the zeroth member of the real family is the identity. -/
def kpZeroRealTwistIso (a : Fin B.length → ℤ)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    (coveredLeviBlockRealPowerTwist B σ D ε (fun i => 0 * (a i : ℝ))).obj τ ≅ τ := by
  letI : TopologicalSpace σ.Extension := D.topology
  have hχ : coveredLeviBlockRealPowerCharacter B σ (fun i => 0 * (a i : ℝ)) = 1 := by
    ext x
    simp [coe_coveredLeviBlockRealPowerCharacter]
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq (by
    change Langlands.twist (coveredLeviBlockRealPowerCharacter B σ (fun i => 0 * (a i : ℝ)))
      τ.obj.representation = τ.obj.representation
    rw [hχ, twist_one])))

include hn in
/-- An irreducible genuine representation of a covered Levi is admissible. -/
theorem kpGenuineLevi_isAdmissible_of_isIrreducible
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible → τ.obj.IsAdmissible := by
  obtain ⟨I, rfl⟩ := CuspidalSupportReduction.exists_kpRootShape_eq B
  exact kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory I τ.obj

end Comparison

/-- **Opposite induction of an irreducible induced representation.** Assume the three
statements of `KPOppositeFamilyInputStatements`. Let `τ` be an irreducible admissible genuine
representation of the covered Levi of a block shape `B` whose normalized induction `i(τ)` is
irreducible. Then the normalized induction `ī(τ)` from the opposite parabolic is isomorphic to
`i(τ)`. -/
theorem kpOppositeInduction_iso_of_inputs
    (h3 : KPOppositeGenericIntertwinerStatement.{u})
    (h2 : KPOppositeHeckeSpecializationStatement.{u})
    (h4 : KPOppositeFixedDimensionStatement.{u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape (m + 1))
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible → τ.obj.IsAdmissible →
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.IsIrreducible →
    Nonempty (((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj ≅
      ((kpNormalizedInduction σ D hn ε B).obj τ).obj) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hirr hadm hY
  let a : Fin B.length → ℤ := fun i => ((i : ℕ) : ℤ)
  have ha : Function.Injective a := fun i j h => Fin.ext (by simpa [a] using h)
  have hfin := h3 F (m + 1) n σ D hn ε B τ a hirr ha
  let L : ℕ → OpenSubgroup σ.Extension := fun j => kpLevelOpenSubgroup σ D j
  obtain ⟨j, hj⟩ := exists_infinite_setOf_of_finite hfin
    (fun s j =>
      let τs := (coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ
      let X := ((kpOppositeNormalizedInduction σ D hn ε B).obj τs).obj
      let Y := ((kpNormalizedInduction σ D hn ε B).obj τs).obj
      ∃ (f : X.representation.IntertwiningMap Y.representation)
        (v : fixedVectors X.representation (L j).toSubgroup), f v ≠ 0) (by
      intro s hs
      simp only [Set.mem_ofPred_eq, not_not] at hs
      obtain ⟨f, v, hv⟩ := hs
      obtain ⟨U, hU⟩ := ((kpOppositeNormalizedInduction σ D hn ε B).obj
        ((coveredLeviBlockRealPowerTwist B σ D ε (fun i => s * (a i : ℝ))).obj τ)).obj.isSmooth v
      obtain ⟨j, -, hjU⟩ := exists_isKPGoodLevel_subset σ D hn U.mem_nhds_one
      exact ⟨j, f, ⟨v, Hecke.mem_fixedVectors_of_le (fun k hk => hjU hk) hU⟩, hv⟩)
  have hK : IsCompact ((L j : Set σ.Extension)) := isCompact_kpLevelSubgroup σ D j
  have hspec := h2 F (m + 1) n σ D hn ε B τ a (L j) hK hadm hj 0
  simp only at hspec
  obtain ⟨T₀, hT₀, hcomm₀⟩ := hspec
  let e₀ := kpZeroRealTwistIso σ D ε B a τ
  let eX := (ObjectProperty.ι _).mapIso
    ((kpOppositeNormalizedInduction σ D hn ε B).mapIso e₀.symm)
  let eY := (ObjectProperty.ι _).mapIso ((kpNormalizedInduction σ D hn ε B).mapIso e₀)
  obtain ⟨T, hT, hcomm⟩ := Hecke.exists_compressed_of_equiv
    ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj.isSmooth
    ((kpOppositeNormalizedInduction σ D hn ε B).obj
      ((coveredLeviBlockRealPowerTwist B σ D ε (fun i => 0 * (a i : ℝ))).obj τ)).obj.isSmooth
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.isSmooth
    ((kpNormalizedInduction σ D hn ε B).obj
      ((coveredLeviBlockRealPowerTwist B σ D ε (fun i => 0 * (a i : ℝ))).obj τ)).obj.isSmooth
    (L j) hK (SmoothRep.equivOfIso eX) (SmoothRep.equivOfIso eY) T₀ hcomm₀ hT₀
  obtain ⟨φ⟩ := Hecke.nonempty_equiv_of_compressed_of_finrank_eq
    ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj.isSmooth
    ((kpNormalizedInduction σ D hn ε B).obj τ).obj.isSmooth hY (L j) hK T hcomm hT
    (h4 F (m + 1) n σ D hn ε B τ hadm)
  exact ⟨SmoothRep.mkIso φ⟩

open Aubert.General in
set_option maxHeartbeats 4000000 in
/-- **Kaplan, Lapid and Zou, Proposition 5.2(5), for irreducible products, from the three
inputs.** Conjugation by a lift of the block reversal matrix identifies the product
`(πₖ × ⋯ × π₁)_ω` with the induction of `τ` from the opposite parabolic (the construction of
`kpProductIrreducibilityCriterion`), and `kpOppositeInduction_iso_of_inputs` identifies the
latter with `(π₁ × ⋯ × πₖ)_ω` when that product is irreducible. -/
theorem kpIrreducibleProductCommutation_of_inputs
    (h3 : KPOppositeGenericIntertwinerStatement.{u})
    (h2 : KPOppositeHeckeSpecializationStatement.{u})
    (h4 : KPOppositeFixedDimensionStatement.{u}) :
    KPIrreducibleProductCommutationStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB σs hσs m m' ω τ τ' hτ hτ'
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := B.length_le; omega⟩
  intro hirr
  let σ := G (r + 1)
  let : TopologicalSpace σ.Extension := (D (r + 1)).topology
  let : IsTopologicalGroup σ.Extension := (D (r + 1)).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : LocallyCompactSpace σ.Extension := (D (r + 1)).locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := (D (r + 1)).nonarchimedeanGroup
  let κ := fun i : Fin B.length => K (B.size i)
  obtain ⟨g, hg⟩ := projection_surjective σ (B.reverseMatrix F)
  have hgM (x : σ.Extension) :
      x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B.reverse σ := by
    rw [kpReverseLevi_mem_iff B σ g hg (g⁻¹ * x * g)]
    have hx : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [hx]
  let X := (GenuineSmoothRep.pullbackFunctor (leviPreimageCoefficientInclusion B.reverse σ) ε
    (conjugationEquiv g hgM) (leviPreimageCoefficientInclusion B σ)
    (conjugationEquiv_comp_leviPreimageCoefficientInclusion B σ (D (r + 1)) hgM)).obj τ'
  have hX : IsGenuineMetaplecticTensorProduct B n σ hn (D (r + 1)) ε κ H c m hA
      (fun i => D (B.size i)) hB σs ω X :=
    isGenuineMetaplecticTensorProduct_reverseConjugate B n σ hn (D (r + 1)) ε κ H c m m' hA
      (fun i => D (B.size i)) hB σs ω hg hgM τ' hτ'
  have hU' := kpMetaplecticTensorProduct F n hζ hn hA H hH c B hB (hc (r + 1)) (ψ (r + 1))
    (fun i => hc (B.size i)) (fun i => ψ (B.size i)) (hψ (r + 1)) (fun i => hψ (B.size i))
  let Uniq (σ' : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)) : Prop :=
    ∀ (mσ : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ'
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (Dσ : LocalSplitData (projection σ')) (ωσ : Subgroup.center σ'.Extension →* ℂˣ),
      letI : TopologicalSpace σ'.Extension := Dσ.topology
      ∀ Y Z : KPGenuineLeviSmoothRep.{u, u} σ' Dσ.topology ε B,
        IsGenuineMetaplecticTensorProduct B n σ' hn Dσ ε κ H c mσ hA
          (fun i => D (B.size i)) hB σs ωσ Y →
        IsGenuineMetaplecticTensorProduct B n σ' hn Dσ ε κ H c mσ hA
          (fun i => D (B.size i)) hB σs ωσ Z →
        Nonempty (Y ≅ Z)
  have huniq : Uniq (steinbergKPCocycle (hc (r + 1)) (ψ (r + 1)) n hn hA H c) := by
    intro mσ Dσ ωσ
    exact (hU' mσ Dσ (fun i => D (B.size i)) ε σs hσs ωσ).2
  obtain ⟨eτ⟩ := (congrArg Uniq
    (steinbergKPCocycle_eq_twist_zero (hc (r + 1)) (ψ (r + 1)) hn hA H c)).mp huniq m
      (D (r + 1)) ω τ X hτ hX
  let T := kpOppositeParabolicTriple σ (D (r + 1)) hn B
  let R := kpParabolicTriple σ (D (r + 1)) hn B.reverse
  have hgM' : ∀ x : σ.Extension, x ∈ T.M ↔ g⁻¹ * x * g ∈ R.M := hgM
  have hgU : ∀ x : σ.Extension, x ∈ T.U ↔ g⁻¹ * x * g ∈ R.U := by
    intro x
    rw [kpRadical_reversal_conjugation σ (D (r + 1)) hn B g hg (g⁻¹ * x * g)]
    have hx : g⁻¹⁻¹ * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [hx]
  let eA : τ.obj ≅ (conjugationFunctor g hgM').obj τ'.obj := (ObjectProperty.ι _).mapIso eτ
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups R.U R.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups σ (D (r + 1)) hn B.reverse)
  let eUpper := (ClosedSemidirect.trivialRadicalCharacter R).normalizedInductionIso
    R.isSemidirectDecomposition rfl hδ τ'.obj
  let eConj := inductionConjugationIsoApp R.isSemidirectDecomposition
    T.isSemidirectDecomposition g (kpReverse_conj_mem_oppositeParabolic_iff σ (D (r + 1)) hn B g hg)
    hgM' hgU R.closed_U T.closed_U τ'.obj
  let I := normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition T.closed_U
  let e : ((kpNormalizedInduction σ (D (r + 1)) hn ε B.reverse).obj τ').obj ≅ I.obj τ.obj :=
    eUpper ≪≫ eConj ≪≫ I.mapIso eA.symm
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ (D (r + 1)) hn B g hg)
  let eT := (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso
    T.isSemidirectDecomposition rfl hδT τ.obj
  let e' : ((kpNormalizedInduction σ (D (r + 1)) hn ε B.reverse).obj τ').obj ≅
      ((kpOppositeNormalizedInduction σ (D (r + 1)) hn ε B).obj τ).obj := e ≪≫ eT.symm
  have hadm : τ.obj.IsAdmissible :=
    kpGenuineLevi_isAdmissible_of_isIrreducible σ (D (r + 1)) hn ε B τ hτ.1
  obtain ⟨eXY⟩ := kpOppositeInduction_iso_of_inputs h3 h2 h4 σ (D (r + 1)) hn ε B τ hτ.1 hadm
    hirr
  exact ⟨ObjectProperty.isoMk _ (eXY.symm ≪≫ e'.symm)⟩

end Langlands.KazhdanPatterson
