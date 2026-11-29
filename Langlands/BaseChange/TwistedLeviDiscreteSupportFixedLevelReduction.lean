import Langlands.BaseChange.RelativeCuspidalEmbedding
import Langlands.BaseChange.RelativeDiscreteSupportFixedLevel
import Langlands.BaseChange.TwistedLeviDiscreteSupportExtraction
import Langlands.BaseChange.TwistedLeviDiscreteSupportFinitenessStatement
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Classification.TrivialGroupQuotient
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.ProductLeviSupportCut
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes

/-! # Fixed-level discrete-support finiteness from blockwise extraction -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open Classification CuspidalSupport GeneralLinear Geometric MeasureTheory PadicField.TopologicalData
open WeylBranchPieces (IsSubquotient)

universe u v z

set_option backward.isDefEq.respectTransparency.types false

private theorem exists_refinement_of_parabolic_le {E : Type v} [Field E]
    {n : ℕ} {B C : BlockShape n} (hCB : C.parabolic E ≤ B.parabolic E) :
    ∃ S : BlockRefinement B, B.flatten S = C := by
  apply Aubert.exists_refinement_of_cuts_subset B C
  apply (blockWeyl_le_iff_cuts_subset B C).mp
  intro w hw
  exact (permutation_mem_parabolic_iff E B w).mp
    (hCB ((permutation_mem_parabolic_iff E C w).mpr hw))

private def equivScalarLine {G : Type v} [Group G] [Subsingleton G]
    {V : Type z} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : π.IsIrreducible) : (Representation.trivial ℂ G (ULift.{z} ℂ)).Equiv π := by
  classical
  let := hπ
  let := CharacterSeparation.nontrivial_of_isIrreducible hπ
  let w : V := (exists_ne (0 : V)).choose
  have hw : w ≠ 0 := (exists_ne (0 : V)).choose_spec
  let e : ULift.{z} ℂ ≃ₗ[ℂ] ℂ := ULift.moduleEquiv
  let f := scalarLineIntertwiningMap (Representation.trivial ℂ G (ULift.{z} ℂ)) π e w
  refine f.ofBijective ⟨(smul_left_injective ℂ hw).comp e.injective, ?_⟩
  apply (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right
  intro hf
  apply hw
  have h := congrArg (fun q => q (e.symm 1)) hf
  simpa [f, scalarLineIntertwiningMap] using h

private theorem exists_fixedLevelCover_rankZero {F : Type u} [Field F]
    {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
    (σ : E ≃ₐ[F] E) (B : BlockShape 0) (K : OpenSubgroup (B.Levi E)) :
    ∃ U : Finset (IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E)),
      (∀ R ∈ U, fixedVectors R.obj.representation K.toSubgroup ≠ ⊥ ∧
        IsLeviSigmaStable σ B R.obj.representation) ∧
      ∀ (P : IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E)),
        fixedVectors P.obj.representation K.toSubgroup ≠ ⊥ →
        IsLeviSigmaStable σ B P.obj.representation →
        ∃ R ∈ U, IsUnramifiedTwistOf (leviAut σ B) R.obj.representation P.obj.representation := by
  classical
  let : IsEmpty (Fin B.length) :=
    ⟨fun i => Nat.not_lt_zero i.val (lt_of_lt_of_le i.isLt B.length_le)⟩
  let : Subsingleton (B.Levi E) := inferInstance
  by_cases hex : ∃ R : IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E),
      fixedVectors R.obj.representation K.toSubgroup ≠ ⊥ ∧
        IsLeviSigmaStable σ B R.obj.representation
  · obtain ⟨R, hR⟩ := hex
    refine ⟨{R}, ?_, ?_⟩
    · intro Q hQ
      rw [Finset.mem_singleton.mp hQ]
      exact hR
    · intro P _ _
      refine ⟨R, Finset.mem_singleton_self R, 1, ?_, ?_, ?_⟩
      · intro H hH g hg
        rfl
      · intro g
        rfl
      · rw [twist_one]
        exact ⟨(equivScalarLine P.obj.representation P.property.1).symm.trans
          (equivScalarLine R.obj.representation R.property.1)⟩
  · exact ⟨∅, by simp, fun P hP hσ => (hex ⟨P, hP, hσ⟩).elim⟩

set_option maxHeartbeats 2500000 in
private theorem fixedLevel_padic {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {p : ℕ} [Fact p.Prime]
    {E : PadicField.{v} p} [Algebra F E.Carrier] (T : E.TopologicalData)
    (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (l n : ℕ) (B : BlockShape n)
    (hE : IsCyclicAlgebra σ l) (hn : 0 < n) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup B
    letI := hModule
    ∀ [MeasurableSpace (B.Levi E.Carrier)] [BorelSpace (B.Levi E.Carrier)]
      [T2Space (B.Levi E.Carrier)] [LocallyCompactSpace (B.Levi E.Carrier)]
      [TotallyDisconnectedSpace (B.Levi E.Carrier)]
      (μ : Measure (B.Levi E.Carrier)) [μ.IsHaarMeasure]
      (K : OpenSubgroup (B.Levi E.Carrier)), IsCompact (K : Set (B.Levi E.Carrier)) →
      ∃ U : Finset (IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E.Carrier)),
        (∀ R ∈ U, fixedVectors R.obj.representation K.toSubgroup ≠ ⊥ ∧
          IsLeviSigmaStable σ B R.obj.representation) ∧
        ∀ (W : Type z) [AddCommGroup W] [Module ℂ W]
          (π : Representation ℂ (B.Levi E.Carrier) W),
          IsAdmissible π → π.IsIrreducible → IsLeviSigmaStable σ B π →
          HasLeviSigmaDiscreteSupport σ B μ π → fixedVectors π K.toSubgroup ≠ ⊥ →
          ∃ R ∈ U, IsUnramifiedTwistOf (leviAut σ B) R.obj.representation π := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup B
  let := hModule
  intro _ _ _ _ _ μ _ K hK
  classical
  let : Fintype (BlockRefinement B) := Fintype.ofFinite _
  choose C hC hCover using fun S : BlockRefinement B =>
    relativeDiscreteSupportFixedLevel.{u,v,z} T B S σ l hE hn K hK
  refine ⟨Finset.univ.biUnion C, ?_, ?_⟩
  · intro R hR
    obtain ⟨S, _, hS⟩ := Finset.mem_biUnion.mp hR
    exact hC S R hS
  · intro V _ _ π hπ hπi hπσ hSupport hπK
    let P : IrreducibleAdmissibleRep.{0,v,z} (k := ℂ) (G := B.Levi E.Carrier) :=
      ⟨SmoothRep.of π hπ.1, hπi, hπ⟩
    have coverCommon (C' : BlockShape n)
        (hC' : C'.parabolic E.Carrier ≤ B.parabolic E.Carrier)
        {W : Type z} [AddCommGroup W] [Module ℂ W]
        (ρ : Representation ℂ (B.Levi E.Carrier) W) (hρ : IsLeviSigmaDiscrete σ B μ ρ)
        {X : Type z} [AddCommGroup X] [Module ℂ X]
        (ξ : Representation ℂ (C'.Levi E.Carrier) X) (hξ : ξ.IsIrreducible)
        (hc : IsLeviCuspidal C' ξ) :
        let I := Induction.smoothInduced (relParabolic E.Carrier B C')
          (ξ.comp (relProjection E.Carrier B C'))
        IsSubquotient I π → IsSubquotient I ρ →
          ∃ R ∈ Finset.univ.biUnion C, IsUnramifiedTwistOf (leviAut σ B) R.obj.representation π := by
      obtain ⟨S, rfl⟩ := exists_refinement_of_parabolic_le hC'
      intro I hπI hρI
      obtain ⟨hρa, hρi, A, hOutside⟩ := hρ
      obtain ⟨D, hD, ⟨e⟩⟩ := exists_sigmaStable_leviBlockFactors T σ B hn
        (SmoothRep.of ρ hρa.1) hρa hρi ⟨A⟩
      have hExtract := exists_block_sigmaDiscreteSeries_twist_of_not_mem_leviProperInducedSpan
        T hModule σ B μ ρ hρa hρi A hOutside D hD e
      obtain ⟨R, hR, hTwist⟩ := hCover S P hπK hπσ X ξ hξ hc hπI
        D (fun i => (hD i).2.1) (hρI.of_equiv_right e) hExtract
      exact ⟨R, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, hR⟩, hTwist⟩
    rcases hSupport with hDisc | ⟨C', hC', W, _, _, ρ, hρ, X, _, _, ξ, hξ, hc, hπI, hρI⟩
    · obtain ⟨C', hC', X, _, _, ξ, hξ, hc, hπI⟩ :=
        relativeCuspidalEmbedding.{v,z} T B V π hπ.1 hπi
      exact coverCommon C' hC' π hDisc ξ hξ hc hπI hπI
    · exact coverCommon C' hC' ρ hρ ξ hξ hc hπI hρI

set_option maxHeartbeats 2000000 in
/-- Finite unions over standard block refinements give fixed-level finiteness
for the irreducible stable representations of discrete support. -/
theorem twistedLeviDiscreteSupportFixedLevel :
    TwistedLeviDiscreteSupportFixedLevelStatement.{u,v,z} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let : Module.Finite F E := hE.1
  intro B μ _ K hK
  let : MeasurableSpace (B.Levi E) := borel _
  let : BorelSpace (B.Levi E) := ⟨rfl⟩
  let := levi_t2Space_of_finite F E B
  let := levi_locallyCompactSpace_of_finite F E B
  let := levi_totallyDisconnectedSpace_of_finite F E B
  by_cases hn : 0 < n
  · let := LocalField.FiniteExtension.valuativeRel F E
    let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
    let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    let T := CharZeroLocalField.topologicalData E
    let extensionAlgebra : Algebra F (CharZeroLocalField.padicField E).Carrier := ‹Algebra F E›
    exact @fixedLevel_padic.{u,v,z} F _ _ _ _ _
      (CharZeroLocalField.residueChar E) _ (CharZeroLocalField.padicField E) extensionAlgebra
      T (inferInstanceAs (IsModuleTopology F E)) σ l n B hE hn
      (inferInstanceAs (MeasurableSpace (B.Levi E))) (inferInstanceAs (BorelSpace (B.Levi E)))
      (inferInstanceAs (T2Space (B.Levi E))) (inferInstanceAs (LocallyCompactSpace (B.Levi E)))
      (inferInstanceAs (TotallyDisconnectedSpace (B.Levi E))) μ
      (inferInstanceAs μ.IsHaarMeasure) K hK
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨U, hU, hCover⟩ := exists_fixedLevelCover_rankZero.{u,v,z} σ B K
    refine ⟨U, hU, ?_⟩
    intro V _ _ π hπ hπi hπσ _ hπK
    exact hCover ⟨SmoothRep.of π hπ.1, hπi, hπ⟩ hπK hπσ

end Langlands.BaseChange.TwistedLeviPaleyWiener
