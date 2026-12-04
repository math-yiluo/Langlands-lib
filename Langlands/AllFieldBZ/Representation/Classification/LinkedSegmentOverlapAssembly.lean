import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentOverlapPiece
import Langlands.AllFieldBZ.Representation.CuspidalSupport.AssociationForwardHomSupport
import Langlands.Representation.Classification.LinkedSegmentOverlapAssembly

/-! From the identity graded quotient to the overlapping product map. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.QuotientHom

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.Classification.QuotientHom (tprodMap tprodMap_surjective externalTwoEquiv
  compMap_surjective comp_surjective equiv_surjective nontrivial_of_isIrreducible
  ne_zero_of_surjective_of_nontrivial)

universe uF uV uW

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData} {n : ℕ}

namespace OverlapConfig

variable (O : OverlapConfig.{uF, uV} T n)

set_option maxHeartbeats 1000000 in
/-- Ze80 4.6 step (2), identity-piece form: a natural surjection `η` from the
normalized Jacquet module of the product onto the identity geometric piece, a
surjection from the induced union block onto the first target block, and one from
`π₂` onto the second, give a nonzero intertwiner between the two products. -/
theorem exists_ne_zero_of_identityPiece
    (A : letI := T.topology; ∀ i, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (O.B.size i) F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.term.degree F.Carrier))
    (E₁ : letI := T.topology
      O.SplitJacquetEquiv (A ⟨1, Nat.one_lt_two⟩).representation
        π₁.representation π₂.representation)
    (E : letI := T.topology; ∀ j, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (O.C.size j) F.Carrier))
    (η : letI := T.topology
      Langlands.AllField.Geometric.jacquetInductionFunctor.{uF, uW} T O.B O.C ⟶
        Langlands.AllField.Geometric.geometricPieceFunctor T O.B O.C 1 O.S O.R O.hS.2.1 O.hR.2.1)
    (hη : letI := T.topology
      Function.Surjective (η.app (FiniteTensor.externalSmoothObject A)).hom)
    (f₀ : letI := T.topology
      (Langlands.AllFieldBZ.Parabolic.RefinedInductionTensor.blockRepresentations F T O.C O.R
        (O.targetFactors (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂) (0 : Fin 2)).IntertwiningMap
        (E (0 : Fin 2)).representation)
    (hf₀ : Function.Surjective f₀)
    (f₁ : letI := T.topology
      π₂.representation.IntertwiningMap (E (1 : Fin 2)).representation)
    (hf₁ : Function.Surjective f₁)
    (hE₀ : letI := T.topology; Representation.IsIrreducible (E (0 : Fin 2)).representation)
    (hE₁ : letI := T.topology; Representation.IsIrreducible (E (1 : Fin 2)).representation) :
    letI := T.topology
    ∃ f : ((T.normalizedProductInductionFunctor O.B).obj A).representation.IntertwiningMap
        ((T.normalizedProductInductionFunctor O.C).obj E).representation, f ≠ 0 := by
  let := T.topology
  let := T.generalLinearTopology n
  let := T.generalLinearTopologicalGroup n
  obtain ⟨eG⟩ := O.nonempty_geometricPieceEquiv A π₁ π₂ E₁
  let H := fun j : Fin 2 => GeneralLinear (O.C.size j) F.Carrier
  let g := tprodMap (Langlands.Classification.SegmentSocleJacquetReduction.compMap (Pi.evalMonoidHom H 0) f₀)
    (Langlands.Classification.SegmentSocleJacquetReduction.compMap (Pi.evalMonoidHom H 1) f₁)
  let eE := externalTwoEquiv (H := H) (fun j => (E j).representation)
  let c : (T.normalizedJacquet O.C
      ((T.normalizedProductInductionFunctor O.B).obj A).representation).IntertwiningMap
      (O.C.blockTensor (fun j => (E j).representation)) :=
    eE.symm.toIntertwiningMap.comp (g.comp (eG.toIntertwiningMap.comp
      (η.app (FiniteTensor.externalSmoothObject A)).hom))
  have hc : Function.Surjective c :=
    comp_surjective _ _ (equiv_surjective eE.symm)
      (comp_surjective _ _
        (tprodMap_surjective _ _ (compMap_surjective _ _ hf₀) (compMap_surjective _ _ hf₁))
        (comp_surjective _ _ (equiv_surjective eG) hη))
  have := nontrivial_of_isIrreducible hE₀
  have := nontrivial_of_isIrreducible hE₁
  have hc0 : c ≠ 0 := ne_zero_of_surjective_of_nontrivial eE.toLinearEquiv.toEquiv.nontrivial c hc
  exact Langlands.AllFieldBZ.CuspidalSupport.exists_ne_zero_to_normalizedParabolicInduced
    T O.C _ ((T.normalizedProductInductionFunctor O.B).obj A).isSmooth _ c hc0

end OverlapConfig

end Langlands.AllFieldBZ.Classification.QuotientHom
