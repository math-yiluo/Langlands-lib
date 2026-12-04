import Langlands.AllFieldBZ.Representation.Classification.LinkedSegmentOverlapInduction
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductDerivativeQuotientSupport
import Langlands.AllFieldBZ.Representation.Classification.SegmentEdgeFactorHypotheses
import Langlands.Representation.Parabolic.LocalFieldRefinedJacquetTensorProof
import Langlands.Representation.Classification.LinkedSegmentOverlapPiece
import Langlands.AllField.Representation.Geometric.GeometricLemmaStatement

/-! The actual identity piece of the reverse product for overlapping segments. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AllFieldBZ.Classification.QuotientHom

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory LocalFieldPackage.TopologicalData
open Langlands.Classification.QuotientHom (oneBlock_leviEmbedding externalTwoEquiv
  tripleTensor equivOfApplyEq)
open scoped TensorProduct

universe uF uV uW

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData} {n : ℕ}

namespace OverlapConfig

variable (O : OverlapConfig.{uF, uV} T n)

/-- The two split factors act on the two Levi coordinates in increasing order. -/
abbrev splitTensorAction {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear O.init.degree F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear O.term.degree F.Carrier) V₂) :=
  let B := O.Δ'.splitShape O.q O.hq O.hqm
  let H := fun j : Fin 2 => GeneralLinear (B.size j) F.Carrier
  Representation.tprod (π₁.comp (Pi.evalMonoidHom H (0 : Fin 2)))
    (π₂.comp (Pi.evalMonoidHom H (1 : Fin 2)))

/-- The two factors of the split Jacquet module in the form used by the identity piece. -/
abbrev SplitJacquetEquiv {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ : Representation ℂ (GeneralLinear O.Δ'.degree F.Carrier) V)
    (π₁ : Representation ℂ (GeneralLinear O.init.degree F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear O.term.degree F.Carrier) V₂) :=
  (T.normalizedJacquet (O.Δ'.splitShape O.q O.hq O.hqm) ρ).Equiv (O.splitTensorAction π₁ π₂)

set_option maxHeartbeats 700000 in
/-- The Jacquet side of the identity piece: given the two-block Jacquet module of
`A₁` along the split of `Δ'`, the refined Jacquet module of `A₀ ⊗ A₁` is the triple
tensor `A₀ ⊗ π₁ ⊗ π₂` pulled back to the source refined Levi. -/
def jacquetPieceEquiv (A : ∀ i, Rep.{uW} ℂ (GeneralLinear (O.B.size i) F.Carrier))
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear O.init.degree F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear O.term.degree F.Carrier) V₂)
    (E₁ : O.SplitJacquetEquiv (A ⟨1, Nat.one_lt_two⟩).ρ π₁ π₂) :
    (T.normalizedRefinedJacquet O.B O.S (FiniteTensor.external fun i => (A i).ρ)).Equiv
      ((tripleTensor (A ⟨0, Nat.zero_lt_two⟩).ρ π₁ π₂).comp O.φB) := by
  let i0 : Fin O.B.length := ⟨0, Nat.zero_lt_two⟩
  let i1 : Fin O.B.length := ⟨1, Nat.one_lt_two⟩
  let ψ : refinedLevi F.Carrier O.B O.S →* ∀ i, (O.S i).Levi F.Carrier :=
    (refinedLeviEquiv F.Carrier O.B O.S).symm.toMonoidHom
  let X : ∀ i, Representation ℂ ((O.S i).Levi F.Carrier) _ :=
    fun i => T.normalizedJacquet (O.S i) (A i).ρ
  let B' := O.Δ'.splitShape O.q O.hq O.hqm
  have hB' : O.S i1 = B' := rfl
  let atShape (D : BlockShape O.Δ'.degree) (h : D = B') :
      Σ τ : Representation ℂ (D.Levi F.Carrier) (V₁ ⊗[ℂ] V₂),
        {e : (T.normalizedJacquet D (A i1).ρ).Equiv τ // HEq τ (O.splitTensorAction π₁ π₂)} := by
    subst D
    exact ⟨O.splitTensorAction π₁ π₂, E₁, HEq.rfl⟩
  let split := atShape (O.S i1) hB'
  have hτ : split.1 = O.splitTensorAction π₁ π₂ := eq_of_heq split.2.property
  let E₁' : (X i1).Equiv (O.splitTensorAction π₁ π₂) := by
    exact hτ ▸ split.2.val
  have hS0 : (O.S i0).length = 1 := rfl
  let E₀ : (T.normalizedJacquet (O.S i0) (A i0).ρ).Equiv
      ((A i0).ρ.comp ((O.S i0).leviEmbedding F.Carrier)) :=
    (SegmentEdge.singleBlockNormalizedJacquetEquiv T (O.S i0) hS0 (A i0).ρ).symm
  let e₁ := (RefinedJacquetTensor.localFieldRefinedJacquetTensor F.Carrier T n O.B O.S A).some.val
  let e₂ : (FiniteTensor.external X).Equiv
      (Representation.tprod ((X i0).comp (Pi.evalMonoidHom (fun i => (O.S i).Levi F.Carrier) i0))
        ((X i1).comp (Pi.evalMonoidHom (fun i => (O.S i).Levi F.Carrier) i1))) :=
    externalTwoEquiv (H := fun i : Fin 2 => (O.S i).Levi F.Carrier) X
  let e₃ := FiniteTensorFiltration.tprodCongr
    (FiniteTensorFiltration.compCongr E₀ (Pi.evalMonoidHom (fun i => (O.S i).Levi F.Carrier) i0))
    (FiniteTensorFiltration.compCongr E₁' (Pi.evalMonoidHom (fun i => (O.S i).Levi F.Carrier) i1))
  refine ((e₁.trans (FiniteTensorFiltration.compCongr e₂ ψ)).trans
    (FiniteTensorFiltration.compCongr e₃ ψ)).trans (equivOfApplyEq _ _ fun x => ?_)
  have h0 : (O.S i0).leviEmbedding F.Carrier ((refinedLeviEquiv F.Carrier O.B O.S).symm x i0) =
      (refinedLeviEquiv F.Carrier O.B O.S).symm x i0 ⟨0, Nat.one_pos⟩ :=
    oneBlock_leviEmbedding O.Δ.degree O.Δ.degree_pos
      ((refinedLeviEquiv F.Carrier O.B O.S).symm x i0)
  change TensorProduct.map ((A i0).ρ
      ((O.S i0).leviEmbedding F.Carrier ((refinedLeviEquiv F.Carrier O.B O.S).symm x i0))) _ =
    TensorProduct.map ((A i0).ρ
      ((refinedLeviEquiv F.Carrier O.B O.S).symm x i0 ⟨0, Nat.one_pos⟩)) _
  rw [h0]
  rfl

set_option maxHeartbeats 1000000 in
/-- The inner part of the identity geometric piece of `A₀ ⊗ A₁`, given the
two-block Jacquet module of `A₁` along the split of `Δ'`: after the refined Jacquet
module and the intersection transport, it is the triple tensor `A₀ ⊗ π₁ ⊗ π₂`
pulled back along `φC`. -/
theorem nonempty_transportedJacquetEquiv
    (A : letI := T.topology; ∀ i, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (O.B.size i) F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.term.degree F.Carrier))
    (E₁ : letI := T.topology
      O.SplitJacquetEquiv (A ⟨1, Nat.one_lt_two⟩).representation
        π₁.representation π₂.representation) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    Nonempty (Representation.Equiv
      ((subgroupEqualityFunctor _ _ O.hR.2.1).obj
        ((intersectionTransportFunctor F.Carrier O.B O.C 1).obj
          ((subgroupEqualityFunctor _ _ O.hS.2.1.symm).obj
            ((T.normalizedRefinedJacquetFunctor O.B O.S).obj
              (FiniteTensor.externalSmoothObject A))))).representation
      ((tripleTensor (A ⟨0, Nat.zero_lt_two⟩).representation π₁.representation
        π₂.representation).comp O.φC)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let τ := tripleTensor (A ⟨0, Nat.zero_lt_two⟩).representation π₁.representation
    π₂.representation
  let X := FiniteTensor.externalSmoothObject A
  let eJ : Representation.Equiv ((T.normalizedRefinedJacquetFunctor O.B O.S).obj X).representation
      (τ.comp O.φB) :=
    O.jacquetPieceEquiv (fun i => (A i).obj) π₁.representation π₂.representation E₁
  exact ⟨O.transportedPieceEquiv X τ eJ⟩

set_option maxHeartbeats 1000000 in
/-- The identity geometric piece of `A₀ ⊗ A₁` is the normalized refined induction of
the target factors `(A₀ ⊗ π₁, π₂)`. -/
theorem nonempty_geometricPiece_refinedEquiv
    (A : letI := T.topology; ∀ i, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (O.B.size i) F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.term.degree F.Carrier))
    (E₁ : letI := T.topology
      O.SplitJacquetEquiv (A ⟨1, Nat.one_lt_two⟩).representation
        π₁.representation π₂.representation) :
    letI := T.topology
    Nonempty (Representation.Equiv
      ((Langlands.AllField.Geometric.geometricPieceFunctor T O.B O.C 1 O.S O.R O.hS.2.1 O.hR.2.1).obj
        (FiniteTensor.externalSmoothObject A)).ρ
      (Langlands.AllFieldBZ.Parabolic.RefinedInductionTensor.refinedRepresentation F T O.C O.R
        (O.targetFactors (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let Q' := (subgroupEqualityFunctor _ _ O.hR.2.1).obj
    ((intersectionTransportFunctor F.Carrier O.B O.C 1).obj
      ((subgroupEqualityFunctor _ _ O.hS.2.1.symm).obj
        ((T.normalizedRefinedJacquetFunctor O.B O.S).obj
          (FiniteTensor.externalSmoothObject A))))
  obtain ⟨eQ⟩ := O.nonempty_transportedJacquetEquiv A π₁ π₂ E₁
  let e₁ : Representation.Equiv (T.normalizedRefinedInduced O.C O.R Q'.representation)
      (Langlands.AllFieldBZ.Parabolic.RefinedInductionTensor.refinedRepresentation F T O.C O.R
        (O.targetFactors (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂)) :=
    CuspidalProductDerivativeQuotientSupport.normalizedRefinedInducedCongr T O.C O.R
      (eQ.trans (O.inducingEquiv (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂).symm)
  exact ⟨(e₁ : _)⟩

set_option maxHeartbeats 1000000 in
/-- The identity geometric piece of `A₀ ⊗ A₁`, given the two-block Jacquet module
of `A₁` along the split of `Δ'`: the induced union block from `(A₀, π₁)` tensored
with `π₂`. -/
theorem nonempty_geometricPieceEquiv
    (A : letI := T.topology; ∀ i, SmoothRep.{0, uF, uW} ℂ (GeneralLinear (O.B.size i) F.Carrier))
    (π₁ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.init.degree F.Carrier))
    (π₂ : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear O.term.degree F.Carrier))
    (E₁ : letI := T.topology
      O.SplitJacquetEquiv (A ⟨1, Nat.one_lt_two⟩).representation
        π₁.representation π₂.representation) :
    letI := T.topology
    Nonempty (Representation.Equiv
      ((Langlands.AllField.Geometric.geometricPieceFunctor T O.B O.C 1 O.S O.R O.hS.2.1 O.hR.2.1).obj
        (FiniteTensor.externalSmoothObject A)).ρ
      (Representation.tprod
        ((Langlands.AllFieldBZ.Parabolic.RefinedInductionTensor.blockRepresentations F T O.C O.R
          (O.targetFactors (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂) (0 : Fin 2)).comp
          (Pi.evalMonoidHom (fun j : Fin 2 => GeneralLinear (O.C.size j) F.Carrier) 0))
        (π₂.representation.comp
          (Pi.evalMonoidHom (fun j : Fin 2 => GeneralLinear (O.C.size j) F.Carrier) 1)))) := by
  let := T.topology
  obtain ⟨e₁⟩ := O.nonempty_geometricPiece_refinedEquiv A π₁ π₂ E₁
  obtain ⟨e₃⟩ := O.nonempty_inducedPieceEquiv (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂
  exact ⟨(e₁.trans (Langlands.AllFieldBZ.Parabolic.refinedInductionTensor.{uF, uW} F T n O.C O.R
    (O.targetFactors (A ⟨0, Nat.zero_lt_two⟩) π₁ π₂)).some.val).trans e₃⟩

end OverlapConfig

end Langlands.AllFieldBZ.Classification.QuotientHom
