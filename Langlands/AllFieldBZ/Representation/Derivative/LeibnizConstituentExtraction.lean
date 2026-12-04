import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeLeibnizFiltrationProof
import Langlands.AllFieldBZ.Representation.Induction.BinaryProductConstituents
import Langlands.Representation.Derivative.ProductDerivativesFiniteLength
import Langlands.Representation.Filtration.ActualGradedExtraction
import Langlands.Representation.Filtration.SubquotientAlgebraProof

/-! Actual irreducible subquotients of the derivative Leibniz pieces. -/

noncomputable section

open CategoryTheory

namespace Langlands.AllFieldBZ.Derivative

universe uF uV

open Langlands.Derivative
  (LeibnizIndex leibnizIndices_left_le leibnizIndices_right_le leibnizIndices_rank)
open Langlands.Derivative.ProductDerivativesFiniteLength
  (isFiniteLength_of_equiv isFiniteLength_of_filtration)
open Langlands.AllFieldBZ.Classification (binaryProductExactLength)

variable {F : LocalFieldPackage.{uF}}
  (T : F.TopologicalData)
  (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)

/-- The actual smooth functor underlying the published Leibniz piece, retaining
both factor derivatives, the binary product, and its prescribed rank cast. -/
def leibnizSmoothPiece (a b d : ℕ) (x : LeibnizIndex a b d) :
    letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier) ×
        SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier) ⥤
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((a + b) - d) F.Carrier) := by
  letI := T.topology
  exact (generalLinearDerivative T ψ a x.val.1 (leibnizIndices_left_le x.property)).prod
      (generalLinearDerivative T ψ b x.val.2 (leibnizIndices_right_le x.property)) ⋙
    T.binaryNormalizedProductFunctor (a - x.val.1) (b - x.val.2) ⋙
    generalLinearRankCast T (leibnizIndices_rank x.property)

@[simp]
theorem leibnizSmoothPiece_toRep (a b d : ℕ) (x : LeibnizIndex a b d) :
    letI := T.topology
    leibnizSmoothPiece.{uF, uV} T ψ a b d x ⋙ SmoothRep.toRep =
      leibnizPiece T ψ a b d x := by
  let _ := T.topology
  rfl

/-- Every irreducible actual subquotient of the derivative of a binary product
occurs in an actual smooth Leibniz piece. No finite-length hypothesis is needed. -/
theorem exists_leibnizSmoothPiece_subquotient
    {a b d : ℕ} (hd : d ≤ a + b)
    (A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier))
    (B : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier))
    (D : letI := T.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((a + b) - d) F.Carrier))
    (hD : letI := T.topology; D.IsIrreducible)
    (hDA : letI := T.topology
      SmoothRep.IsSubquotient D
        ((generalLinearDerivative T ψ (a + b) d hd).obj
          ((T.binaryNormalizedProductFunctor a b).obj (A, B)))) :
    letI := T.topology
    ∃ x : LeibnizIndex a b d,
      SmoothRep.IsSubquotient D ((leibnizSmoothPiece T ψ a b d x).obj (A, B)) := by
  let _ := T.topology
  obtain ⟨e, s, hs⟩ :=
    (generalLinearDerivativeLeibnizFiltration.{uF, uV} F T).filtration T ψ a b d hd
  let t := ObjectRepFiltration.ofSubrepresentations
    (fun i => (s.step i).obj (A, B)) (s.monotone (A, B))
    (s.zero (A, B)) (s.top (A, B))
  obtain ⟨j, hj⟩ := t.exists_smoothGradedObject_subquotient hD hDA
  obtain ⟨ej⟩ := hs j
  have eG : (t.smoothGradedObject j).representation.Equiv
      ((leibnizSmoothPiece T ψ a b d (e.symm j)).obj (A, B)).representation :=
    Representation.equivOfIso (ej.app (A, B))
  exact ⟨e.symm j, hj.of_iso_right (SmoothRep.mkIso eG)⟩

/-- Finite length of both factor derivatives gives finite length of the binary
product derivative, by the actual Leibniz filtration. -/
theorem binaryProductDerivative_hasFiniteLength {a b d : ℕ} (hd : d ≤ a + b) :
    letI := T.topology
    ∀ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
      (B : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier)),
      (∀ j (hj : j ≤ a), ((generalLinearDerivative T ψ a j hj).obj A).HasFiniteLength) →
      (∀ j (hj : j ≤ b), ((generalLinearDerivative T ψ b j hj).obj B).HasFiniteLength) →
      ((generalLinearDerivative T ψ (a + b) d hd).obj
        ((T.binaryNormalizedProductFunctor a b).obj (A, B))).HasFiniteLength := by
  let _ := T.topology
  intro A B hA hB
  obtain ⟨e, f, hf⟩ := (generalLinearDerivativeLeibnizFiltration.{uF,max uF uV} F T).filtration
    T ψ a b d hd
  apply isFiniteLength_of_filtration f (A, B)
  intro i
  obtain ⟨ei⟩ := hf i
  let x := e.symm i
  have hpiece : ((leibnizSmoothPiece T ψ a b d x).obj (A, B)).HasFiniteLength := by
    let U := (generalLinearDerivative T ψ a x.val.1 (leibnizIndices_left_le x.property)).obj A
    let V := (generalLinearDerivative T ψ b x.val.2 (leibnizIndices_right_le x.property)).obj B
    have key {r s t : ℕ} (h : r + s = t)
        (U : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear r F.Carrier))
        (V : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear s F.Carrier))
        (hU : U.HasFiniteLength) (hV : V.HasFiniteLength) :
        ((generalLinearRankCast T h).obj
          ((T.binaryNormalizedProductFunctor r s).obj (U, V))).HasFiniteLength := by
      cases h
      exact (binaryProductExactLength.{uF,uV} T r s).1 U V hU hV
    exact key (leibnizIndices_rank x.property) U V (hA _ _) (hB _ _)
  exact isFiniteLength_of_equiv (Representation.equivOfIso (ei.app (A, B))).symm hpiece

end Langlands.AllFieldBZ.Derivative
