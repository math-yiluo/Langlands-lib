import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.MatrixRepresentation.TorusCharacterDiagonalization
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.Rational.TorusFormalCharacter

/-! # Continuity of a pinned dual torus in matrix coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.MatrixRepresentation

set_option maxHeartbeats 800000 in
/-- Read a diagonal restriction on rational points using character evaluation. -/
theorem HasTorusCharacterDiagonal.rationalPoint
    {k : Type*} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {n : Type} [Fintype n] [DecidableEq n] {ρ : MatrixRepresentation G n}
    {i : S.toGrp ⟶ G} {χ : n → rationalCharacters S.toGrp}
    (h : ρ.HasTorusCharacterDiagonal i χ) (s : rationalPoints S.toGrp) :
    (ρ.rationalMatrix (rationalPoints.map i s) : Matrix n n k) =
      Matrix.diagonal (fun a => characterValues s
        (.ofAdd (rationalCharacters.equivCharacterLattice S (χ a)))) := by
  change (ρ.rationalMatrix (s ≫ i.hom.hom) : Matrix n n k) = _
  rw [rationalMatrix_eq_affineMatrix, rationalAffinePoint_comp, h _ (rationalAffinePoint s)]
  refine congrArg Matrix.diagonal ?_
  funext a
  rw [affineUnitsEquiv_rationalAffinePoint, characterValues_apply, AddEquiv.symm_apply_apply]

end Langlands.GroupScheme.MatrixRepresentation

namespace Langlands.Endoscopy.Cover.PinnedDualGroup

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- In a fixed basis, a dual torus acts by evaluations at the weights transported
to the cocharacter lattice of the original torus. -/
theorem exists_diagonal_torusEmbedding
    {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
    {P : SplitPairing F K T I} {b : P.Base} {W : Type w} [Group W] {L : MatrixLGroup W}
    (D : PinnedDualGroup P b L) :
    ∃ (Q : ComplexGL L.n) (χ : Fin L.n → characterLattice D.pinning.torus),
      ∀ t, (Q * D.torusEmbedding t * Q⁻¹).val =
        Matrix.diagonal (fun a => (t (.ofAdd (D.datum.weightMap (χ a))) : ℂ)) := by
  obtain ⟨g, ψ, h⟩ := D.rep.exists_hasTorusCharacterDiagonal
    D.pinning.inclusion D.pinning.isSplitTorus
  let Q := (MatrixRepresentation.standard (Fin L.n) (CommRingCat.of ℂ)).rationalMatrix g
  refine ⟨Q, fun a => rationalCharacters.equivCharacterLattice _ (ψ a), fun t => ?_⟩
  have hd := h.rationalPoint (D.torusPoint t)
  rw [MatrixRepresentation.conjugate_rationalMatrix] at hd
  simp only [D.characterValues_torusPoint] at hd
  exact hd

/-- The topology of pointwise evaluation makes the pinned embedding continuous. -/
theorem continuity : ContinuityStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ L D
  obtain ⟨Q, χ, hQ⟩ := D.exists_diagonal_torusEmbedding
  let σ := torusAction F K T
  let j := D.torusEmbedding.comp (AnalyticDual.character σ).toMonoidHom
  let d : AnalyticDual σ →* ComplexGL L.n := (MulAut.conj Q).toMonoidHom.comp j
  have hval : Continuous (fun t => (d t).val) := by
    have he : (fun t => (d t).val) = fun t : AnalyticDual σ =>
        Matrix.diagonal (fun a => (AnalyticDual.coordinates σ t (D.datum.weightMap (χ a)) : ℂ)) :=
      funext fun t => hQ (AnalyticDual.character σ t)
    rw [he]
    apply Continuous.matrix_diagonal
    refine continuous_pi fun a => Units.continuous_val.comp ?_
    exact (continuous_apply _).comp (show Continuous (AnalyticDual.coordinates σ) from
      continuous_induced_dom)
  have hd : Continuous d := by
    refine Units.continuous_iff.mpr ⟨hval, ?_⟩
    simp only [← map_inv]
    exact hval.comp continuous_inv
  change Continuous j
  have he : (fun t => Q⁻¹ * d t * Q) = j := by
    funext t
    change Q⁻¹ * (Q * j t * Q⁻¹) * Q = j t
    group
  rw [← he]
  exact (continuous_const.mul hd).mul continuous_const

end Langlands.Endoscopy.Cover.PinnedDualGroup
