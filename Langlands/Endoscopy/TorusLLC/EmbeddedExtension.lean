import Langlands.Endoscopy.TorusLLC.EmbeddingCoordinates
import Langlands.Endoscopy.TorusLLC.Family

/-! # Induced normalization for a finite extension with a chosen embedding -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality MW
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
  {W : Type} [Group W] [TopologicalSpace W] {ρ : W →ₜ* Gal(AlgebraicClosure F/F)}
  (j : K →ₐ[F] AlgebraicClosure F)

local notation "baseRing" => CommRingCat.of F
local notation "Ω" => AlgebraicClosure F
local notation "TK" => WeilGm.commGroupScheme baseRing K

private local instance : FiniteDimensional F j.fieldRange :=
  Module.Finite.of_surjective j.equivFieldRange.toLinearEquiv.toLinearMap j.equivFieldRange.surjective

/-- The reciprocity value in the given extension, using its embedding to specify the subgroup. -/
def extensionReciprocity (r : Reciprocity ρ) : weilSubgroup ρ j.fieldRange →* Kˣ :=
  (Units.mapEquiv j.equivFieldRange.symm.toMulEquiv).toMonoidHom.comp (r j.fieldRange)

variable [TopologicalSpace F] [CharZero F] [IsTopologicalGroup W] {r : Reciprocity ρ}

omit [FiniteDimensional F K] [TopologicalSpace F] [CharZero F] in
private theorem range_identity : j.comp j.equivFieldRange.symm.toAlgHom = j.fieldRange.val := by
  ext x
  exact congrArg Subtype.val (j.equivFieldRange.apply_symm_apply x)

namespace NormalizedFamily

variable (D : NormalizedFamily ρ r)

/-- Restrict to the stabilizer of `j` and evaluate at the embedding coordinate `j`. -/
theorem induced_extension (z : ordinaryCocycles (torusAction F Ω TK) ρ)
    (w : weilSubgroup ρ j.fieldRange) :
    D.correspondence TK (WeilGm.isTorus_of_finite_separable F K) z
      ((extensionPointsEquiv F K).symm (extensionReciprocity j r w)) =
        AnalyticDual.character _ (z.val w) (Multiplicative.ofAdd (embeddingCocharacter j)) := by
  let e := j.equivFieldRange.symm
  let f := (WeilGm.commCongrIso (A := baseRing) e).hom
  let hE := inducedTorus_isTorus j.fieldRange
  let hK := WeilGm.isTorus_of_finite_separable F K
  let x := (inducedPointsEquiv j.fieldRange).symm (r j.fieldRange w)
  have hx : (extensionPointsEquiv F K).symm (extensionReciprocity j r w) = pointsHom f x := by
    apply (extensionPointsEquiv F K).injective
    rw [MulEquiv.apply_symm_apply, extensionPointsEquiv_congr]
    exact congrArg (Units.mapEquiv e.toMulEquiv) ((inducedPointsEquiv j.fieldRange).apply_symm_apply _).symm
  have hν : torusLatticeHom F Ω f (identityCocharacter j.fieldRange) = embeddingCocharacter j := by
    have h := embeddingCocharacter_congr j.equivFieldRange.symm j
    rw [range_identity] at h
    exact h
  obtain ⟨a, ha⟩ := (cocharacterCocycleEquiv ρ TK hK).surjective z
  let b := pullParameter ρ hE.isConnectedReductive_of_fieldSplitting
    hK.isConnectedReductive_of_fieldSplitting (CommGroupScheme.groupHom f) a
  let z' := cocharacterCocycle ρ (inducedTorus j.fieldRange) hE b
  have hz (u : W) : z'.val u = Cover.analyticPull (torusLatticeHom F Ω f) (z.val u) := by
    rw [← ha]
    exact cocharacterCocycle_pullParameter ρ hE hK (CommGroupScheme.groupHom f) a u
  rw [hx, ← D.natural _ hE _ hK f z z' hz, D.induced j.fieldRange z' w, hz]
  rw [← hν]
  rfl

/-- The same normalization for the fundamental group coordinates of the actual Weil restriction. -/
theorem law_induced_extension (a : CentralParameters ρ
      (WeilGm.isTorus_of_finite_separable F K).isConnectedReductive_of_fieldSplitting)
    (w : weilSubgroup ρ j.fieldRange) :
    D.law.assign TK (WeilGm.isTorus_of_finite_separable F K) a
      ((rationalPointsMulEquiv TK).symm
        ((extensionPointsEquiv F K).symm (extensionReciprocity j r w))) =
      AnalyticDual.character _ (a.val w) (Multiplicative.ofAdd
        (torusToFundamental F Ω TK (WeilGm.isTorus_of_finite_separable F K)
          (embeddingCocharacter j))) := by
  rw [D.law_assign, MulEquiv.apply_symm_apply, D.induced_extension j]
  rfl

end NormalizedFamily

end Langlands.Endoscopy.TorusLLC
