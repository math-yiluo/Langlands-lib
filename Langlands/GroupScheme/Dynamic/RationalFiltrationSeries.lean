import Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration
import Langlands.GroupScheme.Rational.WeightSupportCongruence
import Langlands.GroupScheme.Rational.SemigroupCommutatorProof
import Langlands.GroupTheory.TwistedFixedFiltration

/-! # The rational filtration of a dynamic unipotent subgroup as a central series -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Dynamic.GradedCoordinates

open Corepresented RelativeRoot

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

/-- For a smooth affine group over a field and a cocharacter `χ`, the rational filtration of
the rational points of the dynamic unipotent subgroup of `χ` is a central series whose layers
are identified with finite coordinate spaces over the field. -/
theorem exists_centralSeriesCoordinates (hG : Smooth G.X.hom) :
    ∃ (m : ℕ → ℕ) (𝓕 : CentralSeriesCoordinates (rationalFiltration G χ 0)
      (fun j => Fin (m j) → k)),
      ∀ j, 𝓕.step j = (rationalFiltration G χ j).subgroupOf (rationalFiltration G χ 0) := by
  have : Smooth G.X.hom := hG
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := isAffineHom_affineCoordinates G
  have := AffineCoordinates.formallySmooth_algebra G hG
  have := AffineCoordinates.finiteType_algebra G hG
  obtain ⟨n, dd, x, hd, -, hx, hbij⟩ := exists_aeval_bijective_cyclicTail
    (AffineCoordinates.corepresentation G) (cocharModelAction G χ) (idExponent_ne_zero (k := k)) 1
  have hN : ∀ i, dd i ≤ Finset.univ.sup dd := fun i => Finset.le_sup (Finset.mem_univ i)
  let nr : ℕ → ℕ := fun r => Fintype.card {i // dd i = r + 1}
  let eqv : ∀ r, {i // dd i = r + 1} ≃ Fin (nr r) := fun r => Fintype.equivFin _
  let v : ∀ r, (Fin (nr r) → k) → Fin n → k := fun r w i =>
    if h : dd i = r + 1 then w (eqv r ⟨i, h⟩) else 0
  refine ⟨nr, {
    step := fun j => (rationalFiltration G χ j).subgroupOf (rationalFiltration G χ 0)
    step_succ_le := fun j p hp => Subgroup.mem_subgroupOf.2
      (rationalFiltration_succ_le G χ j (Subgroup.mem_subgroupOf.1 hp))
    length := Finset.univ.sup dd
    step_length := by
      rw [rationalFiltration_eq_bot G χ hd hx hbij hN, Subgroup.bot_subgroupOf]
    commutator_mem := fun j p q hq => by
      rw [Subgroup.mem_subgroupOf]
      have h := weightFiltration_commutator_mem semigroupCommutator hG isSplitTorus_gm
        (AutomorphicAction.conjugation χ) (𝟙 _) 1 (j + 1) _ p.1 q.1 p.2
        (Subgroup.mem_subgroupOf.1 hq)
      rw [show 1 + (j + 1) = j + 1 + 1 by omega] at h
      exact h
    coord := fun j p a => ratCoord G χ x p ((eqv j).symm a).1
    coord_mul := fun j p q hp hq => funext fun a =>
      ratCoord_mul G χ hx p q (Subgroup.mem_subgroupOf.1 hp) (Subgroup.mem_subgroupOf.1 hq)
        ((eqv j).symm a).2
    coord_eq_zero_iff := fun j p hp => by
      have h0 := (mem_rationalFiltration_iff_ratCoord G χ hd hx hbij (r := j) p).1
        (Subgroup.mem_subgroupOf.1 hp)
      rw [Subgroup.mem_subgroupOf,
        mem_rationalFiltration_iff_ratCoord G χ hd hx hbij (r := j + 1) p]
      constructor
      · intro hq i hi
        by_cases hir : dd i = j + 1
        · have h := congrFun hq (eqv j ⟨i, hir⟩)
          simpa using h
        · exact h0 i (by omega)
      · intro h
        funext a
        exact h _ (by have := ((eqv j).symm a).2; omega)
    exists_coord_eq := fun j w => by
      refine ⟨⟨ratPoint G χ x hbij (v j w), ratPoint_mem G χ hbij (v j w)⟩, ?_, ?_⟩
      · rw [Subgroup.mem_subgroupOf]
        refine (mem_rationalFiltration_iff_ratCoord G χ hd hx hbij (r := j) _).2 fun i hi => ?_
        rw [ratCoord_ratPoint]
        simp only [v, show ¬ dd i = j + 1 by omega, ↓reduceDIte]
      · funext a
        rw [ratCoord_ratPoint]
        simp only [v, ((eqv j).symm a).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.apply_symm_apply] }, fun j => rfl⟩

end Langlands.GroupScheme.Dynamic.GradedCoordinates
