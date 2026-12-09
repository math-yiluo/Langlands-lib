import Langlands.GroupScheme.SemisimpleUnitsSplitRankStatement
import Langlands.GroupScheme.AffinePointIso
import Langlands.GroupScheme.FiniteAlgebraIdempotentSplitTorus
import Langlands.GroupScheme.Quaternionic.AntihermitianSplitRankUpper
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.FiniteAlgebraWeightIdempotents
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.DirectSum.Idempotents

/-! # Split rank of the unit group of a semisimple algebra -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme

open FiniteAlgebraUnits FiniteAlgebraTorusWeights SplitTorusRepresentationWeights

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem card_le_length_of_orthogonal {A I : Type*} [Ring A] [Fintype I]
    {e : I → A} (he : OrthogonalIdempotents e) (hne : ∀ i, e i ≠ 0) :
    (Fintype.card I : ℕ∞) ≤ Module.length A A := by
  classical
  let L (i : I) : Ideal A := LinearMap.range (LinearMap.mulRight A (e i))
  let total : (∀ i, L i) →ₗ[A] A :=
    ∑ i, (L i).subtype.comp (LinearMap.proj i)
  have recover (x : ∀ i, L i) (j : I) : total x * e j = (x j : A) := by
    simp only [total, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply]
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · obtain ⟨a, ha⟩ := (x j).property
      change a * e j = (x j : A) at ha
      rw [← ha, mul_assoc, (he.idem j).eq]
    · intro i _ hij
      obtain ⟨a, ha⟩ := (x i).property
      change a * e i = (x i : A) at ha
      rw [← ha, mul_assoc, he.ortho hij, mul_zero]
    · simp
  have injective_total : Function.Injective total := by
    intro x y h
    funext j
    apply Subtype.ext
    rw [← recover x j, ← recover y j, h]
  have positive_length (i : I) : 1 ≤ Module.length A (L i) := by
    let z : L i := ⟨e i, ⟨1, one_mul _⟩⟩
    have : Nontrivial (L i) := ⟨⟨z, 0, fun h => hne i (congrArg Subtype.val h)⟩⟩
    exact Order.one_le_iff_pos.mpr Module.length_pos
  calc
    (Fintype.card I : ℕ∞) = ∑ _i : I, (1 : ℕ∞) := by simp
    _ ≤ ∑ i : I, Module.length A (L i) :=
      Finset.sum_le_sum fun i _ => positive_length i
    _ = Module.length A (∀ i, L i) := (Module.length_pi_of_fintype A _).symm
    _ ≤ Module.length A A := Module.length_le_of_injective total injective_total

section SameUniverse

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {d : ℕ} (b : Module.Basis (Fin d) k A)

private theorem splitRank_units_le_length : splitRank (groupScheme b) ≤ Module.length A A := by
  refine iSup_le fun I => iSup_le fun hI => iSup_le fun i => iSup_le fun hi => ?_
  classical
  let : Fintype I := Fintype.ofFinite I
  let S := weightSupport (rightRegularRepresentation b) I i
  let e (m : S) : A := weightElement i m.val
  have orthogonal : OrthogonalIdempotents e :=
    OrthogonalIdempotents.iff_mul_eq.mpr fun m n => by
      change weightElement i m.val * weightElement i n.val =
        if m = n then weightElement i m.val else 0
      rw [weightElement_mul]
      by_cases h : m = n
      · subst n
        simp
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Subtype.ext h'))]
  have nonzero (m : S) : e m ≠ 0 := weightElement_ne_zero i m.property
  have : IsClosedImmersion i.hom.hom.left := hi
  have lattice := AntihermitianSplitRank.card_le_card_of_closure_eq_top S
    (closure_weightSupport i (by infer_instance))
  rw [Nat.card_eq_fintype_card]
  calc
    (Fintype.card I : ℕ∞) ≤ (S.card : ℕ∞) := by exact_mod_cast lattice
    _ = (Fintype.card S : ℕ∞) := by rw [Fintype.card_coe]
    _ ≤ Module.length A A := card_le_length_of_orthogonal orthogonal nonzero

private theorem length_le_splitRank_units [IsSemisimpleRing A] :
    Module.length A A ≤ splitRank (groupScheme b) := by
  classical
  obtain ⟨s, independent, spanning, simple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A A
  let L (j : s) : Ideal A := j.val
  have simpleL (j : s) : IsSimpleModule A (L j) := simple j.val j.property
  have independentL : iSupIndep L := (sSupIndep_iff s).mp independent
  have spanningL : ⨆ j, L j = ⊤ := (sSup_eq_iSup' s).symm.trans spanning
  have : Finite s := WellFoundedGT.finite_of_iSupIndep independentL fun j =>
    ((L j).nontrivial_iff_ne_bot).mp <| IsSimpleModule.nontrivial A (L j)
  let : Fintype s := Fintype.ofFinite s
  have internal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top independentL spanningL
  let : DirectSum.Decomposition L := internal.chooseDecomposition
  have e_nonzero (j : s) : DirectSum.idempotent L j ≠ 0 := by
    have : Nontrivial (L j) := IsSimpleModule.nontrivial A (L j)
    obtain ⟨x, hx⟩ := exists_ne (0 : L j)
    intro h
    apply hx
    apply Subtype.ext
    rw [Submodule.coe_zero]
    have recover := DirectSum.decompose_eq_mul_idempotent L (x : A) j
    rw [DirectSum.decompose_coe, DirectSum.of_eq_same, h, mul_zero] at recover
    exact recover
  have length_eq_card : Module.length A A = (Fintype.card s : ℕ∞) := by
    rw [((DirectSum.decomposeLinearEquiv L).trans (DFinsupp.linearEquivFunOnFintype)).length_eq,
      Module.length_pi_of_fintype A]
    simp
  let complete := DirectSum.completeOrthogonalIdempotents_idempotent L
  rw [length_eq_card, ← Nat.card_eq_fintype_card]
  exact card_le_splitRank s (idempotentSplitTorusHom complete b)
    (isClosedSubgroup_idempotentSplitTorusHom complete b e_nonzero)

end SameUniverse

/-- The unit group of a finite-dimensional semisimple algebra has split rank equal to
the length of its left regular module. -/
theorem semisimpleUnitsSplitRank : SemisimpleUnitsSplitRankStatement.{u, v} := by
  intro k _ _ A _ _ _ _ G _ e he
  let : Small.{u} A := Module.Finite.small k A
  let B := Shrink.{u} A
  let a : A ≃ₐ[k] B := (Shrink.algEquiv k A).symm
  let : FiniteDimensional k B := Module.Finite.equiv a.toLinearEquiv
  have : IsSemisimpleRing B := a.toRingEquiv.isSemisimpleRing
  let b := Module.finBasis k B
  let comparison (R : CommAlgCat.{u} (CommRingCat.of k)) :
      G.affinePoints R ≃* (groupScheme b).affinePoints R :=
    (e R).trans ((Units.mapEquiv
      (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) a).toMulEquiv).trans
      (affinePointsEquiv b R).symm)
  have comparison_natural {R R' : CommAlgCat.{u} (CommRingCat.of k)}
      (f : R ⟶ R') (z : G.affinePoints R) :
      comparison R' (G.affinePointMap f z) =
        (groupScheme b).affinePointMap f (comparison R z) := by
    apply (affinePointsEquiv b R').injective
    simp only [comparison, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    rw [he, GroupScheme.affinePointMap_apply, affinePointsEquiv_naturality,
      MulEquiv.apply_symm_apply]
    apply Units.ext
    let x := (e R z : R ⊗[k] A)
    change
      (Algebra.TensorProduct.map (AlgHom.id k R') a)
        ((Algebra.TensorProduct.map f.hom (AlgHom.id k A)) x) =
      (Algebra.TensorProduct.map f.hom (AlgHom.id k B))
        ((Algebra.TensorProduct.map (AlgHom.id k R) a) x)
    simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      AlgHom.id_comp, AlgHom.comp_id]
  have length_eq : Module.length B B = Module.length A A := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length]
    have := RingHomInvPair.of_ringEquiv a.symm.toRingEquiv
    have := this.symm
    exact Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComap a.symm.toRingEquiv.toSemilinearEquiv)
  rw [splitRank_eq_of_iso (isoOfAffinePoints comparison comparison_natural), ← length_eq]
  exact le_antisymm (splitRank_units_le_length b) (length_le_splitRank_units b)

end Langlands.GroupScheme
