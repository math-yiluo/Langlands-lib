import Langlands.GroupScheme.GeneratedFamily
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Properness of group generation detected by a tangent Lie subalgebra -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem range_le_of_tangent_le {H Q : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [Smooth H.X.hom] [ConnectedSpace H.X.left]
    (a : H ⟶ G) (q : Q ⟶ G) {F : SubgroupFunctor G} (hF : F.IsRepresentedBy q)
    (hq : IsClosedSubgroup q)
    (htan : ∀ x, targetMapLinear a k x ∈ RelativeRoot.tangentSubmodule F) :
    SubgroupFunctor.range a ≤ F := by
  let j := subgroupIntersectionFst a q
  have hj : IsClosedSubgroup j := isClosedSubgroup_subgroupIntersectionFst a hq
  let : IsAffineHom (subgroupIntersection a q).X.hom := hj.isAffineHom
  let : LocallyOfFiniteType (subgroupIntersection a q).X.hom := IsClosedSubgroup.locallyOfFiniteType hj
  apply SubgroupFunctor.range_le_iff_comap_eq_top.mpr
  refine RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top j
    (hF.comap_subgroupIntersectionFst hq a) hj (affineCartierSmooth k _ inferInstance inferInstance) ?_
  rw [Submodule.eq_top_iff']
  exact htan

omit [CharZero k] [LocallyOfFiniteType G.X.hom] in
private theorem exists_stabilizer_tangentSubmodule {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (W : Submodule k (Fin n → k)) :
    ∃ (Q : GroupScheme (Spec (CommRingCat.of k))) (q : Q ⟶ G), IsClosedSubgroup q ∧
      ∀ X : Additive (lieKernel G k),
        X ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range q) ↔
          ∀ v ∈ W, ρ.tangentMatrix k X.toMul *ᵥ v ∈ W := by
  classical
  obtain ⟨b, S, hbW⟩ := MatrixRepresentation.exists_basis_coordinateSubspace W
  let ρ' := ρ.conjugate (MatrixRepresentation.basisCoordinatePoint b)
  let U : GL (Fin n) k := MatrixRepresentation.basisCoordinateGL b
  let e : Fin n → ℤ := fun i => if i ∈ S then 1 else 0
  let P := GeneralLinear.blockParabolic (Fin n) (CommRingCat.of k) e
  let p := GeneralLinear.blockParabolicHom (Fin n) (CommRingCat.of k) e
  let q := subgroupIntersectionFst ρ' p
  have hp := GeneralLinear.isClosedSubgroup_blockParabolicHom (Fin n) (CommRingCat.of k) e
  have hrep := (GeneralLinear.isRepresentedBy_blockParabolic (Fin n) (CommRingCat.of k) e)
    |>.comap_subgroupIntersectionFst hp ρ'
  refine ⟨_, q, isClosedSubgroup_subgroupIntersectionFst ρ' hp, fun X => ?_⟩
  have he (i j : Fin n) : e i < e j ↔ i ∉ S ∧ j ∈ S := by
    simp only [e]
    split_ifs <;> simp_all
  have hU (v : Fin n → k) : U.val *ᵥ v = b.repr v := by
    change b.toMatrix (Pi.basisFun k (Fin n)) *ᵥ v = _
    have h := (Pi.basisFun k (Fin n)).toMatrix_mulVec_repr b v
    rwa [show ((Pi.basisFun k (Fin n)).repr v : Fin n → k) = v from
      funext fun i => by simp] at h
  have hM := (MatrixRepresentation.intertwines_conjugate_basisCoordinatePoint ρ b).tangentMatrix X.toMul
  change U.val * ρ.tangentMatrix k X.toMul = ρ'.tangentMatrix k X.toMul * U.val at hM
  have hcoord (v : Fin n → k) : (b.repr (ρ.tangentMatrix k X.toMul *ᵥ v) : Fin n → k) =
      ρ'.tangentMatrix k X.toMul *ᵥ (b.repr v : Fin n → k) := by
    rw [← hU, ← hU, Matrix.mulVec_mulVec, hM, Matrix.mulVec_mulVec]
  have hentry : X ∈ RelativeRoot.tangentSubmodule (P.comap ρ') ↔
      ∀ i j, i ∉ S → j ∈ S → ρ'.tangentMatrix k X.toMul i j = 0 := by
    rw [RelativeRoot.mem_tangentSubmodule, MatrixRepresentation.mem_comap_blockParabolic_affine,
      MatrixRepresentation.affineMatrix_eq_matrixUnit]
    constructor
    · intro h i j hi hj
      have hij := (he i j).2 ⟨hi, hj⟩
      have hne : i ≠ j := fun h => (lt_irrefl (e i)) (h ▸ hij)
      have h' := h i j hij
      change (1 + GeneralLinear.DualNumber.epsilonMatrix (ρ'.tangentMatrix k X.toMul)) i j = 0 at h'
      rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
        GeneralLinear.DualNumber.epsilonMatrix_apply] at h'
      exact congrArg TrivSqZeroExt.snd h'
    · intro h i j hij
      have hne : i ≠ j := fun h => (lt_irrefl (e i)) (h ▸ hij)
      change (1 + GeneralLinear.DualNumber.epsilonMatrix (ρ'.tangentMatrix k X.toMul)) i j = 0
      rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
        GeneralLinear.DualNumber.epsilonMatrix_apply, h i j ((he i j).1 hij).1 ((he i j).1 hij).2,
        TrivSqZeroExt.inr_zero]
  rw [hrep.2, hentry]
  constructor
  · intro h v hv
    rw [hbW] at hv ⊢
    intro i hi
    rw [hcoord]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ S
    · rw [h i j hi hj, zero_mul]
    · rw [hv j hj, mul_zero]
  · intro h i j hi hj
    have hjW : b j ∈ W := (hbW (b j)).2 fun a ha => by
      rw [Module.Basis.repr_self]
      simp [show j ≠ a from fun e => ha (e ▸ hj)]
    have hzero := (hbW _).1 (h _ hjW) i hi
    change (b.repr (ρ.tangentMatrix k X.toMul *ᵥ b j) : Fin n → k) i = 0 at hzero
    rw [hcoord, Module.Basis.repr_self] at hzero
    have hs : (Finsupp.single j (1 : k) : Fin n → k) = Pi.single j 1 :=
      Finsupp.single_eq_pi_single j 1
    rwa [hs, Matrix.mulVec_single_one, Matrix.col_apply] at hzero

/-- A proper Lie subalgebra of a semisimple group in characteristic zero is contained
in the tangent space of a proper closed subgroup. -/
theorem exists_proper_closed_tangentEnvelope (hG : IsSemisimple G)
    (W : LieSubalgebra k (Additive (lieKernel G k))) (hW : W ≠ ⊤) :
    ∃ (Q : GroupScheme (Spec (CommRingCat.of k))) (q : Q ⟶ G),
      IsClosedSubgroup q ∧ SubgroupFunctor.range q ≠ ⊤ ∧
      W.toSubmodule ≤ RelativeRoot.tangentSubmodule (SubgroupFunctor.range q) := by
  classical
  let V := Additive (lieKernel G k)
  let c := finiteCoordinates G
  let e := c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  have : FiniteDimensional k V := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hfull (F : SubgroupFunctor G) (h : F = ⊤) (x : V) :
      x ∈ RelativeRoot.tangentSubmodule F := by
    rw [h, RelativeRoot.mem_tangentSubmodule]
    trivial
  by_cases hI : ∀ x : V, ∀ y ∈ W, ⁅x, y⁆ ∈ W
  · have : LieAlgebra.HasTrivialRadical k V := semisimpleLieAlgebraCharZero k G hG
    let B := killingForm k V
    have hB : B.Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate k V
    let Z := B.orthogonal W.toSubmodule
    have hZ : 0 < Module.finrank k Z := by
      rw [show Z = B.orthogonal W.toSubmodule from rfl, LinearMap.BilinForm.finrank_orthogonal hB]
      refine Nat.sub_pos_of_lt (Submodule.finrank_lt fun h => hW ?_)
      exact LieSubalgebra.toSubmodule_injective h
    obtain ⟨z', hz'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hZ
    let z : V := z'
    have hz : z ≠ 0 := fun h => hz' (Subtype.ext h)
    have horth (w : V) (hw : w ∈ W) : B w z = 0 := z'.property w hw
    obtain ⟨Q, q, hrep, hq⟩ := elementCentralizer_isClosedRepresentable G z.toMul
    have hcentral (x : V) : x ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range q) ↔
        ⁅x, z⁆ = 0 := by
      rw [hrep.2]
      have h := mem_elementCentralizerLie_iff_adjointDifferential c z.toMul x.toMul
      change x ∈ elementCentralizerLie G z.toMul ↔ adjointDifferentialLieHom c x (e z) = 0 at h
      change x ∈ elementCentralizerLie G z.toMul ↔ _
      rw [h, adjointDifferentialLieHom_apply_bracket, ← e.map_zero, e.injective.eq_iff]
    refine ⟨Q, q, hq, ?_, ?_⟩
    · intro htop
      have hzC : z ∈ LieAlgebra.center k V := fun x => (hcentral x).mp (hfull _ htop x)
      rw [LieAlgebra.center_eq_bot] at hzC
      exact hz ((LieSubmodule.mem_bot _).mp hzC)
    · intro w hw
      apply (hcentral w).mpr
      apply hB.2
      intro x
      rw [← LieModule.traceForm_apply_lie_apply k V V]
      exact horth _ (hI x w hw)
  · push Not at hI
    obtain ⟨x, y, hy, hxy⟩ := hI
    obtain ⟨Q, q, hq, hstab⟩ := exists_stabilizer_tangentSubmodule
      (adjointRepresentation c) (W.toSubmodule.map e.toLinearMap)
    have hstab' (X : V) : X ∈ RelativeRoot.tangentSubmodule (SubgroupFunctor.range q) ↔
        ∀ y ∈ W, ⁅X, y⁆ ∈ W := by
      rw [hstab]
      have hact (y : V) : (adjointRepresentation c).tangentMatrix k X.toMul *ᵥ e y = e ⁅X, y⁆ := by
        change adjointDifferentialLieHom c X (e y) = e ⁅X, y⁆
        exact adjointDifferentialLieHom_apply_bracket c X y
      constructor
      · intro h y hy
        have hm := h (e y) ⟨y, hy, rfl⟩
        rw [hact] at hm
        obtain ⟨z, hz, heq⟩ := hm
        rwa [← e.injective heq]
      · rintro h _ ⟨y, hy, rfl⟩
        change (adjointRepresentation c).tangentMatrix k X.toMul *ᵥ e y ∈ _
        rw [hact]
        exact ⟨⁅X, y⁆, h y hy, rfl⟩
    refine ⟨Q, q, hq, ?_, fun w hw => (hstab' w).mpr fun _ hy' => W.lie_mem hw hy'⟩
    intro htop
    exact hxy ((hstab' x).mp (hfull _ htop x) y hy)

/-- Smooth connected subgroups whose tangent images lie in a proper Lie subalgebra
generate a proper smooth connected subgroup of a semisimple group in characteristic zero. -/
def ProperGeneratedSubgroupStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsSemisimple G →
    ∀ (I : Type v) (A : I → GroupScheme (Spec (CommRingCat.of k))) (a : ∀ j, A j ⟶ G)
      (hA : ∀ j, Smooth (A j).X.hom ∧ IsAffineHom (A j).X.hom ∧ ConnectedSpace (A j).X.left)
      (W : LieSubalgebra k (Additive (lieKernel G k))), W ≠ ⊤ →
      (∀ j, letI := (hA j).2.1
        ∀ x, targetMapLinear (a j) k x ∈ W) →
      ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (i : H ⟶ G),
        Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ ConnectedSpace H.X.left ∧
          IsGeneratedByFamily A a i ∧ SubgroupFunctor.range i ≠ ⊤

theorem properGeneratedSubgroup : ProperGeneratedSubgroupStatement.{u, v} := by
  intro k _ _ G _ _ hG I A a hA W hW hLie
  let := hG.isConnectedReductive.smooth
  obtain ⟨H, i, hsm, haff, hconn, hi⟩ := FiniteGeneration.exists_smooth_generated_family (a := a) hA
  obtain ⟨Q, q, hq, hneq, htan⟩ := exists_proper_closed_tangentEnvelope hG W hW
  have hrep : (SubgroupFunctor.range q).IsRepresentedBy q := ⟨hq.mono_overHom, rfl⟩
  refine ⟨H, i, hsm, haff, hconn, hi, fun htop => hneq ?_⟩
  have hle := hi.2.2 Q q hq (by
    intro j
    let := (hA j).1
    let := (hA j).2.1
    let := (hA j).2.2
    have h := range_le_of_tangent_le (a j) q hrep hq fun x => htan (hLie j x)
    exact ⟨(hrep.factorHom (a j) h).hom.hom,
      congrArg (fun a => a.hom.hom) (hrep.factorHom_comp (a j) h)⟩)
  exact le_antisymm (fun _ _ _ => Subgroup.mem_top _) (htop ▸ hle)

end Langlands.GroupScheme.Lie
