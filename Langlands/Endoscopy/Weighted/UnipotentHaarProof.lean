import Langlands.Endoscopy.Weighted.UnipotentHaar

/-! # Integral normalizations of Haar measures on a unipotent radical and its Lie algebra:
proof

The integral Lie lattice of a smooth model is compact and open in the Lie algebra with its
module topology, every subspace of the Lie algebra is closed, and the Haar measures on `U(F)`
and on `𝔲` are normalized by their intersections with the integral points and with the
integral Lie lattice (Waldspurger 2009, §4.4, p. 146). -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u

namespace UnipotentHaar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For a smooth model, a basis of the Lie lattice is an `F`-basis of the Lie algebra in
which the integral Lie lattice is the set of vectors with integral coordinates. -/
theorem exists_basis_lattice {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (M : GroupScheme.IntegralModel ↥𝒪[F] F G) (hM : M.IsSmooth) :
    ∃ (d : ℕ) (B : Module.Basis (Fin d) F (RationalLie.Space G)),
      ∀ x, x ∈ RationalLie.lattice M ↔ ∀ j, B.equivFun x j ∈ 𝒪[F] := by
  have : Submodule.IsLattice F M.lieLattice :=
    GroupScheme.IntegralModel.lieLattice_isLattice hM
  have : Module.IsTorsionFree ↥𝒪[F] F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective ↥𝒪[F] F)
  let b := Module.finBasis ↥𝒪[F] M.lieLattice
  let E := GroupScheme.GenericLie.equiv ↥𝒪[F] G
  let b' := b.extendOfIsLattice F
  refine ⟨_, b'.map E, fun x => ?_⟩
  have hsum (c : Fin (Module.finrank ↥𝒪[F] M.lieLattice) → F) :
      b'.equivFun.symm c = ∑ j, c j • (b j : GroupScheme.GenericLie ↥𝒪[F] G) := by
    simp [b', Module.Basis.equivFun_symm_apply, Module.Basis.extendOfIsLattice_apply]
  have hmap : (b'.map E).equivFun x = b'.equivFun (E.symm x) := by
    funext j
    simp only [Module.Basis.equivFun_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]
  change E.symm x ∈ M.lieLattice ↔ _
  rw [hmap]
  generalize E.symm x = v
  constructor
  · intro hv
    let y : M.lieLattice := ⟨v, hv⟩
    have hy : b'.equivFun.symm (fun j => algebraMap ↥𝒪[F] F (b.repr y j)) = v := by
      rw [hsum]
      conv_rhs => rw [show v = (y : GroupScheme.GenericLie ↥𝒪[F] G) from rfl, ← b.sum_repr y]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul_of_tower, algebraMap_smul]
    intro j
    rw [← hy, b'.equivFun.apply_symm_apply]
    exact (b.repr y j).2
  · intro h
    rw [← b'.equivFun.symm_apply_apply v, hsum]
    exact M.lieLattice.sum_mem fun j _ =>
      M.lieLattice.smul_mem (⟨b'.equivFun v j, h j⟩ : 𝒪[F]) (b j).2

/-- Every subspace of a vector space over a nonarchimedean local field is closed for the
module topology: it is the common kernel of the linear forms vanishing on it. -/
theorem isClosed_submodule {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V]
    [IsModuleTopology F V] (W : Submodule F V) : IsClosed (W : Set V) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W)]
  have hset : (W.dualAnnihilator.dualCoannihilator : Set V) =
      ⋂ φ ∈ W.dualAnnihilator, {x | φ x = 0} := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_dualCoannihilator, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  exact isClosed_biInter fun φ _ =>
    isClosed_eq (IsModuleTopology.continuous_of_linearMap φ) continuous_const

/-- For a smooth model the integral Lie lattice is compact and open in the Lie algebra with
its module topology. -/
theorem isCompact_isOpen_lattice {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (M : GroupScheme.IntegralModel ↥𝒪[F] F G) (hM : M.IsSmooth) :
    letI : TopologicalSpace (RationalLie.Space G) := moduleTopology F _
    IsCompact (RationalLie.lattice M) ∧ IsOpen (RationalLie.lattice M) := by
  let : TopologicalSpace (RationalLie.Space G) := moduleTopology F _
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  have : ContinuousAdd (RationalLie.Space G) := IsModuleTopology.toContinuousAdd F _
  obtain ⟨d, B, hB⟩ := exists_basis_lattice M hM
  let h : RationalLie.Space G ≃ₜ (Fin d → F) :=
    { B.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap B.equivFun.symm.toLinearMap }
  have hset : RationalLie.lattice M =
      h ⁻¹' Set.univ.pi (fun _ => ((𝒪[F] : Subring F) : Set F)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, SetLike.mem_coe]
    exact hB x
  rw [hset]
  exact ⟨h.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => IsNonarchimedeanLocalField.isCompact_closedBall F 1),
    (isOpen_set_pi Set.finite_univ fun _ _ => (ValuativeRel.valuation F).isOpen_integer).preimage
      h.continuous⟩

end UnipotentHaar

open UnipotentHaar

/-- The integral normalizations of the Haar measures on `U(F)` and on its Lie algebra
(Waldspurger 2009, §4.4, p. 146). -/
theorem unipotentHaar : UnipotentHaarStatement.{u} := by
  intro F _ _ _ _ G _ _ hG M hspecial χ _
  let : TopologicalSpace (RationalLie.Space G) := moduleTopology F _
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  let : MeasurableSpace (RationalLie.Space G) := borel _
  have : BorelSpace (RationalLie.Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (RationalLie.Space G) :=
    IsModuleTopology.isTopologicalAddGroup F _
  let : TopologicalSpace (GroupScheme.rationalPoints G) := rationalPointTopology F G.X
  let : MeasurableSpace (GroupScheme.rationalPoints G) := borel _
  have : BorelSpace (GroupScheme.rationalPoints G) := ⟨rfl⟩
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : Smooth G.X.hom := hG.smooth
  have : IsTopologicalGroup (GroupScheme.rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have hM : M.IsSmooth := M.isSmooth_of_reductive_localField hG hspecial
  obtain ⟨hlc, hlo⟩ := isCompact_isOpen_lattice M hM
  refine ⟨hlc, hlo, ?_, ?_⟩
  · -- the Haar measure on `U(F)`
    have hUc : IsClosed (GroupScheme.IntegralModel.subgroupFunctorPoints
        (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)) :
          Set (GroupScheme.rationalPoints G)) :=
      isClosed_rationalPoint_subgroup F _ _
        (GroupScheme.Dynamic.Affine.isRepresentedBy_unipotentHom (M.genericCocharacter χ))
        (GroupScheme.Dynamic.Affine.isClosedSubgroup_unipotentHom (M.genericCocharacter χ))
    have hKc : IsCompact (M.integralPoints : Set (GroupScheme.rationalPoints G)) :=
      M.isCompact_integralPoints_localField
    have hKo : IsOpen (M.integralPoints : Set (GroupScheme.rationalPoints G)) :=
      M.isOpen_integralPoints_localField
    let K₀ : TopologicalSpace.PositiveCompacts (GroupScheme.IntegralModel.subgroupFunctorPoints
        (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ))) :=
      { carrier := {t | (t : GroupScheme.rationalPoints G) ∈ M.integralPoints}
        isCompact' := hUc.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
        interior_nonempty' := by
          have ho : IsOpen {t : GroupScheme.IntegralModel.subgroupFunctorPoints
              (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)) |
                (t : GroupScheme.rationalPoints G) ∈ M.integralPoints} :=
            hKo.preimage continuous_subtype_val
          rw [ho.interior_eq]
          exact ⟨1, M.integralPoints.one_mem⟩ }
    exact ⟨Measure.haarMeasure K₀, inferInstance, Measure.haarMeasure_self⟩
  · -- the Haar measure on `𝔲`
    have hNc := isClosed_submodule (LinearMap.range (GroupScheme.Lie.targetMapLinear
      (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F))
    have h0 : (0 : RationalLie.Space G) ∈ RationalLie.lattice M := by
      change (GroupScheme.GenericLie.equiv ↥𝒪[F] G).symm 0 ∈ M.lieLattice
      rw [map_zero]
      exact M.lieLattice.zero_mem
    let K₀ : TopologicalSpace.PositiveCompacts (LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F)) :=
      { carrier := {N | (N : RationalLie.Space G) ∈ RationalLie.lattice M}
        isCompact' := hNc.isClosedEmbedding_subtypeVal.isCompact_preimage hlc
        interior_nonempty' := by
          have ho : IsOpen {N : LinearMap.range (GroupScheme.Lie.targetMapLinear
              (GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)) F) |
                (N : RationalLie.Space G) ∈ RationalLie.lattice M} :=
            hlo.preimage continuous_subtype_val
          rw [ho.interior_eq]
          exact ⟨0, h0⟩ }
    exact ⟨Measure.addHaarMeasure K₀, inferInstance, Measure.addHaarMeasure_self⟩

end Langlands.Endoscopy.Weighted
