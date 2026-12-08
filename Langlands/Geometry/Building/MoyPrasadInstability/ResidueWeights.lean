import Langlands.Geometry.Building.MoyPrasadInstability.GenericWeights
import Langlands.Geometry.Building.KPMoyPrasadGradedLieComparison

/-! # Reduction of integral cocharacter weights through the Lie grade -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Matrix

namespace Langlands.GroupScheme.IntegralModel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section BaseChange

variable {R S : Type u} [CommRing R] [Field S] [Algebra R S]
  {H U : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom U.X.hom]

local notation "b" => Spec.algebraMap R S
set_option quotPrecheck false in
local notation "Uₛ" => ((GroupScheme.baseChange b).obj U)

private local instance : IsAffineHom (Uₛ).X.hom := by
  change IsAffineHom (pullback.snd U.X.hom b)
  infer_instance

/-- Scalar extension of an integral differential weight vector preserves its exponent. -/
theorem baseChange_mem_lieWeightSpace_powerHom
    (a : AutomorphicAction H U)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ H) (n : ℤ)
    (Y : Additive (lieKernel U R))
    (hY : Y ∈ a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n)) :
    (Lie.kernelBaseChangeLinearEquiv R S U S).symm
        (lieKernelMapLinear U (Algebra.ofId R S) Y) ∈
      (a.baseChange b).lieWeightSpace (Dynamic.baseChangeCocharacter b χ)
        (Gm.powerHom (Spec (CommRingCat.of S)) n) := by
  rw [AutomorphicAction.mem_lieWeightSpace]
  intro A _ _ t
  let : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  have hc : Lie.kernelBaseChangeLinearEquiv R S U A
        (lieKernelMapLinear Uₛ (Algebra.ofId S A)
          ((Lie.kernelBaseChangeLinearEquiv R S U S).symm
            (lieKernelMapLinear U (Algebra.ofId R S) Y))) =
      lieKernelMapLinear U (Algebra.ofId R A) Y := by
    rw [Lie.kernelBaseChangeLinearEquiv_naturality, LinearEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    change lieKernelMap U ((Algebra.ofId S A).restrictScalars R)
        (lieKernelMap U (Algebra.ofId R S) Y.toMul) =
      lieKernelMap U (Algebra.ofId R A) Y.toMul
    have hf : Algebra.ofId R A =
        ((Algebra.ofId S A).restrictScalars R).comp (Algebra.ofId R S) :=
      AlgHom.ext (IsScalarTower.algebraMap_apply R S A)
    rw [← lieKernelMap_comp, ← hf]
  apply (Lie.kernelBaseChangeLinearEquiv R S U A).injective
  rw [a.differential_baseChange R S, LinearEquiv.map_smul, hc,
    affineBaseChangeEquiv_cocharacter χ t, ← characterValue_powerHom_pullback (R := R) n t]
  exact (AutomorphicAction.mem_lieWeightSpace.mp hY) A _

end BaseChange

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {M N : IntegralModel R K G}

local notation "k" => IsLocalRing.ResidueField R
local notation "k₀" => CommAlgCat.of (CommRingCat.of k) k
local notation "b" => Spec.algebraMap R k

private local instance (b' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    IsAffineHom ((GroupScheme.baseChange b').obj N.group).X.hom := by
  change IsAffineHom (pullback.snd N.group.X.hom b')
  infer_instance

theorem lieReduction_mem_lieWeightSpace_powerHom
    (a : AutomorphicAction M.group N.group)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (n : ℤ) (Y : N.LieModule)
    (hY : Y ∈ a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n)) :
    GenericLie.equiv R N.specialFibre (N.lieReduction Y) ∈
      (a.baseChange (residueBaseMap R)).lieWeightSpace (Dynamic.baseChangeCocharacter
        (residueBaseMap R) χ) (Gm.powerHom (Spec (CommRingCat.of k)) n) := by
  let U := (GroupScheme.baseChange b).obj N.group
  let Z : Additive (lieKernel U k) := (Lie.kernelBaseChangeLinearEquiv R k N.group k).symm
    (lieKernelMapLinear N.group (Algebra.ofId R k) Y)
  have hw : Z ∈ (a.baseChange b).lieWeightSpace (Dynamic.baseChangeCocharacter b χ)
      (Gm.powerHom (Spec (CommRingCat.of k)) n) :=
    baseChange_mem_lieWeightSpace_powerHom a χ n Y hY
  have he (b' : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) (h : b = b') :
      lieKernelLinearEquiv (eqToIso (congrArg (fun β => (GroupScheme.baseChange β).obj N.group) h))
          k Z ∈
        (a.baseChange b').lieWeightSpace (Dynamic.baseChangeCocharacter b' χ)
          (Gm.powerHom (Spec (CommRingCat.of k)) n) := by
    subst b'
    have hid : lieKernelLinearEquiv (Iso.refl U) k Z = Z := by
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [lieKernelLinearEquiv_val, Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
    rw [eqToIso_refl]
    change lieKernelLinearEquiv (Iso.refl U) k Z ∈ _
    rw [hid]
    exact hw
  rw [N.lieReduction_apply]
  simp only [residueLieEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact he _ algebraBaseMap_residueField

private local instance : IsAffine M.specialFibre.X.left :=
  isAffine_of_isAffineHom M.specialFibre.X.hom

/-- Reduction and the equivariant projection to the grade preserve a pure
cocharacter weight over every test algebra of the residue field. -/
theorem projected_lieReduction_cocharacter_weight
    (a : AutomorphicAction M.group N.group)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group) (n : ℤ) (Y : N.LieModule)
    (hY : Y ∈ a.lieWeightSpace χ (Gm.powerHom (Spec (CommRingCat.of R)) n))
    {d : ℕ} (c : Lie.FiniteCoordinates N.specialFibre d) {V : Submodule k (Fin d → k)}
    (q : MatrixRepresentation.QuotientRepresentation
      ((a.baseChange (residueBaseMap R)).finiteRepresentation c) V)
    (A : Type u) [CommRing A] [Algebra k A]
    (t : Lie.AffinePoints (Gm (Spec (CommRingCat.of k))).toGrp A) :
    let g := t ≫ (Dynamic.baseChangeCocharacter (residueBaseMap R) χ).hom.hom
    let v := fun i => algebraMap k A ((q.projection *ᵥ N.lieCoordinateReduction c Y) i)
    q.representation.affineAction (CommAlgCat.of (CommRingCat.of k) A) g v =
      (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of k)) n) t : A) • v := by
  dsimp only
  let aₖ := a.baseChange (residueBaseMap R)
  let g := t ≫ (Dynamic.baseChangeCocharacter (residueBaseMap R) χ).hom.hom
  let C := CommAlgCat.of (CommRingCat.of k) A
  let scalar : A := Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of k)) n) t
  let Z := GenericLie.equiv R N.specialFibre (N.lieReduction Y)
  let w := N.lieCoordinateReduction c Y
  let P := q.projection.map (algebraMap k A)
  have hw : aₖ.differential g (lieKernelMapLinear N.specialFibre (Algebra.ofId k A) Z) =
      scalar • lieKernelMapLinear N.specialFibre (Algebra.ofId k A) Z :=
    (AutomorphicAction.mem_lieWeightSpace.mp
      (lieReduction_mem_lieWeightSpace_powerHom a χ n Y hY)) A t
  have hn : c.equiv C (lieKernelMapLinear N.specialFibre (Algebra.ofId k A) Z) =
      fun i => algebraMap k A (w i) :=
    c.naturality (CommAlgCat.ofHom (Algebra.ofId k A)) Z
  have hr : (aₖ.finiteRepresentation c).affineAction C g (fun i => algebraMap k A (w i)) =
      scalar • (fun i => algebraMap k A (w i)) := by
    rw [← hn, aₖ.finiteRepresentation_affineAction, hw, (c.equiv C).map_smul]
  have hmap : (fun i => algebraMap k A ((q.projection *ᵥ w) i)) =
      P *ᵥ (fun i => algebraMap k A (w i)) := by
    funext i
    exact (algebraMap k A).map_mulVec q.projection w i
  have hi : P * (((aₖ.finiteRepresentation c).affineMatrix C g) : Matrix (Fin d) (Fin d) A) =
      (q.representation.affineMatrix C g : Matrix (Fin q.dimension) (Fin q.dimension) A) * P :=
    q.intertwines C g
  change q.representation.affineAction C g (fun i => algebraMap k A ((q.projection *ᵥ w) i)) =
    scalar • (fun i => algebraMap k A ((q.projection *ᵥ w) i))
  rw [hmap, MatrixRepresentation.affineAction_apply, Matrix.mulVec_mulVec, ← hi,
    ← Matrix.mulVec_mulVec, ← MatrixRepresentation.affineAction_apply, hr, Matrix.mulVec_smul]

end Langlands.GroupScheme.IntegralModel
