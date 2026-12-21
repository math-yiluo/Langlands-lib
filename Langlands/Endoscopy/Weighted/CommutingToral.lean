import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.SemisimpleNilpotentMatrix
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.Lie.RegularTorusDescent

/-! # Commuting vectors in a regular adjoint characteristic fibre -/

noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.CommutingPerturbation

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 9000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A maximal torus represents the full centralizer of the tangent point. -/
def ToralCentralizer (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : lieKernel G k) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G),
    IsMaximalTorus (T := T) i ∧ (elementCentralizer G x).IsRepresentedBy i

/-- Equality of adjoint characteristic polynomials with a regular toral
point forces every commuting tangent vector to be semisimple. -/
theorem commuting_semisimple [IsAlgClosed k] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {d : ℕ} (c : FiniteCoordinates G d) {x y z : lieKernel G k} (hx : ToralCentralizer G x)
    (h : ((adjointRepresentation c).tangentMatrix k y).charpoly =
      ((adjointRepresentation c).tangentMatrix k x).charpoly)
    (hz : Additive.ofMul z ∈ elementCentralizerLie G y) :
    IsSemisimpleElement G z := by
  obtain ⟨T, i, hi, hr⟩ := hx
  have : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  have : Mono i.hom.hom := hi.2.1.mono_overHom
  have ht : elementCentralizerLie G x = LinearMap.range (targetMapLinear i k) :=
    SubgroupFunctor.lie_eq_range _ k i hr
  have hss : IsSemisimpleElement G x := by
    obtain ⟨v, hv⟩ := ht.le (mem_elementCentralizerLie_self x)
    have hs := hi.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
    rw [← show targetMap i k v.toMul = x from congrArg Additive.toMul hv]
    exact (isSemisimpleElement_of_isSplitTorus hs v.toMul).map i
  have hd := Ngo.RegularSemisimple.finrank_le c x y hss h
  rw [ht, LinearMap.finrank_range_of_inj (targetMapLinear_injective i k)] at hd
  let w := semisimpleKernel G y
  obtain ⟨S, j, hj, hS⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise
    1 G [w] rfl (by simpa [w] using isSemisimpleElement_semisimpleKernel G y) (by simp)
  obtain ⟨s, hs⟩ := hS w List.mem_cons_self
  have : IsAffineHom S.toGrp.X.hom := hj.2.1.isAffineHom
  have : Mono j.hom.hom := hj.2.1.mono_overHom
  have hle : LinearMap.range (targetMapLinear j k) ≤ elementCentralizerLie G w := by
    rintro _ ⟨v, rfl⟩
    rw [← hs]
    exact range_le_elementCentralizer_target j s _ (SubgroupFunctor.mem_range.mpr ⟨v.toMul.val, rfl⟩)
  have heq : LinearMap.range (targetMapLinear j k) = elementCentralizerLie G w := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    apply le_antisymm (Submodule.finrank_mono hle)
    rw [LinearMap.finrank_range_of_inj (targetMapLinear_injective j k)]
    obtain ⟨_, φ, _⟩ := maximalTorusConjugacy k G S T j i hj hi
    let e : S.toGrp ≅ T.toGrp :=
      { hom := CommGroupScheme.groupHom φ.hom
        inv := CommGroupScheme.groupHom φ.inv
        hom_inv_id := congrArg Additive.toMul φ.hom_inv_id
        inv_hom_id := congrArg Additive.toMul φ.inv_hom_id }
    exact hd.trans (dimension_eq_of_iso e).symm.le
  obtain ⟨v, hv⟩ := heq.ge (elementCentralizerLie_le_semisimpleKernel c y hz)
  rw [← show targetMap j k v.toMul = z from congrArg Additive.toMul hv]
  exact (isSemisimpleElement_of_isSplitTorus
    (hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting) v.toMul).map j

section Extension

variable (K : Type u) [Field K] [Algebra k K]
local notation "b" => algebraBaseMap k K
local notation "H" => Functor.obj (GroupScheme.baseChange b) G

private local instance : IsAffineHom (H).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
private local instance : LocallyOfFiniteType (H).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
private local instance [Smooth G.X.hom] : Smooth (H).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom b))

theorem ToralCentralizer.baseChange [Smooth G.X.hom] {x : lieKernel G k}
    (hx : ToralCentralizer G x) :
    ToralCentralizer (H) (kernelFieldExtension G x) := by
  obtain ⟨T, i, hi, hr⟩ := hx
  have : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  exact ⟨(CommGroupScheme.baseChange b).obj T, (GroupScheme.baseChange b).map i,
    (maximalTorusBaseChange k K G T i hi.1 hi.2.1).mp hi,
    elementCentralizer_isRepresentedBy_baseChange x i hr⟩

private theorem extend_commute (y z : Additive (lieKernel G k)) (hz : ⁅y, z⁆ = 0) :
    Additive.ofMul (kernelFieldExtension (K := K) G z.toMul) ∈
      elementCentralizerLie (H) (kernelFieldExtension G y.toMul) := by
  refine mem_elementCentralizerLie_of_lie_eq_zero (H)
    (Additive.ofMul (kernelFieldExtension G y.toMul))
    (Additive.ofMul (kernelFieldExtension G z.toMul)) ?_
  apply (kernelBaseChangeLinearEquiv k K G K).injective
  rw [kernelBaseChangeLinearEquiv_lie, map_zero]
  change ⁅(kernelBaseChangeLinearEquiv k K G K) ((kernelBaseChangeLinearEquiv k K G K).symm
    (lieKernelMapLinear G (Algebra.ofId k K) y)),
    (kernelBaseChangeLinearEquiv k K G K) ((kernelBaseChangeLinearEquiv k K G K).symm
    (lieKernelMapLinear G (Algebra.ofId k K) z))⁆ = 0
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← lieKernelMapLinear_lie, hz,
    map_zero]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem extend_kernel (y : lieKernel G k) :
    kernelBaseChangeEquiv k K G K (kernelFieldExtension G y) =
      lieKernelMap G (Algebra.ofId k K) y :=
  (kernelBaseChangeEquiv k K G K).apply_symm_apply _

omit [LocallyOfFiniteType G.X.hom] in
private theorem extend_adjoint {d : ℕ} (c : FiniteCoordinates G d) (y : lieKernel G k) :
    (adjointRepresentation (c.baseChange k K)).tangentMatrix K
      (kernelFieldExtension G y) =
      ((adjointRepresentation c).tangentMatrix k y).map (algebraMap k K) := by
  rw [adjointRepresentation_baseChange_tangentMatrix, extend_kernel,
    MatrixRepresentation.tangentMatrix_naturality]
  rfl

/-- The adjoint polynomial tests regularity. A representation with injective
differential tests for zero also on central directions. -/
theorem commuting_zero [IsAlgClosed K] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {d n : ℕ} (c : FiniteCoordinates G d) (ρ : MatrixRepresentation G (Fin n))
    (hi : Function.Injective (ρ.kernelDifferential k))
    {x y z : Additive (lieKernel G k)}
    (hx : ToralCentralizer (H) (kernelFieldExtension G x.toMul))
    (hy : ((adjointRepresentation c).kernelDifferential k y).charpoly =
      ((adjointRepresentation c).kernelDifferential k x).charpoly)
    (hz : (ρ.kernelDifferential k z).charpoly = (ρ.kernelDifferential k 0).charpoly)
    (h : ⁅y, z⁆ = 0) : z = 0 := by
  have : ConnectedSpace (H).X.left := G.connectedSpace_baseChange_of_smooth_affine b
  have he := extend_commute K y z h
  have hs := commuting_semisimple (c.baseChange k K) hx (by
    rw [extend_adjoint, extend_adjoint, Matrix.charpoly_map, Matrix.charpoly_map]
    exact congrArg (Polynomial.map (algebraMap k K)) hy) he
  have hn : IsNilpotent (ρ.kernelDifferential k z) := by
    have ha := Matrix.aeval_self_charpoly (ρ.kernelDifferential k z)
    rw [hz, map_zero, Matrix.charpoly_zero, map_pow, Polynomial.aeval_X] at ha
    exact ⟨_, ha⟩
  have hρ := hs n (ρ.baseChange b)
  rw [ρ.tangentMatrix_baseChange, extend_kernel, ρ.tangentMatrix_naturality] at hρ
  change IsGeometricallySemisimpleMatrix ((algebraMap k K).mapMatrix (ρ.kernelDifferential k z)) at hρ
  apply hi
  rw [map_zero]
  apply Matrix.map_injective (algebraMap k K).injective
  exact (hρ.eq_zero_of_isNilpotent (hn.map (algebraMap k K).mapMatrix)).trans
    (map_zero (algebraMap k K).mapMatrix).symm

end Extension
end Langlands.Endoscopy.Weighted.CommutingPerturbation
