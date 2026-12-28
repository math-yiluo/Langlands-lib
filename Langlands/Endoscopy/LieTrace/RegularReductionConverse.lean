import Langlands.Endoscopy.LieTrace.RegularReduction

/-! # Toral reduction of integral Lie elements of unit discriminant -/

noncomputable section
universe u

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open Weighted Weighted.RationalLie LieKernel LieKernel.RegularGeneric
open scoped ValuativeRel GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

section Toral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The Lie element is toral, and the tangent space of the torus equals
its entire Lie centralizer. -/
def ToralWithMinimalKernel (x : Space G) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (_ : IsAffineHom T.toGrp.X.hom)
    (i : T.toGrp ⟶ G), IsMaximalTorus i ∧
      (∃ v : lieKernel T.toGrp k, targetMap i k v = x.toMul) ∧
      elementCentralizerLie G x.toMul = LinearMap.range (targetMapLinear i k)

/-- A nonzero discriminant and the maximal torus dimension bound on the kernel
suffice over a perfect field, with no restriction on its characteristic. -/
theorem toralWithMinimalKernel_of_discriminant [PerfectField k] (hG : IsConnectedReductive G)
    {x : Space G} (hx : lieDiscriminant k x ≠ 0)
    (hr : ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffineHom T.toGrp.X.hom]
      (i : T.toGrp ⟶ G), IsMaximalTorus i → lieCentralizerDimension k x ≤ Lie.dimension T.toGrp) :
    ToralWithMinimalKernel x := by
  have : Smooth G.X.hom := hG.smooth
  let s := semisimpleKernel G x.toMul
  obtain ⟨T, i, hi, hs⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise 1 G [s] rfl
    (by simpa [s] using isSemisimpleElement_semisimpleKernel G x.toMul) (by simp)
  obtain ⟨t, ht⟩ := hs s List.mem_cons_self
  have : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  have : Mono i.hom.hom := hi.2.1.mono_overHom
  have hT : LinearMap.range (targetMapLinear i k) ≤ elementCentralizerLie G s := by
    rintro _ ⟨v, rfl⟩
    rw [← ht]
    exact range_le_elementCentralizer_target i t _
      (SubgroupFunctor.mem_range.mpr ⟨v.toMul.val, rfl⟩)
  let A := LieAlgebra.ad k (Space G) x
  have hle : LinearMap.range (targetMapLinear i k) ≤ A.maxGenEigenspace 0 :=
    hT.trans (elementCentralizerLie_semisimpleKernel_le x)
  rw [lieDiscriminant_eq_signed_coeff, mul_ne_zero_iff] at hx
  have heq : LinearMap.range (targetMapLinear i k) = A.maxGenEigenspace 0 := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq,
      LinearMap.finrank_range_of_inj (targetMapLinear_injective i k)]
    exact (Polynomial.natTrailingDegree_le_of_ne_zero hx.2).trans (hr T i hi)
  have hker : LinearMap.ker A ≤ LinearMap.range (targetMapLinear i k) := by
    rw [heq]
    intro z hz
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa using hz⟩
  obtain ⟨v, hv⟩ := hker (show x ∈ LinearMap.ker A by
    rw [LinearMap.mem_ker]; exact lie_self x)
  have hv' : targetMap i k v.toMul = x.toMul := congrArg Additive.toMul hv
  refine ⟨T, inferInstance, i, hi, ⟨v.toMul, hv'⟩, le_antisymm ?_ ?_⟩
  · rw [elementCentralizerLie_eq_ker x]
    exact hker
  · rw [← hv']
    rintro _ ⟨z, rfl⟩
    exact range_le_elementCentralizer_target i v.toMul _
      (SubgroupFunctor.mem_range.mpr ⟨z.toMul.val, rfl⟩)

end Toral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (M : IntegralModel ↥𝒪[F] F G)

/-- A regular generic vector with unit discriminant has toral reduction and
no extra tangent centralizer directions. -/
theorem toralReduction_of_discriminantFactor (hM : IsReductive M.group)
    {x : Space G} (hx : x ∈ hyperspecialLattice M) (hr : Regular G x)
    (hu : lieDiscriminantFactor F x = 1) :
    ToralWithMinimalKernel (hyperspecialReduction M x hx) := by
  have := hM.smooth
  have hG₀ := hM.isConnectedReductive_baseChange (IntegralModel.residueBaseMap ↥𝒪[F])
  have : Smooth M.specialFibre.X.hom := hG₀.smooth
  have : Finite (IsLocalRing.ResidueField ↥𝒪[F]) := inferInstanceAs (Finite 𝓀[F])
  obtain ⟨hd, hdisc⟩ := (hyperspecial_factor_eq_one_iff_dimension M x hx).mp hu
  apply toralWithMinimalKernel_of_discriminant hG₀ hdisc
  intro T _ i hi
  obtain ⟨U, j, hj, hrep⟩ := hr.2
  have := hj.2.1.isAffineHom
  rw [← hd, lieCentralizerDimension_eq_of_isRepresentedBy hrep]
  exact (M.maximalTorus_lieDimension_eq hM hj hi).le

end Langlands.Endoscopy.LieTrace
