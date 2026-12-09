import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Generic Lie points under a field isomorphism -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GenericLie

variable {k K R A : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [CommRing A] [Algebra R k] [Algebra A K]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

omit [CommRing R] [CommRing A] [Algebra R k] [Algebra A K] in
/-- Scalar extension in the generic Lie algebra is bijective when the field
map is bijective. -/
theorem baseChangeMap_bijective_of_bijective
    (h : Function.Bijective (algebraMap k K)) :
    Function.Bijective (baseChangeMap R A K G) := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k K) h
  let G' := (GroupScheme.baseChange (Spec.algebraMap k K)).obj G
  let c := Lie.kernelCoefficientEquiv G e
  let p := Lie.kernelBaseChangeLinearEquiv k K G K
  change Function.Bijective (fun X => (equiv A G').symm (p.symm (c (equiv R G X))))
  exact (equiv A G').symm.bijective.comp (p.symm.bijective.comp (c.bijective.comp
    (equiv R G).bijective))

section Isomorphism

variable {H H' : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [IsAffineHom H'.X.hom]

/-- An isomorphism on the generic fibre induces a bijection on Lie vectors. -/
theorem map_bijective_of_iso (g : H ≅ H') : Function.Bijective (map A g.hom) := by
  have hleft : Function.LeftInverse (map A g.inv) (map A g.hom) := by
    intro X
    rw [← map_comp, g.hom_inv_id, map_id]
  have hright : Function.RightInverse (map A g.inv) (map A g.hom) := by
    intro X
    rw [← map_comp, g.inv_hom_id, map_id]
  exact ⟨hleft.injective, hright.surjective⟩

end Isomorphism

variable {G}
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]

omit [CommRing R] [Algebra R k] in
/-- Composing coefficient extension with an isomorphism of the generic groups
gives a bijective additive map of their Lie algebras. -/
theorem map_comp_baseChangeMap_bijective_of_bijective
    (g : (GroupScheme.baseChange (Spec.algebraMap k K)).obj G ≅ H)
    (h : Function.Bijective (algebraMap k K)) :
    Function.Bijective ((map A g.hom).toAddMonoidHom.comp (baseChangeMap R A K G)) :=
  (map_bijective_of_iso g).comp (baseChangeMap_bijective_of_bijective G h)

end Langlands.GroupScheme.GenericLie
