import Langlands.Endoscopy.LieGlobal.ToralRegularity
import Langlands.Endoscopy.LieGlobal.ToralDescentProof
import Langlands.Endoscopy.LieKernel.RegularCartan
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Regularity of Lie vectors with torus centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted.RationalLie LieKernel.RegularCartan

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A torus containing the representative in its tangent space factors back
through the centralizer. This gives maximality of the original torus. -/
theorem maximal_of_represents {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} (hi : IsClosedSubgroup i) (hT : IsTorus T.toGrp)
    {X : lieKernel G k} (hrep : (Lie.elementCentralizer G X).IsRepresentedBy i) :
    IsMaximalTorus i := by
  refine ⟨hT, hi, ?_⟩
  intro T' i' f _ hi' hf
  let v := Lie.elementCentralizerTangentFactor X i hrep
  have hv : Lie.targetMap i' k (Lie.targetMap f k v) = X := by
    rw [← Lie.targetMap_comp_apply, hf]
    exact Lie.targetMap_elementCentralizerTangentFactor X i hrep
  let j := Lie.elementCentralizerTorusFactor i hrep i' ⟨_, hv⟩
  have hj : j ≫ i = i' := Lie.elementCentralizerTorusFactor_comp i hrep i' ⟨_, hv⟩
  have hrep' : (SubgroupFunctor.range i').IsRepresentedBy i' := ⟨hi'.mono_overHom, rfl⟩
  refine ⟨j, hrep.hom_ext ?_, hrep'.hom_ext ?_⟩
  · rw [Category.assoc, hj, hf, Category.id_comp]
  · rw [Category.assoc, hf, hj, Category.id_comp]

omit [LocallyOfFiniteType G.X.hom] in
theorem toral_of_regular {X : Additive (lieKernel G k)} (h : RegularTorus X) :
    HasToralCentralizer X := by
  obtain ⟨_, T, i, hi, hrep⟩ := h
  exact ⟨T.toGrp, i, hrep, hi.1⟩

set_option maxHeartbeats 800000 in
theorem HasToralCentralizer.regular (hG : IsConnectedReductive G)
    {X : Additive (lieKernel G k)} (h : HasToralCentralizer X) : RegularTorus X := by
  obtain ⟨C, i, hi, hclosed⟩ := Lie.elementCentralizer_isClosedRepresentable G X.toMul
  obtain ⟨T, j, hj, hT⟩ := h
  have hC := IsTorus.of_iso (hi.isoOfIsRepresentedBy hj) hT
  let S : CommGroupScheme (Spec (CommRingCat.of k)) := { C with comm := hC.isCommMonObj }
  have hm := maximal_of_represents (T := S) hclosed hC hi
  refine ⟨?_, S, i, hm, hi⟩
  let Y := Lie.elementCentralizerTangentFactor X.toMul i hi
  have he : Lie.targetMap i k Y = X.toMul := Lie.targetMap_elementCentralizerTangentFactor _ i hi
  have hr := rootValue_ne_zero (SeparableClosure k) hG (S := S) i hm Y (by rw [he]; exact hi)
  have hd := lieDiscriminant_ne_zero (SeparableClosure k) hG (S := S) i hm Y hr
  rw [he] at hd
  exact hd

omit [LocallyOfFiniteType G.X.hom] in
theorem HasToralCentralizer.map_iso {X : Additive (lieKernel G k)}
    (h : HasToralCentralizer X) (e : G ≅ G) :
    HasToralCentralizer (Lie.targetMapLinear e.hom k X) := by
  obtain ⟨C, i, hi, hC⟩ := h
  refine ⟨C, i ≫ e.hom, ?_, hC⟩
  have he := Lie.elementCentralizer_comap_iso e.symm (Lie.targetMap e.hom k X.toMul)
  have hX : Lie.targetMap e.inv k (Lie.targetMap e.hom k X.toMul) = X.toMul := by
    apply Additive.ofMul.injective
    change Lie.targetMapLinear e.inv k (Lie.targetMapLinear e.hom k X) = X
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, e.hom_inv_id, Lie.targetMapLinear_id]
    rfl
  change SubgroupFunctor.comap e.inv (Lie.elementCentralizer G
    (Lie.targetMap e.inv k (Lie.targetMap e.hom k X.toMul))) = _ at he
  rw [hX] at he
  exact he ▸ hi.comp_iso e

theorem toralRegularity : ToralRegularityStatement.{u} := by
  intro k _ G _ _ hG X
  refine ⟨⟨fun h => h.regular hG, toral_of_regular⟩, ?_⟩
  intro K _ _ H _ _ e
  constructor
  · rintro ⟨_, T, i, hm, hi⟩
    let : IsAffineHom T.toGrp.X.hom := hm.2.1.isAffineHom
    have h : HasToralCentralizer (Additive.ofMul
        (Lie.kernelFieldExtension (K := K) G X.toMul)) :=
      ⟨_, _, Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) X.toMul i hi,
        hm.1.baseChange (K := K)⟩
    exact (h.map_iso e).regular (connectedReductiveFieldExtensionStatement k K G hG)
  · intro h
    exact (toralCentralizer_of_extension X e (toral_of_regular h)).regular hG

end Langlands.Endoscopy.LieGlobal
