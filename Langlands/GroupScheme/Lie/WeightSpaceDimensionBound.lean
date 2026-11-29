import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Lie.SelfCentralizing
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Lie dimension bounds from weight spaces of a split torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- For a split torus `T` acting through `i : T ⟶ G`, the Lie dimension of `G` is at least the
dimension of the zero weight space plus the number of members of any injective family of
roots. -/
theorem finrank_weightSpace_zero_add_card_le_lieDimension (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) {J : Type*} [Fintype J] (χ : J → characterLattice T)
    (hχ : Function.Injective χ) (hroot : ∀ j, χ j ∈ roots i) :
    Module.finrank k (weightSpace i 0) + Fintype.card J ≤ Lie.dimension G := by
  classical
  have hind := (isInternal_weightSpace_of_isSplitTorus k G T hT i).submodule_iSupIndep
  choose v hv hv0 using fun j => Submodule.exists_mem_ne_zero_of_ne_bot (hroot j).2
  have hli : LinearIndependent k v :=
    iSupIndep.linearIndependent _ (hind.comp hχ) hv hv0
  have hspan : Submodule.span k (Set.range v) ≤
      ⨆ (χ' : characterLattice T) (_ : χ' ≠ 0), weightSpace i χ' := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (le_biSup (fun χ' => weightSpace i χ') (hroot j).1) (hv j)
  have hd : Disjoint (weightSpace i 0) (Submodule.span k (Set.range v)) :=
    (weightSpace_disjoint_iSup hT i (p := fun χ' => χ' ≠ 0) (χ := 0) (by simp)).mono_right hspan
  have hbound := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [finrank_span_eq_card hli] at hbound
  exact hbound

/-- With a monomorphic split torus, the zero weight space contains the Lie algebra of the torus,
so the Lie dimension of `G` is at least that of `T` plus the number of members of any injective
family of roots. -/
theorem lieDimension_torus_add_card_le_lieDimension [IsAffineHom T.toGrp.X.hom]
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) [Mono i.hom.hom]
    {J : Type*} [Fintype J] (χ : J → characterLattice T)
    (hχ : Function.Injective χ) (hroot : ∀ j, χ j ∈ roots i) :
    Lie.dimension T.toGrp + Fintype.card J ≤ Lie.dimension G :=
  (Nat.add_le_add_right
    (LinearMap.finrank_le_finrank_of_injective (Lie.zeroWeightMap_injective i)) _).trans
    (finrank_weightSpace_zero_add_card_le_lieDimension hT i χ hχ hroot)

end Langlands.GroupScheme
