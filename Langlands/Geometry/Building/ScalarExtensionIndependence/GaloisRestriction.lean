import Langlands.Geometry.Building.TowerGaloisTransport
import Langlands.Geometry.Building.RootFunctionFieldRestriction
import Langlands.GroupScheme.ComponentFieldEmbeddings

/-! # Restriction of Galois fixed root function families to an intermediate Galois field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  (T : CommGroupScheme (Spec (CommRingCat.of k)))
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]

/-- Restriction of a root function family on the base changes to `L` to the base changes to
an intermediate field `K`: carry it along the tower comparisons to the iterated base change and
restrict characters and rational points from `L` to `K`. -/
def towerFieldRestrict
    (O : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      (baseChanged k L G)) :
    RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
      (baseChanged k K G) :=
  RootFunctionFamily.fieldRestrict (k := K) (K := L)
    (RootFunctionFamily.transportEquiv (torusTowerIso k K L T)
      (towerBaseChangeIso k K L G).symm O)

omit [IsAffineHom G.X.hom] in
/-- The values of `towerFieldRestrict`: the value of the family at the tower character and at
the point extended from `K` to `L`. -/
theorem towerFieldRestrict_apply
    (O : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      (baseChanged k L G))
    (a : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (g : rationalPoints (baseChanged k K G)) :
    towerFieldRestrict T G O a g =
      O (StarActionFiniteStage.towerCharacterOf (algebraBaseMap k K) (algebraBaseMap K L) T
          (algebraBaseMap k L) (algebraBaseMap_comp_algebraBaseMap k K L) a)
        (fieldEmbeddingSectionHom k K L G g) := by
  unfold towerFieldRestrict
  rw [RootFunctionFamily.fieldRestrict_apply, RootFunctionFamily.transportEquiv_apply,
    characterLattice.congr_symm_apply, Iso.symm_inv,
    rationalPoints_map_towerBaseChangeIso_rationalExtend]
  rfl

/-- The base maps of a restricted automorphism and of the automorphism commute with the base map
of the tower. -/
theorem algebraBaseMap_comp_galoisBaseMap_restrictNormal [Normal k K] (σ : L ≃ₐ[k] L) :
    algebraBaseMap K L ≫ galoisBaseMap k K (σ.restrictNormal K) =
      galoisBaseMap k L σ ≫ algebraBaseMap K L := by
  unfold galoisBaseMap algebraBaseMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact AlgEquiv.restrictNormal_commutes σ K x

omit [IsAffineHom G.X.hom] in
/-- Semilinearity of the tower comparison of characters. -/
theorem towerCharacterOf_galoisRepresentation [Normal k K] (σ : L ≃ₐ[k] L)
    (a : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)) :
    StarActionFiniteStage.towerCharacterOf (algebraBaseMap k K) (algebraBaseMap K L) T
        (algebraBaseMap k L) (algebraBaseMap_comp_algebraBaseMap k K L)
        (characterLattice.galoisRepresentation k K T (σ.restrictNormal K) a) =
      characterLattice.galoisRepresentation k L T σ
        (StarActionFiniteStage.towerCharacterOf (algebraBaseMap k K) (algebraBaseMap K L) T
          (algebraBaseMap k L) (algebraBaseMap_comp_algebraBaseMap k K L) a) := by
  rw [characterLattice.galoisRepresentation_apply, characterLattice.galoisRepresentation_apply]
  exact StarActionFiniteStage.towerCharacterOf_transport (algebraBaseMap k K) (algebraBaseMap K L) T
    (algebraBaseMap k L) (algebraBaseMap_comp_algebraBaseMap k K L)
    (galoisBaseMap k K (σ.restrictNormal K)) (galoisBaseMap_over k K (σ.restrictNormal K))
    (galoisBaseMap k L σ) (galoisBaseMap_over k L σ)
    (algebraBaseMap_comp_galoisBaseMap_restrictNormal σ) a

/-- **Semilinearity of tower restriction.** Restricting along `K ⊆ L` intertwines the action of
`σ ∈ Aut_k(L)` with the action of its restriction to the normal intermediate field `K`. -/
theorem galoisAction_towerFieldRestrict [Normal k K] (σ : L ≃ₐ[k] L)
    (O : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      (baseChanged k L G)) :
    RootFunctionFamily.galoisAction k K T G (σ.restrictNormal K) (towerFieldRestrict T G O) =
      towerFieldRestrict T G (RootFunctionFamily.galoisAction k L T G σ O) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  apply RootFunctionFamily.ext
  intro a g
  have hres : (σ.restrictNormal K)⁻¹ = σ⁻¹.restrictNormal K :=
    (map_inv (AlgEquiv.restrictNormalHom K) σ).symm
  have hchar := towerCharacterOf_galoisRepresentation T σ⁻¹ a
  have hpt := fieldEmbeddingSectionHom_conjugate k K L G (σ⁻¹.restrictNormal K) σ⁻¹
    (fun x => (AlgEquiv.restrictNormal_commutes σ⁻¹ K x).symm) g
  rw [RootFunctionFamily.galoisAction_apply, towerFieldRestrict_apply, towerFieldRestrict_apply,
    RootFunctionFamily.galoisAction_apply, hres, hchar, hpt]

/-- Restriction to a normal intermediate field of a family fixed by `Aut_k(L)` is fixed by
`Aut_k(K)`. -/
theorem galoisAction_towerFieldRestrict_of_fixed [Normal k K] [Normal k L]
    (O : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      (baseChanged k L G))
    (hO : ∀ σ : L ≃ₐ[k] L, RootFunctionFamily.galoisAction k L T G σ O = O)
    (τ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K T G τ (towerFieldRestrict T G O) =
      towerFieldRestrict T G O := by
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := K) (E := L) τ
  have hσ' : σ.restrictNormal K = τ := hσ
  rw [← hσ', galoisAction_towerFieldRestrict, hO σ]

end Langlands.Geometry.Building
