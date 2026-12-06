import Langlands.Geometry.Building.SplitApartmentScalarExtension
import Langlands.Geometry.Building.TowerGaloisTransport
import Langlands.GroupScheme.ComponentFieldEmbeddings
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Field restriction and coefficient conjugation in a tower -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k F E : Type u} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k F
local notation "c" => algebraBaseMap F E
local notation "d" => algebraBaseMap k E
local notation "T_F" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "T_FE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange c) T_F
local notation "G_F" => baseChanged k F G
local notation "G_E" => baseChanged k E G
local notation "G_FE" => baseChanged F E G_F
local notation "extChar" => StarActionFiniteStage.towerCharacterOf b c T d
  (algebraBaseMap_comp_algebraBaseMap k F E)
local notation "extPoint" => fieldEmbeddingSectionHom k F E G
local notation "e" => torusTowerIso k F E T
local notation "p" => Iso.symm (towerBaseChangeIso k F E G)

namespace RootFunctionFamily

/-- Restriction of the direct upper family to the intermediate field by extending
the test character and rational point through the tower. -/
def towerFieldRestrict (ψ : RootFunctionFamily T_E G_E) : RootFunctionFamily T_F G_F :=
  ⟨fun a g => ψ (extChar a) (extPoint g)⟩

private theorem restrict_transport_of_eq {m M : Type u} [Field m] [Field M] [Algebra m M]
    {S : CommGroupScheme (Spec (CommRingCat.of m))} {H : GroupScheme (Spec (CommRingCat.of m))}
    {S' : CommGroupScheme (Spec (CommRingCat.of M))} {H' : GroupScheme (Spec (CommRingCat.of M))}
    (t : S' ≅ (CommGroupScheme.baseChange (algebraBaseMap m M)).obj S)
    (q : baseChanged m M H ≅ H') (ψ : RootFunctionFamily S' H')
    (extendChar : characterLattice S → characterLattice S')
    (extendPoint : rationalPoints H → rationalPoints H')
    (ha : ∀ a, extendChar a =
      (characterLattice.congr t).symm (characterLattice.baseChange (algebraBaseMap m M) S a))
    (hg : ∀ g, extendPoint g = rationalPoints.map q.hom (rationalExtend m M H g)) :
    (⟨fun a g => ψ (extendChar a) (extendPoint g)⟩ : RootFunctionFamily S H) =
      fieldRestrict (k := m) (transportEquiv t q.symm ψ) := by
  apply RootFunctionFamily.ext
  intro a g
  exact congrArg₂ ψ (ha a) (hg g)

private theorem towerCharacter_eq (a : characterLattice T_F) :
    extChar a = (characterLattice.congr e).symm (characterLattice.baseChange c T_F a) := rfl

private theorem towerPoint_eq (g : rationalPoints G_F) :
    extPoint g = rationalPoints.map (towerBaseChangeIso k F E G).hom
      (rationalExtend F E G_F g) :=
  (rationalPoints_map_towerBaseChangeIso_rationalExtend k F E G g).symm

set_option maxHeartbeats 300000 in
/-- Transport to the iterated base change gives ordinary field restriction. -/
theorem towerFieldRestrict_eq (ψ : RootFunctionFamily T_E G_E) :
    @towerFieldRestrict k F E _ _ _ _ _ _ _ T G ψ =
      @fieldRestrict F E _ _ _ T_F G_F (@transportEquiv E _ T_E T_FE G_E G_FE e p ψ) :=
  @restrict_transport_of_eq F E _ _ _ T_F G_F T_E G_E e (towerBaseChangeIso k F E G)
    ψ extChar extPoint (towerCharacter_eq (T := T) (E := E)) (towerPoint_eq (G := G) (E := E))

private theorem towerCharacter_galois (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E)
    (h : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (a : characterLattice T_F) :
    extChar (characterLattice.galoisRepresentation k F T σ a) =
      characterLattice.galoisRepresentation k E T τ (extChar a) := by
  have hcomm : c ≫ galoisBaseMap k F σ = galoisBaseMap k E τ ≫ c := by
    change Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap F E))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => (h x).symm
  exact StarActionFiniteStage.towerCharacterOf_transport b c T d
    (algebraBaseMap_comp_algebraBaseMap k F E) _ (galoisBaseMap_over k F σ) _
    (galoisBaseMap_over k E τ) hcomm a

set_option maxHeartbeats 450000 in
/-- Restriction along the tower intertwines two compatible coefficient
automorphisms, with the smaller automorphism acting on the restricted family. -/
theorem towerFieldRestrict_galoisAction [IsAffine G.X.left]
    (σ : F ≃ₐ[k] F) (τ : E ≃ₐ[k] E)
    (h : ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a))
    (ψ : RootFunctionFamily T_E G_E) :
    towerFieldRestrict (F := F) (galoisAction k E T G τ ψ) =
      galoisAction k F T G σ (towerFieldRestrict (F := F) ψ) := by
  have hinv (a : F) : τ⁻¹ (algebraMap F E a) = algebraMap F E (σ⁻¹ a) := by
    apply τ.injective
    change τ (τ.symm (algebraMap F E a)) = τ (algebraMap F E (σ.symm a))
    rw [τ.apply_symm_apply, h, σ.apply_symm_apply]
  apply RootFunctionFamily.ext
  intro a g
  change galoisAction k E T G τ ψ (extChar a) (extPoint g) =
    galoisAction k F T G σ (towerFieldRestrict (F := F) ψ) a g
  rw [galoisAction_apply, galoisAction_apply,
    ← towerCharacter_galois σ⁻¹ τ⁻¹ hinv a,
    ← fieldEmbeddingSectionHom_conjugate k F E G σ⁻¹ τ⁻¹ hinv g]
  rfl

end RootFunctionFamily

end Langlands.Geometry.Building
