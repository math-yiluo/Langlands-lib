import Langlands.Endoscopy.Weighted.ScalarPinning
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof

/-! # Enlarging the splitting field of a Galois pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section Lift

variable {F K L : Type u} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  [Algebra K L] [IsScalarTower F K L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : GaloisPinningData F K G)

local notation "BK" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "BS" => GroupScheme.baseChange (algebraBaseMap K L)
local notation "BL" => GroupScheme.baseChange (algebraBaseMap F L)

/-- The base changes of the torus inclusion along `F → L` and along
`F → K → L` agree under the tower isomorphisms. -/
theorem square :
    (BS).map ((BK).map P.inclusion) ≫ (groupTowerIso F K L G).symm.hom =
      CommGroupScheme.groupHom (torusTowerIso F K L P.torus).symm.hom ≫ (BL).map P.inclusion := by
  change _ ≫ (groupTowerIso F K L G).inv = (groupTowerIso F K L P.torus.toGrp).inv ≫ _
  rw [baseChange_map_eq_groupTowerIso F K L]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable [Algebra.IsAlgebraic K L]

/-- The same torus over `F`, split over the larger field `L`, with the base
change of the chosen root vectors. -/
def lift : GaloisPinningData F L G :=
  ScalarPinning.transport (K := F) (L := L) (G := G) (H := (BS).obj ((BK).obj G))
    (T := P.torus) (P.toSplitPinning.baseChange (F := L)) P.inclusion
    (torusTowerIso F K L P.torus).symm (groupTowerIso F K L G).symm (square P)

/-- The root datum of the lifted pinning is that of the original pinning,
through the extension of characters from `K` to `L`. -/
def datum : P.rootDatum.Equiv (lift (L := L) P).rootDatum :=
  (torusTransportRootDatumEquiv (torusTowerIso F K L P.torus).symm
    (P.toSplitPinning.baseChangeRootDatum (F := L))).comp
    (P.toSplitPinning.baseChangeRootDatumEquiv (F := L))

/-- On characters, the root datum equivalence is the extension of characters
along the tower `F → K → L`. -/
theorem datum_weightMap (χ : characterLattice P.toSplitPinning.torus) :
    (datum (L := L) P).weightMap χ =
      StarActionFiniteStage.towerCharacterOf (algebraBaseMap F K) (algebraBaseMap K L) P.torus
        (algebraBaseMap F L) (algebraBaseMap_comp_algebraBaseMap F K L) χ :=
  rfl

omit [IsScalarTower F K L] [Algebra.IsAlgebraic K L] in
/-- Two automorphisms of `K` and `L` over `F` that agree on `K`. -/
theorem baseMap_comm (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[F] L)
    (h : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x)) :
    algebraBaseMap K L ≫ galoisBaseMap F K σ = galoisBaseMap F L τ ≫ algebraBaseMap K L := by
  unfold galoisBaseMap algebraBaseMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact (h x).symm

/-- If `τ ∈ Aut(L/F)` extends `σ ∈ Aut(K/F)`, the extension of characters
intertwines their Galois representations. -/
theorem datum_galoisRepresentation (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[F] L)
    (h : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x))
    (χ : characterLattice P.toSplitPinning.torus) :
    (datum (L := L) P).weightMap (characterLattice.galoisRepresentation F K P.torus σ χ) =
      characterLattice.galoisRepresentation F L (lift (L := L) P).torus τ
        ((datum (L := L) P).weightMap χ) := by
  rw [datum_weightMap, datum_weightMap, characterLattice.galoisRepresentation_apply,
    characterLattice.galoisRepresentation_apply]
  exact StarActionFiniteStage.towerCharacterOf_transport (algebraBaseMap F K) (algebraBaseMap K L)
    P.torus (algebraBaseMap F L) (algebraBaseMap_comp_algebraBaseMap F K L)
    (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) (galoisBaseMap F L τ)
    (galoisBaseMap_over F L τ) (baseMap_comm σ τ h) χ

/-- **Galois compatibility.** If `τ ∈ Aut(L/F)` extends `σ ∈ Aut(K/F)`, the
root datum equivalence intertwines their Galois actions on characters. -/
theorem datum_galoisAction [LocallyOfFiniteType G.X.hom] (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[F] L)
    (h : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x))
    (χ : characterLattice P.toSplitPinning.torus) :
    (datum (L := L) P).weightMap ((P.galoisAction σ).weightMap χ) =
      ((lift (L := L) P).galoisAction τ).weightMap ((datum (L := L) P).weightMap χ) := by
  rw [StarActionIndependence.galoisAction_weightMap_apply,
    StarActionIndependence.galoisAction_weightMap_apply]
  exact datum_galoisRepresentation P σ τ h χ

/-- The Galois actions on the two root data correspond. -/
theorem datum_comp_galoisAction [LocallyOfFiniteType G.X.hom] (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[F] L)
    (h : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x)) :
    (datum (L := L) P).comp (P.galoisAction σ) =
      ((lift (L := L) P).galoisAction τ).comp (datum (L := L) P) :=
  StarActionIndependence.equiv_ext_of_weightMap _ _ fun χ => datum_galoisAction P σ τ h χ

/-- The root datum equivalence keeps the root indices and the simple roots. -/
theorem datum_indexEquiv (a : P.rootIndex) : (datum (L := L) P).indexEquiv a = a :=
  rfl

theorem mem_base_support_iff (a : P.rootIndex) :
    a ∈ P.toSplitPinning.base.support ↔
      (datum (L := L) P).indexEquiv a ∈ (lift (L := L) P).toSplitPinning.base.support := by
  change _ ↔ a ∈ (torusTransportBase _ _ (P.toSplitPinning.baseChangeBase (F := L))).support
  rw [torusTransportBase_support, SplitPinning.baseChangeBase_support]

/-- The star actions on the two based root data correspond. -/
theorem datum_comp_starAction [LocallyOfFiniteType G.X.hom] (σ : K ≃ₐ[F] K) (τ : L ≃ₐ[F] L)
    (h : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x)) :
    (datum (L := L) P).comp (P.starAction σ).val =
      ((lift (L := L) P).starAction τ).val.comp (datum (L := L) P) :=
  StarActionFiniteStage.starAction_comp_of_weightMap_of_fields P (lift (L := L) P)
    (datum (L := L) P) (mem_base_support_iff P) σ τ (datum_galoisRepresentation P σ τ h)

end Lift

/-! ### Identifying `K` with the separable closure -/

section Separable

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K)

/-- `K` as a subfield of the separable closure, through `φ`. -/
abbrev fieldAlgebra : Algebra K (SeparableClosure F) := φ.symm.toRingHom.toAlgebra

theorem fieldTower :
    letI := fieldAlgebra φ
    IsScalarTower F K (SeparableClosure F) :=
  letI := fieldAlgebra φ
  IsScalarTower.of_algebraMap_eq fun x => (φ.symm.commutes x).symm

theorem fieldAlgebraic :
    letI := fieldAlgebra φ
    Algebra.IsAlgebraic K (SeparableClosure F) := by
  let := fieldAlgebra φ
  refine ⟨fun y => ?_⟩
  have hy : algebraMap K (SeparableClosure F) (φ y) = y := φ.symm_apply_apply y
  rw [← hy]
  exact isAlgebraic_algebraMap (φ y)

/-- The pinning over the separable closure attached to a pinning over `K`. -/
def sepPin (P : GaloisPinningData F K G) : GaloisPinningData F (SeparableClosure F) G :=
  letI := fieldAlgebra φ
  haveI := fieldTower φ
  haveI := fieldAlgebraic φ
  lift (L := SeparableClosure F) P

/-- The root datum equivalence from the pinning over `K`. -/
def sepDatum (P : GaloisPinningData F K G) : P.rootDatum.Equiv (sepPin φ P).rootDatum :=
  letI := fieldAlgebra φ
  haveI := fieldTower φ
  haveI := fieldAlgebraic φ
  datum (L := SeparableClosure F) P

/-- The Galois action of `τ` over the separable closure is that of the
conjugate automorphism of `K`. -/
theorem sepDatum_comp_galoisAction [LocallyOfFiniteType G.X.hom] (P : GaloisPinningData F K G)
    (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    (sepDatum φ P).comp (P.galoisAction ((φ.symm.trans τ).trans φ)) =
      ((sepPin φ P).galoisAction τ).comp (sepDatum φ P) := by
  let := fieldAlgebra φ
  have := fieldTower φ
  have := fieldAlgebraic φ
  exact datum_comp_galoisAction P _ τ fun x => (φ.symm_apply_apply _).symm

/-- The star action of `τ` over the separable closure is that of the
conjugate automorphism of `K`. -/
theorem sepDatum_comp_starAction [LocallyOfFiniteType G.X.hom] (P : GaloisPinningData F K G)
    (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    (sepDatum φ P).comp (P.starAction ((φ.symm.trans τ).trans φ)).val =
      ((sepPin φ P).starAction τ).val.comp (sepDatum φ P) := by
  let := fieldAlgebra φ
  have := fieldTower φ
  have := fieldAlgebraic φ
  exact datum_comp_starAction P _ τ fun x => (φ.symm_apply_apply _).symm

end Separable

end Langlands.Endoscopy.Weighted.SplittingFieldLift
