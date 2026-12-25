import Langlands.Endoscopy.Weighted.DiagramRationalPinning
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof

/-! # Choosing rational root vectors on the prescribed chamber -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- Restrict the given Galois action to the simple roots, then choose the
root-line trivializations for this action on the original torus. -/
theorem diagramRationalPinning : DiagramRationalPinningStatement.{u} := by
  intro F K _ _ _ _ _ D _ _ d hd
  let p := d.toSplitPinning
  have hb (σ : K ≃ₐ[F] K) : d.galoisAction σ ∈ p.basedRootDatumAut := by
    rw [hd]
    exact (d.starAction σ).property
  let ρ : (K ≃ₐ[F] K) →* Equiv.Perm p.base.support :=
    { toFun := fun σ => (d.galoisAction σ).indexEquiv.subtypeEquiv (hb σ)
      map_one' := by
        ext i
        change (d.galoisAction 1).indexEquiv i = i.val
        rw [map_one]
        rfl
      map_mul' := by
        intro σ τ
        ext i
        change (d.galoisAction (σ * τ)).indexEquiv i =
          (d.galoisAction σ).indexEquiv ((d.galoisAction τ).indexEquiv i)
        rw [map_mul]
        rfl }
  have hroot (σ : K ≃ₐ[F] K) (a : p.base.support) :
      characterLattice.galoisRepresentation F K d.torus σ (p.rootDatum.root a) =
        p.rootDatum.root (ρ σ a) :=
    (d.galoisAction σ).root_weightMap_apply _ _ a.val
  let e := Iso.refl p.torus
  have he (χ : characterLattice p.torus) : characterLattice.congr e χ = χ := by
    rw [characterLattice.congr_apply, show e.inv = 𝟙 _ from rfl, Category.id_comp]
  have hi : p.inclusion = CommGroupScheme.groupHom e.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion :=
    (Category.id_comp _).symm
  have hr (σ : K ≃ₐ[F] K) (a : p.base.support) :
      characterLattice.congr e (p.rootDatum.root (ρ σ a)) =
        characterLattice.galoisRepresentation F K d.torus σ
          (characterLattice.congr e (p.rootDatum.root a)) := by
    rw [he, he, hroot]
  exact ⟨SplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType
    F K p d.inclusion e hi ρ hr, fun σ a => ⟨ρ σ a, hroot σ a,
      SplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType_galois
        F K p d.inclusion e hi ρ hr σ a⟩⟩

end Langlands.Endoscopy.Weighted
