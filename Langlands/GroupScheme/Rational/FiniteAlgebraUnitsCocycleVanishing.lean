import Langlands.Algebra.GaloisUnitHilbert90
import Langlands.Algebra.GaloisAlgebraDescent
import Langlands.GroupScheme.FiniteAlgebraUnitsWeilRestriction
import Langlands.GroupScheme.GaloisCocycle
import Langlands.GroupScheme.CocycleAffineRefinement
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingGaloisReduction
import Langlands.GroupScheme.SplitUnipotentTorsor.VectorRetract

/-! # Hilbert 90 for the group scheme of units of a finite algebra -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.FiniteAlgebraUnits

universe u

variable {k A L : Type u} [Field k] [Ring A] [Algebra k A] [Field L] [Algebra k L]

private def coefficientAut : (L ≃ₐ[k] L) →* RingAut (L ⊗[k] A) where
  toFun s := (Algebra.TensorProduct.congr s (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv
  map_one' := by
    change (Algebra.TensorProduct.congr AlgEquiv.refl AlgEquiv.refl).toRingEquiv = _
    rw [Algebra.TensorProduct.congr_refl]
    rfl
  map_mul' s t := by
    change (Algebra.TensorProduct.congr (t.trans s) (AlgEquiv.refl : A ≃ₐ[k] A)).toRingEquiv = _
    rw [show (AlgEquiv.refl : A ≃ₐ[k] A) = AlgEquiv.refl.trans AlgEquiv.refl from rfl,
      Algebra.TensorProduct.congr_trans]
    rfl

variable {d : ℕ} (b : Module.Basis (Fin d) k A)

/-- A cocycle of the actual unit group on a finite Galois field cover is a coboundary. -/
theorem isTrivial_of_galoisCover [Infinite k] [FiniteDimensional k L] [IsGalois k L]
    (ξ : Cocycle (groupScheme b) (GaloisCocycle.cover k L)) : ξ.IsTrivial := by
  let : Module.Finite k A := Module.Finite.of_basis b
  let e := affinePointsEquiv b (CommAlgCat.of k L)
  let c (s : L ≃ₐ[k] L) := e (GaloisCocycle.value ξ s)
  let S : Subgroup (L ≃ₐ[k] L) := ⊤
  have hact (s : L ≃ₐ[k] L) (x : (groupScheme b).affinePoints (CommAlgCat.of k L)) :
      e (GaloisPoint.conjugate k L (groupScheme b) s x) =
        Units.map (coefficientAut (A := A) s).toMonoidHom (e x) :=
    affinePointsEquiv_naturality b (CommAlgCat.ofHom s.toAlgHom) x
  have h₁ : c 1 = 1 := by
    change e (GaloisCocycle.value ξ 1) = 1
    rw [GaloisCocycle.value_one, map_one]
  have hmul (s t : L ≃ₐ[k] L) :
      c (s * t) = c s * Units.map (coefficientAut (A := A) s).toMonoidHom (c t) := by
    change e (GaloisCocycle.value ξ (s * t)) = _
    rw [GaloisCocycle.value_mul, map_mul, hact]
  obtain ⟨p, hp⟩ := Langlands.Algebra.exists_unit_coboundary S
    ((coefficientAut (A := A)).comp S.subtype)
    (fun s => Langlands.GaloisAlgebraDescent.coefficientConjugate_smul k L A s.val)
    (fun s => c s.val) h₁ (fun s t => hmul s.val t.val)
  refine (GaloisCocycle.isTrivial_iff ξ).mpr ⟨e.symm p, fun s => ?_⟩
  apply e.injective
  rw [map_mul, map_inv, hact, MulEquiv.apply_symm_apply]
  exact eq_mul_inv_of_mul_eq (hp ⟨s, Subgroup.mem_top s⟩)

/-- Over a field of characteristic zero, Hilbert 90 descends from a finite Galois
refinement to any finite field cover. -/
theorem isTrivial_of_fieldCover [CharZero k] [FiniteDimensional k L]
    (ξ : Cocycle (groupScheme b) (ringTest k L)) : ξ.IsTrivial := by
  obtain ⟨M, hM, hG, ⟨f⟩⟩ := exists_finite_galois_algHom k L
  let : FiniteDimensional k M := hM
  let : IsGalois k M := hG
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc k M
  let : Surjective (ringTest k M).hom := hs
  let : Flat (ringTest k M).hom := hf
  let : QuasiCompact (ringTest k M).hom := hq
  let : Surjective (GaloisCocycle.cover k M).hom := hs
  let : Flat (GaloisCocycle.cover k M).hom := hf
  let : QuasiCompact (GaloisCocycle.cover k M).hom := hq
  exact (isTrivial_of_galoisCover b (ξ.refine (ringTestMap k f))).of_refine_fpqcCover _

variable {K : Type u} [Field K] [Algebra k K] [Algebra K A] [IsScalarTower k K A]
  [FiniteDimensional k K] {m : ℕ} (c : Module.Basis (Fin m) K A)

include b in
/-- The Weil restriction of the unit group also has trivial cocycles on finite field covers.
In particular this gives the Hasse kernel condition for the restricted division group. -/
theorem isTrivial_weilRestriction_of_fieldCover [CharZero k] [FiniteDimensional k L]
    (ξ : Cocycle (AffineWeil.groupScheme k K (groupScheme c)) (ringTest k L)) : ξ.IsTrivial := by
  let iso := weilRestrictionIso k K A b c
  exact Cocycle.IsTrivial.of_map_retract iso.hom iso.inv iso.hom_inv_id
    (isTrivial_of_fieldCover b (ξ.map iso.hom))

/-- The vanishing of degree-one cocycles of a group scheme on finite field covers. -/
def HasTrivialFiniteFieldCocycles (k : Type u) [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k))) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L],
    ∀ ξ : Cocycle G (ringTest k L), ξ.IsTrivial

include b in
/-- The Weil restriction of the units of a finite algebra has vanishing on finite field
covers. -/
theorem hasTrivialFiniteFieldCocycles_weilRestriction [CharZero k] :
    HasTrivialFiniteFieldCocycles k (AffineWeil.groupScheme k K (groupScheme c)) :=
  fun _ _ _ _ ξ => isTrivial_weilRestriction_of_fieldCover b c ξ

end Langlands.GroupScheme.FiniteAlgebraUnits
