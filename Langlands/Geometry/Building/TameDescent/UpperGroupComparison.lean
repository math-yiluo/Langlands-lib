import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GeometricComponentFieldBaseChange
import Langlands.GroupScheme.Rational.RingEquivBaseChange
import Langlands.Geometry.Building.UnramifiedZeroTransport

/-! # Rational points in the common upper group for unramified descent -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.GaloisPointComparison

variable (k l L : Type u) [Field k] [Field l] [Field L]
  [Algebra k l] [Algebra k L] [Algebra l L] [IsScalarTower k l L]
  (G : GroupScheme (Spec (CommRingCat.of k)))

/-- Extension from the finite field commutes with the tower comparison. -/
theorem towerBaseChangeIso_map_extend (x : rationalPoints (baseChanged k l G)) :
    rationalPoints.map (towerBaseChangeIso k l L G).hom
        (rationalExtend l L (baseChanged k l G) x) =
      relativeRationalExtend k l L G x := by
  apply (baseChangeCoeffEquiv k L G).injective
  rw [baseChangeCoeffEquiv_towerBaseChangeIso, baseChangeCoeffEquiv_rationalExtend,
    coefficientBaseChangeEquiv_extend, coefficientBaseChangeEquiv_rationalCoeffEquiv,
    baseChangeCoeffEquiv_relativeRationalExtend]

/-- Extending an original rational point through an intermediate field agrees with
extending it directly. -/
theorem relativeRationalExtend_extend (x : rationalPoints G) :
    relativeRationalExtend k l L G (rationalExtend k l G x) = rationalExtend k L G x := by
  apply (baseChangeCoeffEquiv k L G).injective
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, relativeRationalExtend_fst, rationalExtend_fst,
    ← Category.assoc, baseMap_tower, baseChangeCoeffEquiv_left, rationalExtend_fst]

/-- The projection of a conjugated section to the original group is obtained by
precomposing with the coefficient automorphism on spectra. -/
theorem rationalConjugate_fst (σ : l ≃ₐ[k] l) (x : rationalPoints (baseChanged k l G)) :
    (rationalConjugate k l G σ x).left ≫ pullback.fst G.X.hom (baseMap k l) =
      galoisBaseMap k l σ ≫ (x.left ≫ pullback.fst G.X.hom (baseMap k l)) := by
  have h := congrArg (fun p => p.left) (baseChangeCoeffEquiv_rationalConjugate k l G σ x)
  rw [baseChangeCoeffEquiv_left] at h
  change (rationalConjugate k l G σ x).left ≫ pullback.fst G.X.hom (baseMap k l) =
    galoisBaseMap k l σ ≫ (baseChangeCoeffEquiv k l G x).left at h
  rwa [baseChangeCoeffEquiv_left] at h

/-- Relative extension intertwines any two coefficient automorphisms that commute
with the field map. -/
theorem relativeRationalExtend_conjugate_of_commutes
    (σ : l ≃ₐ[k] l) (τ : L ≃ₐ[k] L)
    (h : ∀ a : l, algebraMap l L (σ a) = τ (algebraMap l L a))
    (x : rationalPoints (baseChanged k l G)) :
    relativeRationalExtend k l L G (rationalConjugate k l G σ x) =
      rationalConjugate k L G τ (relativeRationalExtend k l L G x) := by
  have hs : baseMap l L ≫ galoisBaseMap k l σ = galoisBaseMap k L τ ≫ baseMap l L := by
    change Spec.map (CommRingCat.ofHom (algebraMap l L)) ≫
        Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap l L))
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : l →+* L => Spec.map (CommRingCat.ofHom f)) (RingHom.ext h)
  apply (baseChangeCoeffEquiv k L G).injective
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, baseChangeCoeffEquiv_left, relativeRationalExtend_fst,
    rationalConjugate_fst, rationalConjugate_fst, relativeRationalExtend_fst,
    ← Category.assoc, hs, Category.assoc]

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private theorem baseChange_map_bijective
    {L K : Type u} [Field L] [Field K] [Algebra L K]
    {H : GroupScheme (Spec (CommRingCat.of L))}
    {H' : GroupScheme (Spec (CommRingCat.of K))}
    (e : baseChanged L K H ≅ H') (h : Function.Bijective (algebraMap L K)) :
    Function.Bijective ((rationalPoints.map e.hom).comp (rationalExtend L K H)) := by
  have he : Function.Bijective (rationalPoints.map e.hom) := by
    let m : rationalPoints (baseChanged L K H) ≃* rationalPoints H' :=
      isoPointsEquiv e (Over.mk (𝟙 (Spec (CommRingCat.of K))))
    have hm : (m : rationalPoints (baseChanged L K H) → rationalPoints H') =
        rationalPoints.map e.hom :=
      funext fun x => (isoPointsEquiv_apply e _ x).trans (rationalPoints.map_apply e.hom x).symm
    rw [← hm]
    exact m.bijective
  change Function.Bijective ((rationalPoints.map e.hom) ∘ rationalExtend L K H)
  exact he.comp (rationalExtend_bijective_of_bijective L K H h)

variable (F l L K : Type u) [Field F] [Field l] [Field L] [Field K]
  [Algebra F l] [Algebra l L] [Algebra l K] [Algebra F K] [IsScalarTower F l K]
  [Algebra L K] [IsScalarTower l L K]
  (G : GroupScheme (Spec (CommRingCat.of F)))

/-- From the upper group over `l`, change coefficients into `K` and compose the
two pullback comparisons. -/
def upperGroupIso : baseChanged L K (baseChanged l L (baseChanged F l G)) ≅
    baseChanged F K G :=
  towerBaseChangeIso l L K (baseChanged F l G) ≪≫ towerBaseChangeIso F l K G

/-- The induced homomorphism on rational points of the two upper groups. -/
def upperGroupPointMap : rationalPoints (baseChanged l L (baseChanged F l G)) →*
    rationalPoints (baseChanged F K G) :=
  (rationalPoints.map (upperGroupIso F l L K G).hom).comp
    (rationalExtend L K (baseChanged l L (baseChanged F l G)))

private theorem upperGroupPointMap_eq (x : rationalPoints (baseChanged l L (baseChanged F l G))) :
    upperGroupPointMap F l L K G x =
      rationalPoints.map (towerBaseChangeIso F l K G).hom
        (relativeRationalExtend l L K (baseChanged F l G) x) := by
  change rationalPoints.map (upperGroupIso F l L K G).hom (rationalExtend L K _ x) = _
  rw [show (upperGroupIso F l L K G).hom =
      (towerBaseChangeIso l L K (baseChanged F l G)).hom ≫ (towerBaseChangeIso F l K G).hom
    from rfl, rationalPoints.map_comp_apply, towerBaseChangeIso_map_extend l L K (baseChanged F l G) x]

/-- A bijective upper field map induces an isomorphism of rational-point groups. -/
theorem upperGroupPointMap_bijective (h : Function.Bijective (algebraMap L K)) :
    Function.Bijective (upperGroupPointMap F l L K G) := by
  exact baseChange_map_bijective (upperGroupIso F l L K G) h

/-- The point map on the two upper groups agrees with the direct extension from `l`. -/
theorem upperGroupPointMap_extend (x : rationalPoints (baseChanged F l G)) :
    upperGroupPointMap F l L K G (rationalExtend l L (baseChanged F l G) x) =
      relativeRationalExtend F l K G x := by
  rw [upperGroupPointMap_eq F l L K G, relativeRationalExtend_extend l L K (baseChanged F l G) x,
    towerBaseChangeIso_map_extend F l K G x]

/-- The point map on the upper groups intertwines coefficient conjugation over `l`
with conjugation over `F` by the transported automorphism. -/
theorem upperGroupPointMap_conjugate (σ : L ≃ₐ[l] L) (τ : K ≃ₐ[l] K)
    (h : ∀ a : L, algebraMap L K (σ a) = τ (algebraMap L K a))
    (x : rationalPoints (baseChanged l L (baseChanged F l G))) :
    upperGroupPointMap F l L K G (rationalConjugate l L (baseChanged F l G) σ x) =
      rationalConjugate F K G (τ.restrictScalars F) (upperGroupPointMap F l L K G x) := by
  rw [upperGroupPointMap_eq F l L K G (rationalConjugate l L (baseChanged F l G) σ x),
    relativeRationalExtend_conjugate_of_commutes l L K (baseChanged F l G) σ τ h x,
    towerBaseChangeIso_conjugate F l K G τ, upperGroupPointMap_eq F l L K G x]

end Langlands.Geometry.Building
