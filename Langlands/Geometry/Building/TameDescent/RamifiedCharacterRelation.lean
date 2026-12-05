import Langlands.Geometry.Building.TorusFiltration.GeometricTorusDifference
import Langlands.Geometry.Building.TameDescent.MaximalUnramifiedOrder
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Reductive.PinningScalarCoherence
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.Geometry.Building.KPLocalTorusCharacterFiltration
import Langlands.GroupScheme.Torus.SplittingDescentHelpers

/-! # The geometric character relation under a ramified scalar extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.GroupScheme.GaloisPointComparison

/-- A coefficient change acts on the underlying scheme morphism of an affine
point by the spectrum of the ring map. -/
private theorem affineMap_left' {k : Type u} [CommRing k]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (y : Lie.AffinePoints G A) :
    (Lie.affineMap G f y).left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ y.left := rfl

section Tower

variable (k L M : Type u) [Field k] [Field L] [Field M]
  [Algebra k L] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
  (S : CommGroupScheme (Spec (CommRingCat.of k)))

/-- The tower comparison of the iterated and the direct base change, for
commutative group schemes. -/
private def commTowerIso :
    (CommGroupScheme.baseChange (baseMap L M)).obj
        ((CommGroupScheme.baseChange (baseMap k L)).obj S) ≅
      (CommGroupScheme.baseChange (algebraBaseMap k M)).obj S :=
  CommGroupScheme.isoOfGroupIso (towerBaseChangeIso k L M S.toGrp)

private theorem groupHom_commTowerIso_hom :
    CommGroupScheme.groupHom (commTowerIso k L M S).hom =
      (towerBaseChangeIso k L M S.toGrp).hom := rfl

variable {A : Type u} [CommRing A] [Algebra M A]

/-- A point of the iterated base change, as a point of the direct one. -/
private def towerPoint (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap L M)).obj
      ((CommGroupScheme.baseChange (baseMap k L)).obj S)).toGrp A) :
    Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap k M)).obj S).toGrp A :=
  s ≫ (CommGroupScheme.groupHom (commTowerIso k L M S).hom).hom.hom

private theorem characterValue_towerPoint
    (ψ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k M)).obj S))
    (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap L M)).obj
      ((CommGroupScheme.baseChange (baseMap k L)).obj S)).toGrp A) :
    Lie.characterValue ((commTowerIso k L M S).hom ≫ ψ) s =
      Lie.characterValue ψ (towerPoint k L M S s) :=
  Lie.characterValue_comp (commTowerIso k L M S).hom ψ s

private theorem towerPoint_left (s : Lie.AffinePoints ((CommGroupScheme.baseChange
      (baseMap L M)).obj ((CommGroupScheme.baseChange (baseMap k L)).obj S)).toGrp A) :
    (towerPoint k L M S s).left ≫ pullback.fst S.toGrp.X.hom (algebraBaseMap k M) =
      s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp.X.hom
        (baseMap L M) ≫ pullback.fst S.toGrp.X.hom (baseMap k L) := by
  rw [towerPoint, Over.comp_left, Category.assoc, groupHom_commTowerIso_hom]
  exact congrArg (fun f => s.left ≫ f) (towerBaseChangeIso_hom_fst k L M S.toGrp)

private theorem originalPoint_left [Algebra k A] [IsScalarTower k M A]
    (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap L M)).obj
      ((CommGroupScheme.baseChange (baseMap k L)).obj S)).toGrp A) :
    (Lie.affineBaseChangeEquiv k M S.toGrp A (towerPoint k L M S s)).left =
      s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k L)).obj S).toGrp.X.hom
        (baseMap L M) ≫ pullback.fst S.toGrp.X.hom (baseMap k L) := by
  rw [Lie.affineBaseChangeEquiv_left]
  exact towerPoint_left k L M S s

end Tower

section Square

variable (k K Ω M : Type u) [Field k] [Field K] [Field Ω] [Field M]
  [Algebra k K] [Algebra k Ω] [Algebra K M] [Algebra Ω M] [Algebra k M]
  [IsScalarTower k K M] [IsScalarTower k Ω M]
  (S : CommGroupScheme (Spec (CommRingCat.of k)))

/-- Points of the two iterated base changes with the same original point have
the same image in the direct base change. -/
private theorem towerPoint_eq {A : Type u} [CommRing A] [Algebra M A]
    (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K M)).obj
      ((CommGroupScheme.baseChange (baseMap k K)).obj S)).toGrp A)
    (t : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap Ω M)).obj
      ((CommGroupScheme.baseChange (baseMap k Ω)).obj S)).toGrp A)
    (h : s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k K)).obj S).toGrp.X.hom
          (baseMap K M) ≫ pullback.fst S.toGrp.X.hom (baseMap k K) =
      t.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp.X.hom
          (baseMap Ω M) ≫ pullback.fst S.toGrp.X.hom (baseMap k Ω)) :
    towerPoint k K M S s = towerPoint k Ω M S t := by
  let _ : Algebra k A := Algebra.compHom A (algebraMap k M)
  have _ : IsScalarTower k M A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (Lie.affineBaseChangeEquiv k M S.toGrp A).injective
  apply Over.OverMorphism.ext
  rw [originalPoint_left, originalPoint_left]
  exact h

/-- A character of the iterated base change through `K` and a character of
`S_Ω` related through the direct base change have equal values on points with
the same original point. -/
private theorem characterValue_eq_of_fst
    (χ : characterLattice ((CommGroupScheme.baseChange (baseMap K M)).obj
      ((CommGroupScheme.baseChange (baseMap k K)).obj S)))
    (χ' : characterLattice ((CommGroupScheme.baseChange (baseMap k Ω)).obj S))
    (hχ : characterLattice.baseChange (algebraBaseMap Ω M)
        ((CommGroupScheme.baseChange (baseMap k Ω)).obj S) χ' =
      (commTowerIso k Ω M S).hom ≫ (commTowerIso k K M S).inv ≫ χ)
    {A : Type u} [CommRing A] [Algebra M A] [Algebra Ω A] [IsScalarTower Ω M A]
    (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K M)).obj
      ((CommGroupScheme.baseChange (baseMap k K)).obj S)).toGrp A)
    (t' : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap Ω M)).obj
      ((CommGroupScheme.baseChange (baseMap k Ω)).obj S)).toGrp A)
    (h : s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k K)).obj S).toGrp.X.hom
          (baseMap K M) ≫ pullback.fst S.toGrp.X.hom (baseMap k K) =
      t'.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp.X.hom
          (baseMap Ω M) ≫ pullback.fst S.toGrp.X.hom (baseMap k Ω)) :
    Lie.characterValue χ s = Lie.characterValue χ'
      (Lie.affineBaseChangeEquiv Ω M ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp
        A t') := by
  rw [← Lie.characterValue_baseChange, hχ, characterValue_towerPoint,
    ← towerPoint_eq k K Ω M S s t' h, ← characterValue_towerPoint, Iso.hom_inv_id_assoc]

omit [Algebra k M] [IsScalarTower k Ω M] in
/-- Characters of a split torus are base changes. -/
private theorem exists_baseChange_eq (T : CommGroupScheme (Spec (CommRingCat.of Ω)))
    (hT : IsSplitTorus T.toGrp)
    (ψ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap Ω M)).obj T)) :
    ∃ χ' : characterLattice T, characterLattice.baseChange (algebraBaseMap Ω M) T χ' = ψ :=
  (IsSplitTorus.characterLattice_baseChange_bijective (algebraBaseMap Ω M) T hT).surjective ψ

/-- Instance form of `exists_characterValue_eq_of_fieldSquare`. -/
private theorem exists_characterValue_eq_of_square
    (hS : IsSplitTorus ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp)
    (χ : characterLattice ((CommGroupScheme.baseChange (baseMap K M)).obj
      ((CommGroupScheme.baseChange (baseMap k K)).obj S))) :
    ∃ χ' : characterLattice ((CommGroupScheme.baseChange (baseMap k Ω)).obj S),
      ∀ {A : Type u} [CommRing A] [Algebra M A] [Algebra Ω A] [IsScalarTower Ω M A]
        (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K M)).obj
          ((CommGroupScheme.baseChange (baseMap k K)).obj S)).toGrp A)
        (t : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp A),
        s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k K)).obj S).toGrp.X.hom
            (baseMap K M) ≫ pullback.fst S.toGrp.X.hom (baseMap k K) =
          t.left ≫ pullback.fst S.toGrp.X.hom (baseMap k Ω) →
        Lie.characterValue χ s = Lie.characterValue χ' t := by
  obtain ⟨χ', hχ'⟩ := exists_baseChange_eq Ω M ((CommGroupScheme.baseChange (baseMap k Ω)).obj S)
    hS ((commTowerIso k Ω M S).hom ≫ (commTowerIso k K M S).inv ≫ χ)
  refine ⟨χ', fun {A} _ _ _ _ s t h => ?_⟩
  obtain ⟨t', rfl⟩ := (Lie.affineBaseChangeEquiv Ω M
    ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp A).surjective t
  rw [Lie.affineBaseChangeEquiv_left, Category.assoc] at h
  exact characterValue_eq_of_fst k K Ω M S χ χ' hχ' s t' h

end Square

/-- Let `k → K → M` and `k → Ω → M` be a commutative square of fields, with
`φ : Ω → M` the second map, and let `S` be a commutative group scheme over `k`
whose base change to `Ω` is a split torus. For every character `χ` of the
iterated base change `(S_K)_M` there is a character `χ'` of `S_Ω` with the
following property. If an `M`-point `s` of `(S_K)_M` and an `Ω`-point `t` of
`S_Ω` have the same image in `S`, then `χ(s) = φ(χ'(t))`; if a dual-number
point `s` over `M[ε]` and a dual-number point `t` over `Ω[ε]` have the same
image in `S`, then the `ε`-coefficients satisfy `χ(s)_ε = φ(χ'(t)_ε)`. -/
theorem exists_characterValue_eq_of_fieldSquare (k K Ω M : Type u) [Field k] [Field K]
    [Field Ω] [Field M] [Algebra k K] [Algebra k Ω] [Algebra K M] (φ : Ω →+* M)
    (hφ : ∀ a : k, φ (algebraMap k Ω a) = algebraMap K M (algebraMap k K a))
    (S : CommGroupScheme (Spec (CommRingCat.of k)))
    (hS : IsSplitTorus ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp)
    (χ : characterLattice ((CommGroupScheme.baseChange (baseMap K M)).obj
      ((CommGroupScheme.baseChange (baseMap k K)).obj S))) :
    ∃ χ' : characterLattice ((CommGroupScheme.baseChange (baseMap k Ω)).obj S),
      (∀ (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K M)).obj
          ((CommGroupScheme.baseChange (baseMap k K)).obj S)).toGrp M)
        (t : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp Ω),
        s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k K)).obj S).toGrp.X.hom
            (baseMap K M) ≫ pullback.fst S.toGrp.X.hom (baseMap k K) =
          Spec.map (CommRingCat.ofHom φ) ≫ t.left ≫ pullback.fst S.toGrp.X.hom (baseMap k Ω) →
        (Lie.characterValue χ s : M) = φ (Lie.characterValue χ' t : Ω)) ∧
      ∀ (s : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K M)).obj
          ((CommGroupScheme.baseChange (baseMap k K)).obj S)).toGrp (DualNumber M))
        (t : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap k Ω)).obj S).toGrp
          (DualNumber Ω)),
        s.left ≫ pullback.fst ((CommGroupScheme.baseChange (baseMap k K)).obj S).toGrp.X.hom
            (baseMap K M) ≫ pullback.fst S.toGrp.X.hom (baseMap k K) =
          Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap φ)) ≫ t.left ≫
            pullback.fst S.toGrp.X.hom (baseMap k Ω) →
        (Lie.characterValue χ s : DualNumber M).snd =
          φ (Lie.characterValue χ' t : DualNumber Ω).snd := by
  let _ : Algebra Ω M := φ.toAlgebra
  let _ : Algebra k M := (φ.comp (algebraMap k Ω)).toAlgebra
  have _ : IsScalarTower k Ω M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq hφ
  obtain ⟨χ', hχ'⟩ := exists_characterValue_eq_of_square k K Ω M S hS χ
  refine ⟨χ', fun s t h => ?_, fun s t h => ?_⟩
  · have h' := hχ' s (Lie.affineMap _ (Algebra.ofId Ω M) t)
      (by rw [h, affineMap_left', Category.assoc]; rfl)
    rw [h', CocharacterDatum.characterValue_affineMap]
    rfl
  · have h' := hχ' s (Lie.affineMap _ (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of Ω) (Algebra.ofId Ω M)) t)
      (by rw [h, affineMap_left', Category.assoc]; rfl)
    rw [h', CocharacterDatum.characterValue_affineMap]
    rfl

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section Generic

variable (F₀ : Type u) [Field F₀] [ValuativeRel F₀] [TopologicalSpace F₀]
  [IsNonarchimedeanLocalField F₀]
  (T₀ : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F₀))))

/-- The geometric point of a rational point lies over the original point. -/
private theorem torusGeometricPoint_fst (g₀ : rationalPoints T₀.toGrp) :
    (torusGeometricPoint F₀ T₀ g₀).left ≫ pullback.fst T₀.toGrp.X.hom
        (baseMap (inertiaFixedField F₀) (SeparableClosure F₀)) =
      baseMap (inertiaFixedField F₀) (SeparableClosure F₀) ≫ g₀.left := by
  have hp : (torusGeometricPoint F₀ T₀ g₀).left =
      (rationalExtend (inertiaFixedField F₀) (SeparableClosure F₀) T₀.toGrp g₀).left :=
    rationalCoeffEquiv_left _ _ _
  rw [hp]
  exact rationalExtend_fst _ _ T₀.toGrp g₀

private theorem torusGeometricPoint_fst_comp (g₀ : rationalPoints T₀.toGrp) {Z : Scheme.{u}}
    (q : T₀.toGrp.X.left ⟶ Z) :
    (torusGeometricPoint F₀ T₀ g₀).left ≫ pullback.fst T₀.toGrp.X.hom
        (baseMap (inertiaFixedField F₀) (SeparableClosure F₀)) ≫ q =
      baseMap (inertiaFixedField F₀) (SeparableClosure F₀) ≫ g₀.left ≫ q := by
  rw [← Category.assoc, torusGeometricPoint_fst F₀ T₀ g₀, Category.assoc]

variable [IsAffineHom T₀.toGrp.X.hom]

/-- The geometric tangent point of a Lie element lies over the coefficient
extension of the original dual-number point. -/
private theorem torusGeometricTangent_fst (X₀ : GenericLie (fixedFieldIntegers F₀) T₀.toGrp) :
    (torusGeometricTangent F₀ T₀ X₀).toMul.val.left ≫ pullback.fst T₀.toGrp.X.hom
        (baseMap (inertiaFixedField F₀) (SeparableClosure F₀)) =
      Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap
        (algebraMap (inertiaFixedField F₀) (SeparableClosure F₀)))) ≫
        (GenericLie.equiv (fixedFieldIntegers F₀) T₀.toGrp X₀).toMul.val.left := by
  have h : (Lie.affineBaseChangeEquiv (inertiaFixedField F₀) (SeparableClosure F₀) T₀.toGrp
        (DualNumber (SeparableClosure F₀)) (torusGeometricTangent F₀ T₀ X₀).toMul.val).left =
      (Lie.affineMap T₀.toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of (inertiaFixedField F₀))
        (Algebra.ofId (inertiaFixedField F₀) (SeparableClosure F₀)))
        (GenericLie.equiv (fixedFieldIntegers F₀) T₀.toGrp X₀).toMul.val).left :=
    congrArg (fun y : Lie.AffinePoints T₀.toGrp (DualNumber (SeparableClosure F₀)) => y.left)
      (congrArg (fun z : Additive (lieKernel T₀.toGrp (SeparableClosure F₀)) => z.toMul.val)
        ((Lie.kernelBaseChangeLinearEquiv (inertiaFixedField F₀) (SeparableClosure F₀)
          T₀.toGrp (SeparableClosure F₀)).apply_symm_apply
          (lieKernelMapLinear T₀.toGrp
            (Algebra.ofId (inertiaFixedField F₀) (SeparableClosure F₀))
            (GenericLie.equiv (fixedFieldIntegers F₀) T₀.toGrp X₀))))
  rw [Lie.affineBaseChangeEquiv_left, GroupScheme.GaloisPointComparison.affineMap_left'] at h
  exact h

private theorem torusGeometricTangent_fst_comp
    (X₀ : GenericLie (fixedFieldIntegers F₀) T₀.toGrp) {Z : Scheme.{u}}
    (q : T₀.toGrp.X.left ⟶ Z) :
    (torusGeometricTangent F₀ T₀ X₀).toMul.val.left ≫ pullback.fst T₀.toGrp.X.hom
        (baseMap (inertiaFixedField F₀) (SeparableClosure F₀)) ≫ q =
      Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap
        (algebraMap (inertiaFixedField F₀) (SeparableClosure F₀)))) ≫
        (GenericLie.equiv (fixedFieldIntegers F₀) T₀.toGrp X₀).toMul.val.left ≫ q := by
  rw [← Category.assoc, ← Category.assoc (Spec.map _)]
  exact congrArg (fun m => m ≫ q) (torusGeometricTangent_fst F₀ T₀ X₀)

omit [IsAffineHom T₀.toGrp.X.hom] in
/-- A torus over the maximal unramified extension splits over the separable
closure. -/
private theorem torus_sepClosure_split (hT₀ : IsTorus T₀.toGrp) :
    IsSplitTorus ((CommGroupScheme.baseChange
      (baseMap (inertiaFixedField F₀) (SeparableClosure F₀))).obj T₀).toGrp :=
  IsSplitTorus.baseChange_fieldTower (inertiaFixedField F₀)
    (localTorusSplittingData F₀ T₀ hT₀).L (SeparableClosure F₀) T₀.toGrp
    (localTorusSplittingData F₀ T₀ hT₀).splits

end Generic

section Extension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (T : CommGroupScheme (Spec (CommRingCat.of k)))

/-- The extension of a rational point lies over the original point. -/
private theorem extendPoint_fst (g : rationalPoints T.toGrp)
    (y : rationalPoints ((CommGroupScheme.baseChange (baseMap k K)).obj T).toGrp)
    (hy : y = rationalExtend k K T.toGrp g) :
    y.left ≫ pullback.fst T.toGrp.X.hom (baseMap k K) = baseMap k K ≫ g.left := by
  subst hy
  exact rationalExtend_fst k K T.toGrp g

/-- The base change of a Lie element lies over the coefficient extension of
the original dual-number point. -/
private theorem extendTangent_fst (R S : Type u) [CommRing R] [Algebra R k] [CommRing S]
    [Algebra S K] [IsAffineHom T.toGrp.X.hom] (X : GenericLie R T.toGrp)
    (y : GenericLie S ((CommGroupScheme.baseChange (baseMap k K)).obj T).toGrp)
    (hy : y = GenericLie.baseChangeMap R S K T.toGrp X) :
    (GenericLie.equiv S _ y).toMul.val.left ≫ pullback.fst T.toGrp.X.hom (baseMap k K) =
      Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap k K))) ≫
        (GenericLie.equiv R T.toGrp X).toMul.val.left := by
  subst hy
  exact Lie.kernelFieldExtension_val_fst_eq T.toGrp (GenericLie.equiv R T.toGrp X).toMul

end Extension

namespace MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]

local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L
local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "Ω" => SeparableClosure F
local notation "Ω'" => SeparableClosure L

private theorem sepClosure_algebraMap_comm (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (a : K) : j (algebraMap K Ω a) = algebraMap K' Ω' (algebraMap K K' a) := by
  rw [hj]
  exact (inertiaFixedFieldMap_coe F L j a).symm

private instance baseChange_isAffineHom (T : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom T.toGrp.X.hom] :
    IsAffineHom ((CommGroupScheme.baseChange (baseMap K K')).obj T).toGrp.X.hom := by
  change IsAffineHom (pullback.snd T.toGrp.X.hom (baseMap K K'))
  infer_instance

private theorem geometricPoint_fst (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (g : rationalPoints T.toGrp) :
    (torusGeometricPoint L ((CommGroupScheme.baseChange (baseMap K K')).obj T)
        (rationalExtend K K' T.toGrp g)).left ≫
      pullback.fst ((CommGroupScheme.baseChange (baseMap K K')).obj T).toGrp.X.hom
        (baseMap K' Ω') ≫ pullback.fst T.toGrp.X.hom (baseMap K K') =
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ (torusGeometricPoint F T g).left ≫
        pullback.fst T.toGrp.X.hom (baseMap K Ω) := by
  rw [torusGeometricPoint_fst_comp L ((CommGroupScheme.baseChange (baseMap K K')).obj T)
      (rationalExtend K K' T.toGrp g), extendPoint_fst T g _ rfl, torusGeometricPoint_fst F T g]
  have hr : CommRingCat.ofHom (algebraMap K K') ≫ CommRingCat.ofHom (algebraMap K' Ω') =
      CommRingCat.ofHom (algebraMap K Ω) ≫ CommRingCat.ofHom j.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (sepClosure_algebraMap_comm F L j hj a).symm
  have hs := congrArg Spec.map hr
  rw [Spec.map_comp, Spec.map_comp] at hs
  rw [← Category.assoc, ← Category.assoc, hs]

private theorem geometricTangent_fst (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffineHom T.toGrp.X.hom]
    (X : GenericLie O T.toGrp) :
    (torusGeometricTangent L ((CommGroupScheme.baseChange (baseMap K K')).obj T)
        (GenericLie.baseChangeMap O O' K' T.toGrp X)).toMul.val.left ≫
      pullback.fst ((CommGroupScheme.baseChange (baseMap K K')).obj T).toGrp.X.hom
        (baseMap K' Ω') ≫ pullback.fst T.toGrp.X.hom (baseMap K K') =
      Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap j.toRingHom)) ≫
        (torusGeometricTangent F T X).toMul.val.left ≫
          pullback.fst T.toGrp.X.hom (baseMap K Ω) := by
  refine (torusGeometricTangent_fst_comp L ((CommGroupScheme.baseChange (baseMap K K')).obj T)
      (GenericLie.baseChangeMap O O' K' T.toGrp X) _).trans ?_
  refine (congrArg (fun m => Spec.map (CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap
      (algebraMap K' Ω'))) ≫ m) (extendTangent_fst T O O' X _ rfl)).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => Spec.map (CommRingCat.ofHom
      (GeneralLinear.DualNumber.coefficientMap j.toRingHom)) ≫ m)
      (torusGeometricTangent_fst F T X)).symm
  have hr : CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap K K')) ≫
      CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap K' Ω')) =
      CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap (algebraMap K Ω)) ≫
        CommRingCat.ofHom (GeneralLinear.DualNumber.coefficientMap j.toRingHom) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    apply TrivSqZeroExt.ext
    · exact (sepClosure_algebraMap_comm F L j hj z.fst).symm
    · exact (sepClosure_algebraMap_comm F L j hj z.snd).symm
  have hs := congrArg Spec.map hr
  rw [Spec.map_comp, Spec.map_comp] at hs
  exact ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ _) hs)).trans
    (Category.assoc _ _ _)

omit [FiniteDimensional F L] [ValuativeExtension F L] in
private theorem characterDifference_eq (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (χ : characterLattice ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T)))
    (χ' : characterLattice ((CommGroupScheme.baseChange (baseMap K Ω)).obj T))
    (p : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T)).toGrp Ω')
    (p' : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K Ω)).obj T).toGrp Ω)
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T)).toGrp (DualNumber Ω'))
    (x' : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K Ω)).obj T).toGrp
      (DualNumber Ω))
    (hp : (Lie.characterValue χ p : Ω') = j.toRingHom (Lie.characterValue χ' p' : Ω))
    (hx : (Lie.characterValue χ x : DualNumber Ω').snd =
      j.toRingHom (Lie.characterValue χ' x' : DualNumber Ω).snd) :
    (Lie.characterValue χ p : Ω') - 1 - (Lie.characterValue χ x).val.snd =
      j ((Lie.characterValue χ' p' : Ω) - 1 - (Lie.characterValue χ' x').val.snd) := by
  rw [map_sub, map_sub, map_one]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) hp rfl) hx

omit [FiniteDimensional F L] in
private theorem characterDifference_depth {e : ℕ} (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) {s : ℝ≥0}
    (χ : characterLattice ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T)))
    (χ' : characterLattice ((CommGroupScheme.baseChange (baseMap K Ω)).obj T))
    (p : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T)).toGrp Ω')
    (p' : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K Ω)).obj T).toGrp Ω)
    (x : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T)).toGrp (DualNumber Ω'))
    (x' : Lie.AffinePoints ((CommGroupScheme.baseChange (baseMap K Ω)).obj T).toGrp
      (DualNumber Ω))
    (hp : (Lie.characterValue χ p : Ω') = j.toRingHom (Lie.characterValue χ' p' : Ω))
    (hx : (Lie.characterValue χ x : DualNumber Ω').snd =
      j.toRingHom (Lie.characterValue χ' x' : DualNumber Ω).snd)
    (h : ((s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F Ω
      ((Lie.characterValue χ' p' : Ω) - 1 - (Lie.characterValue χ' x').val.snd)) :
    ((((e : ℝ≥0) * s : ℝ≥0) : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation L Ω'
      ((Lie.characterValue χ p : Ω') - 1 - (Lie.characterValue χ x).val.snd) := by
  rw [characterDifference_eq F L j T χ χ' p p' x x' hp hx, NNReal.coe_mul, NNReal.coe_natCast]
  exact (sepClosure_addValuation_depth_iff F L j he he₀ _ (s : ℝ)).mpr h

private theorem sepClosure_algebraMap_comm' (hj : algebraMap K K' = inertiaFixedFieldMap F L j)
    (a : K) : j.toRingHom (algebraMap K Ω a) = algebraMap K' Ω' (algebraMap K K' a) :=
  sepClosure_algebraMap_comm F L j hj a

private theorem characterRelation_ramified_apply
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffineHom T.toGrp.X.hom]
    (hT : IsTorus T.toGrp) {s : ℝ≥0} {g : rationalPoints T.toGrp} {X : GenericLie O T.toGrp}
    (h : TorusMoyPrasadCharacterRelation F T s g X)
    (χ : characterLattice ((CommGroupScheme.baseChange (baseMap K' Ω')).obj
      ((CommGroupScheme.baseChange (baseMap K K')).obj T))) :
    ((((e : ℝ≥0) * s : ℝ≥0) : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation L Ω'
      ((Lie.characterValue χ (torusGeometricPoint L
          ((CommGroupScheme.baseChange (baseMap K K')).obj T) (rationalExtend K K' T.toGrp g)) :
          Ω') - 1 -
        (Lie.characterValue χ (torusGeometricTangent L
          ((CommGroupScheme.baseChange (baseMap K K')).obj T)
          (GenericLie.baseChangeMap O O' K' T.toGrp X)).toMul.val).val.snd) := by
  refine Exists.elim (GroupScheme.GaloisPointComparison.exists_characterValue_eq_of_fieldSquare
    K K' Ω Ω' j.toRingHom (fun a => sepClosure_algebraMap_comm' F L j hj a) T
    (torus_sepClosure_split F T hT) χ) (fun χ' hχ' => ?_)
  exact characterDifference_depth F L j he he₀ T χ χ' _ _ _ _
    (hχ'.1 _ _ (geometricPoint_fst F L j hj T g)) (hχ'.2 _ _ (geometricTangent_fst F L j hj T X))
    (h χ')

/-- The geometric first-order character relation for a torus `T` over the
maximal unramified extension `K` of `F` is carried to the maximal unramified
extension `K'` of a finite valued extension `L/F`: if it holds at depth `s`
for a rational point `g` and a Lie element `X`, it holds at depth `e·s` for
their base changes to `K'`, where `e` is the ramification index. -/
theorem torusMoyPrasadCharacterRelation_ramified
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffineHom T.toGrp.X.hom]
    (hT : IsTorus T.toGrp) {s : ℝ≥0} {g : rationalPoints T.toGrp} {X : GenericLie O T.toGrp}
    (h : TorusMoyPrasadCharacterRelation F T s g X) :
    TorusMoyPrasadCharacterRelation L ((CommGroupScheme.baseChange (baseMap K K')).obj T)
      ((e : ℝ≥0) * s) (rationalExtend K K' T.toGrp g)
      (GenericLie.baseChangeMap O O' K' T.toGrp X) := by
  intro χ
  exact characterRelation_ramified_apply F L j hj he he₀ T hT h χ

end MaximalUnramified

/-- The geometric first-order character relation of a torus over the maximal
unramified extension of `F`, at depth `s`, is carried to depth `e·s` over the
maximal unramified extension of a finite valued extension `L/F` of
ramification index `e`. The two separable closures are identified by an
isomorphism `j` over `L`, and the map of maximal unramified fields is the one
induced by `j`. -/
def RamifiedTorusCharacterRelationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension F L]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    [Algebra (inertiaFixedField F) (inertiaFixedField L)],
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ {e : ℕ}, IsRamificationIndex F L e → 0 < e →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      [IsAffineHom T.toGrp.X.hom], IsTorus T.toGrp →
      haveI : IsAffineHom ((CommGroupScheme.baseChange
          (baseMap (inertiaFixedField F) (inertiaFixedField L))).obj T).toGrp.X.hom := by
        change IsAffineHom (pullback.snd T.toGrp.X.hom
          (baseMap (inertiaFixedField F) (inertiaFixedField L)))
        infer_instance
      ∀ {s : ℝ≥0} {g : rationalPoints T.toGrp}
        {X : GenericLie (fixedFieldIntegers F) T.toGrp},
        TorusMoyPrasadCharacterRelation F T s g X →
        TorusMoyPrasadCharacterRelation L ((CommGroupScheme.baseChange
            (baseMap (inertiaFixedField F) (inertiaFixedField L))).obj T)
          ((e : ℝ≥0) * s) (rationalExtend (inertiaFixedField F) (inertiaFixedField L) T.toGrp g)
          (GenericLie.baseChangeMap (fixedFieldIntegers F) (fixedFieldIntegers L)
            (inertiaFixedField L) T.toGrp X)

theorem ramifiedTorusCharacterRelation : RamifiedTorusCharacterRelationStatement.{u} :=
  fun F _ _ _ _ L _ _ _ _ _ j _ hj _ he he₀ T _ hT _ _ _ h =>
    MaximalUnramified.torusMoyPrasadCharacterRelation_ramified F L j hj he he₀ T hT h

end Langlands.Geometry.Building
