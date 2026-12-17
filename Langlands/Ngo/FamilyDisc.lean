import Langlands.GroupScheme.Loop.Framed
import Langlands.Ngo.Hitchin.Jet
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Coordinate discs in affine families of curves -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.FamilyDisc

open GroupScheme.Loop Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (K : Type u) [Field K] [Algebra k K]
  (R : CommAlgCat.{u} k) {A B : CommAlgCat.{u} k}

/-- The test scheme of a coefficient algebra. -/
abbrev test := (algSpec (CommRingCat.of k)).obj (op R)

/-- The curve after extension of scalars to the test algebra. -/
abbrev curve := (family X (test R)).left

/-- The curve map induced by a change of coefficients. -/
abbrev curveMap (f : A ⟶ B) : curve X B ⟶ curve X A :=
  ((Over.pullback X.hom).map ((algSpec (CommRingCat.of k)).map f.op)).left

/-- Extend the residue field by the test algebra before forming power series. -/
abbrev coeff := CommAlgCat.of K (K ⊗[k] R)

/-- Functoriality in the test algebra, with the same residue field. -/
def coeffMap (f : A ⟶ B) : coeff K A ⟶ coeff K B :=
  CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id K K) f.hom)

/-- The structure map of the coordinate disc to the parameter scheme. -/
def toTest : (discSpec (k := CommRingCat.of K) (coeff K R)).left ⟶ (test R).left :=
  Spec.map (CommRingCat.ofHom (PowerSeries.C.comp
    (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)).toRingHom))

/-- The field extension defining the coordinate disc. -/
abbrev fieldMap := Spec.map (CommRingCat.ofHom (algebraMap k K))

variable {X K} (δ : FormalDisc X (fieldMap (k := k) K))

@[reassoc] lemma toCurve_over :
    δ.toCurve ≫ X.hom = Spec.map (CommRingCat.ofHom (PowerSeries.C (R := K))) ≫
      fieldMap (k := k) K := by
  change (δ.map ≫ pullback.snd _ _) ≫ X.hom = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, δ.over]
  rfl

private lemma compatible :
    toTest K R ≫ (test R).hom =
      ((discSpec (k := CommRingCat.of K) (coeff K R)).hom ≫ δ.toCurve) ≫ X.hom := by
  rw [Category.assoc, toCurve_over, ← Category.assoc]
  unfold toTest test discSpec fieldMap
  rw [algSpec_obj_hom, algSpec_obj_hom, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.C (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := R)
      (algebraMap k R a)) =
    PowerSeries.map (algebraMap K (K ⊗[k] R)) (PowerSeries.C (algebraMap k K a))
  rw [PowerSeries.map_C, AlgHom.commutes, IsScalarTower.algebraMap_apply k K (K ⊗[k] R)]

/-- The coordinate disc in the family over the test algebra. -/
def toFamily : (discSpec (k := CommRingCat.of K) (coeff K R)).left ⟶ curve X R :=
  pullback.lift (toTest K R) ((discSpec (k := CommRingCat.of K) (coeff K R)).hom ≫ δ.toCurve) (compatible R δ)

@[reassoc (attr := simp)] lemma toFamily_fst :
    toFamily R δ ≫ projection X (test R) = toTest K R := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma toFamily_snd :
    toFamily R δ ≫ (family X (test R)).hom = (discSpec (k := CommRingCat.of K) (coeff K R)).hom ≫ δ.toCurve :=
  pullback.lift_snd _ _ _

variable (f : A ⟶ B)

@[reassoc] lemma curveMap_fst :
    curveMap X f ≫ projection X (test A) =
      projection X (test B) ≫ ((algSpec (CommRingCat.of k)).map f.op).left :=
  pullback.lift_fst _ _ _

@[reassoc] lemma curveMap_snd :
    curveMap X f ≫ (family X (test A)).hom = (family X (test B)).hom :=
  Over.w _

variable (K)

@[reassoc] lemma toTest_naturality :
    (discSpecMap (k := CommRingCat.of K) (coeffMap K f)).left ≫ toTest K A =
      toTest K B ≫ ((algSpec (CommRingCat.of k)).map f.op).left := by
  unfold discSpecMap toTest
  rw [algSpec_map_left, algSpec_map_left, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.map (coeffMap K f).hom.toRingHom
      (PowerSeries.C ((1 : K) ⊗ₜ[k] a)) = PowerSeries.C ((1 : K) ⊗ₜ[k] (f.hom a))
  rw [PowerSeries.map_C]
  exact congrArg PowerSeries.C (Algebra.TensorProduct.map_tmul (AlgHom.id K K) f.hom 1 a)

variable {K}

/-- Coordinate change in the test algebra induces a commuting square over the family. -/
@[reassoc] lemma toFamily_naturality :
    (discSpecMap (k := CommRingCat.of K) (coeffMap K f)).left ≫ toFamily A δ =
      toFamily B δ ≫ curveMap X f := by
  apply pullback.hom_ext
  · change _ ≫ projection X (test A) = _ ≫ projection X (test A)
    rw [Category.assoc, toFamily_fst, toTest_naturality, Category.assoc, curveMap_fst,
      toFamily_fst_assoc]
  · change _ ≫ (family X (test A)).hom = _ ≫ (family X (test A)).hom
    rw [Category.assoc, toFamily_snd, ← Category.assoc, Over.w, Category.assoc,
      curveMap_snd, toFamily_snd]

/-- The zero section is the extension of the centre of the chosen disc. -/
lemma zero_toCurve :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := K ⊗[k] R))) ≫
      toFamily R δ ≫ (family X (test R)).hom =
    Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[k] R))) ≫ δ.point := by
  rw [toFamily_snd, ← Category.assoc]
  unfold FormalDisc.point discSpec
  conv_rhs => rw [← Category.assoc]
  rw [algSpec_obj_hom, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (· ≫ δ.toCurve)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change PowerSeries.constantCoeff (PowerSeries.map (algebraMap K (K ⊗[k] R)) a) =
    algebraMap K (K ⊗[k] R) (PowerSeries.constantCoeff a)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

end Langlands.Ngo.FamilyDisc
