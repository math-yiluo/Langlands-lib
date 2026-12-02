import Langlands.Covering.BrylinskiDeligne.TorusK2AdelicCover
import Langlands.Geometry.Building.DescendedApartmentLinearPart
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.KTheory.MilnorK2Map

/-! # Change of field for the covers of the points of a split torus

For an extension of fields `K / F` and a split torus `T` over `F`, the base change `T_K` is a
split torus over `K` whose cocharacter lattice is identified with that of `T`. A bilinear form
on the cocharacter lattice of `T` is carried to `T_K`, and the tensor-symbol cover of `T(F)`
attached to a pairing on `Fˣ` maps to the tensor-symbol cover of `T_K(K)` attached to a
compatible pairing on `Kˣ`, over the scalar extension `T(F) → T_K(K)` of rational points. For
the universal symbols this is a homomorphism from the cover of `T(F)` by `K₂(F)` to the cover
of `T_K(K)` by `K₂(K)`, restricting to `K₂(F) → K₂(K)` on the kernels. -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.TorusSymbol

attribute [local instance] coefficientAction

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The base change to `K` of a commutative group scheme over `F`. -/
abbrev baseChangeTorus (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    CommGroupScheme (Spec (CommRingCat.of K)) :=
  (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T

variable {F} {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)

include hT in
/-- The base change of a split torus is a split torus. -/
theorem isSplitTorus_baseChangeTorus : IsSplitTorus (baseChangeTorus F K T).toGrp :=
  IsSplitTorus.baseChange (algebraBaseMap F K) hT

/-- The identification of the cocharacter lattice of a split torus with that of its base
change, as an isomorphism of `ℤ`-modules: a cocharacter goes to its base change. -/
def cocharacterBaseChange :
    cocharacterLattice T ≃ₗ[ℤ] cocharacterLattice (baseChangeTorus F K T) :=
  (cocharacterLattice.baseChangeEquiv (algebraBaseMap F K) T hT).toIntLinearEquiv

@[simp] theorem cocharacterBaseChange_apply (y : cocharacterLattice T) :
    cocharacterBaseChange K hT y = cocharacterLattice.baseChange (algebraBaseMap F K) T y :=
  rfl

/-- A bilinear form on the cocharacter lattice of `T`, carried to the cocharacter lattice of
the base change. -/
def baseChangeForm (D : cocharacterLattice T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ) :
    cocharacterLattice (baseChangeTorus F K T) →ₗ[ℤ]
      cocharacterLattice (baseChangeTorus F K T) →ₗ[ℤ] ℤ :=
  D.compl₁₂ (cocharacterBaseChange K hT).symm.toLinearMap
    (cocharacterBaseChange K hT).symm.toLinearMap

theorem baseChangeForm_apply (D : cocharacterLattice T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ)
    (y z : cocharacterLattice (baseChangeTorus F K T)) :
    baseChangeForm K hT D y z =
      D ((cocharacterBaseChange K hT).symm y) ((cocharacterBaseChange K hT).symm z) :=
  rfl

@[simp] theorem baseChangeForm_cocharacterBaseChange
    (D : cocharacterLattice T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ) (y z : cocharacterLattice T) :
    baseChangeForm K hT D (cocharacterBaseChange K hT y) (cocharacterBaseChange K hT z) =
      D y z := by
  rw [baseChangeForm_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The change of field `T(F) → T_K(K)` on the points of a split torus, defined on the
generators by `y(a) ↦ y_K(a)`. -/
def pointBaseChange : rationalPoints T.toGrp →* rationalPoints (baseChangeTorus F K T).toGrp :=
  pointMap (Units.map (algebraMap F K).toMonoidHom) (cocharacterBaseChange K hT).toLinearMap hT

@[simp] theorem pointBaseChange_cocharacterPoint (y : cocharacterLattice T) (a : Fˣ) :
    pointBaseChange K hT (cocharacterPoint y a) =
      cocharacterPoint (cocharacterBaseChange K hT y)
        (Units.map (algebraMap F K).toMonoidHom a) :=
  pointMap_cocharacterPoint _ _ hT y a

/-- **The change of field on points is the scalar extension of rational points.** -/
theorem pointBaseChange_eq_rationalExtend :
    pointBaseChange K hT = rationalExtend F K T.toGrp :=
  MonoidHom.eq_of_eqOn_dense (closure_cocharacterPoint_eq_top hT) (by
    rintro _ ⟨y, a, rfl⟩
    rw [pointBaseChange_cocharacterPoint]
    exact (Langlands.Geometry.Building.rationalExtend_cocharacterPoints F K T y a).symm)

theorem pointBaseChange_apply (x : rationalPoints T.toGrp) :
    pointBaseChange K hT x = rationalExtend F K T.toGrp x :=
  DFunLike.congr_fun (pointBaseChange_eq_rationalExtend K hT) x

/-- The change of field on the points of a split torus is injective. -/
theorem pointBaseChange_injective : Function.Injective (pointBaseChange K hT) :=
  pointMap_injective_of_linearEquiv hT (Units.map (algebraMap F K).toMonoidHom)
    (isSplitTorus_baseChangeTorus K hT) (Units.map_injective (algebraMap F K).injective)
    (cocharacterBaseChange K hT)

section Extension

variable {A : Type v} [CommGroup A] {A' : Type w} [CommGroup A']
  (D : cocharacterLattice T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ)
  (h : Fˣ →* Fˣ →* A) (h' : Kˣ →* Kˣ →* A') (θ : A →* A')
  (hθ : ∀ a b : Fˣ, h' (Units.map (algebraMap F K).toMonoidHom a)
    (Units.map (algebraMap F K).toMonoidHom b) = θ (h a b))

/-- **Change of field for the tensor-symbol cover.** If the pairing `h'` on `Kˣ` restricts on
`Fˣ` to the pairing `h` through `θ`, the cover of `T(F)` attached to `D` and `h` maps to the
cover of `T_K(K)` attached to the base change of `D` and `h'`. -/
def extensionBaseChange :
    Extension hT D h →*
      Extension (isSplitTorus_baseChangeTorus K hT) (baseChangeForm K hT D) h' :=
  extensionMap (Units.map (algebraMap F K).toMonoidHom) (cocharacterBaseChange K hT).toLinearMap
    hT (isSplitTorus_baseChangeTorus K hT) D h (baseChangeForm K hT D) h' θ
    (baseChangeForm_cocharacterBaseChange K hT D) hθ

/-- The change of field restricts to `θ` on the kernels. -/
@[simp] theorem extensionBaseChange_inclusion (a : A) :
    extensionBaseChange K hT D h h' θ hθ (inclusion hT D h a) =
      inclusion (isSplitTorus_baseChangeTorus K hT) (baseChangeForm K hT D) h' (θ a) :=
  extensionMap_inclusion _ _ hT _ D h _ h' θ _ hθ a

/-- The change of field of the covers lies over the scalar extension of rational points. -/
theorem projection_extensionBaseChange (t : Extension hT D h) :
    projection (isSplitTorus_baseChangeTorus K hT) (baseChangeForm K hT D) h'
        (extensionBaseChange K hT D h h' θ hθ t) =
      rationalExtend F K T.toGrp (projection hT D h t) :=
  pointBaseChange_apply K hT (projection hT D h t)

/-- The change of field carries the distinguished section to the distinguished section. -/
theorem extensionBaseChange_sectionMap (x : rationalPoints T.toGrp) :
    extensionBaseChange K hT D h h' θ hθ (sectionMap hT D h x) =
      sectionMap (isSplitTorus_baseChangeTorus K hT) (baseChangeForm K hT D) h'
        (rationalExtend F K T.toGrp x) := by
  rw [← pointBaseChange_apply K hT x]
  refine NormalizedTwoCocycle.Extension.ext ?_ rfl
  rw [extensionBaseChange, extensionMap_left]
  exact map_one θ

/-- The change of field of the covers is injective when `θ` is. -/
theorem extensionBaseChange_injective (hθinj : Function.Injective θ) :
    Function.Injective (extensionBaseChange K hT D h h' θ hθ) := by
  intro t t' htt'
  have hl := congrArg NormalizedTwoCocycle.Extension.left htt'
  have hr := congrArg NormalizedTwoCocycle.Extension.right htt'
  rw [extensionBaseChange, extensionMap_left, extensionMap_left] at hl
  exact NormalizedTwoCocycle.Extension.ext (hθinj hl) (pointBaseChange_injective K hT hr)

end Extension

end Langlands.GroupScheme.TorusSymbol

namespace Langlands.Covering.BrylinskiDeligne.TorusK2Cover

open Langlands.GroupScheme Langlands.KTheory

attribute [local instance] TorusSymbol.coefficientAction

variable {F : Type u} (K : Type u) [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)

/-- A quadratic form on the cocharacter lattice of `T`, carried to the cocharacter lattice of
the base change. -/
def baseChangeQuadraticForm (Q : QuadraticForm ℤ (cocharacterLattice T)) :
    QuadraticForm ℤ (cocharacterLattice (TorusSymbol.baseChangeTorus F K T)) :=
  Q.comp (TorusSymbol.cocharacterBaseChange K hT).symm.toLinearMap

@[simp] theorem baseChangeQuadraticForm_cocharacterBaseChange
    (Q : QuadraticForm ℤ (cocharacterLattice T)) (y : cocharacterLattice T) :
    baseChangeQuadraticForm K hT Q (TorusSymbol.cocharacterBaseChange K hT y) = Q y := by
  change Q ((TorusSymbol.cocharacterBaseChange K hT).symm
    (TorusSymbol.cocharacterBaseChange K hT y)) = Q y
  rw [LinearEquiv.symm_apply_apply]

variable {Q : QuadraticForm ℤ (cocharacterLattice T)} (D : Bisector Q)

/-- A bisector of `Q`, carried to a bisector of the base change of `Q`. -/
def baseChangeBisector : Bisector (baseChangeQuadraticForm K hT Q) where
  form := TorusSymbol.baseChangeForm K hT D.form
  diagonal y := D.diagonal ((TorusSymbol.cocharacterBaseChange K hT).symm y)

@[simp] theorem baseChangeBisector_form :
    (baseChangeBisector K hT D).form = TorusSymbol.baseChangeForm K hT D.form :=
  rfl

/-- **Change of field for the cover of a split torus by `K₂`.** The homomorphism from the
bisector cover of `T(F)` by `K₂(F)` to the bisector cover of `T_K(K)` by `K₂(K)` for the base
change of the bisector. -/
def baseChange :
    Extension hT D →*
      Extension (TorusSymbol.isSplitTorus_baseChangeTorus K hT) (baseChangeBisector K hT D) :=
  TorusSymbol.extensionBaseChange K hT D.form (MilnorK2.symbol F).toPairing
    (MilnorK2.symbol K).toPairing (MilnorK2.map (algebraMap F K)) fun _ _ => rfl

/-- On the kernels the change of field is the homomorphism `K₂(F) → K₂(K)`. -/
@[simp] theorem baseChange_inl (α : MilnorK2 F) :
    baseChange K hT D ((groupExtension hT D).inl α) =
      (groupExtension (TorusSymbol.isSplitTorus_baseChangeTorus K hT)
        (baseChangeBisector K hT D)).inl (MilnorK2.map (algebraMap F K) α) :=
  TorusSymbol.extensionBaseChange_inclusion K hT D.form _ _ _ _ α

/-- The change of field lies over the scalar extension `T(F) → T_K(K)` of rational points. -/
theorem rightHom_baseChange (t : Extension hT D) :
    (groupExtension (TorusSymbol.isSplitTorus_baseChangeTorus K hT)
        (baseChangeBisector K hT D)).rightHom (baseChange K hT D t) =
      GaloisPointComparison.rationalExtend F K T.toGrp ((groupExtension hT D).rightHom t) :=
  TorusSymbol.projection_extensionBaseChange K hT D.form _ _ _ _ t

/-- The change of field carries the distinguished section to the distinguished section. -/
theorem baseChange_sectionMap (x : rationalPoints T.toGrp) :
    baseChange K hT D (sectionMap hT D x) =
      sectionMap (TorusSymbol.isSplitTorus_baseChangeTorus K hT) (baseChangeBisector K hT D)
        (GaloisPointComparison.rationalExtend F K T.toGrp x) :=
  TorusSymbol.extensionBaseChange_sectionMap K hT D.form _ _ _ _ x

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
