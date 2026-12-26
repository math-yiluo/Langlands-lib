import Langlands.Endoscopy.Rigid.Global.TorusFamily

/-! # The sum obstruction for a family of local rigid torus classes

Transport of the bottom row of Kaletha, *Global rigid inner forms*,
Corollary 3.7.4 along the vertical isomorphisms of the torus diagram.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {W : LocalExtensions F} (hW : W.IsCanonical) {X : TorusObject F} (hX : IsTorusPair X)

local notation "C" => torusCoefficients (AlgebraicClosure F) X.q
local notation "P₀" => absoluteSystem ιF

/-- Convert the local rigid classes to cocharacters, project each to the
quotient by the full augmentation and sum. -/
def torusObstruction : DirectSum (Place F) (LocalTorusClasses W X) →+
    YbarPlusTor (K := AlgebraicClosure F) X.q :=
  (torusObstructionEquiv (AlgebraicClosure F) X.q).toAddEquiv.toAddMonoidHom.comp
    (((P₀).sumMap C).toAddMonoidHom.comp (torusSumEquiv ιF hW hX).symm.toAddMonoidHom)

theorem torusObstruction_sumEquiv (x : (P₀).LocalFamily C) :
    torusObstruction ιF hW hX (torusSumEquiv ιF hW hX x) =
      torusObstructionEquiv (AlgebraicClosure F) X.q ((P₀).sumMap C x) :=
  congrArg (fun y => torusObstructionEquiv (AlgebraicClosure F) X.q ((P₀).sumMap C y))
    ((torusSumEquiv ιF hW hX).symm_apply_apply x)

variable {ιF} {E : PExtension ιF} (I : TorusFamily E)

/-- Transport the family of orbit sums to cohomology. -/
def TorusFamily.total : Additive (SchemeRigidH1 X.z E) →+
    DirectSum (Place F) (LocalTorusClasses W X) :=
  (torusSumEquiv ιF hW hX).toAddMonoidHom.comp
    (((P₀).localizations C).toAddMonoidHom.comp (I X hX).symm.toAddMonoidHom)

theorem TorusFamily.total_apply (x : TorusPlusTor ιF X.q) :
    I.total hW hX (I X hX x) = torusSumEquiv ιF hW hX ((P₀).localizations C x) :=
  congrArg (fun y => torusSumEquiv ιF hW hX ((P₀).localizations C y))
    ((I X hX).symm_apply_apply x)

theorem TorusFamily.obstruction_total (x : Additive (SchemeRigidH1 X.z E)) :
    torusObstruction ιF hW hX (I.total hW hX x) = 0 := by
  obtain ⟨y, rfl⟩ := (I X hX).surjective x
  rw [I.total_apply, torusObstruction_sumEquiv, (P₀).sumMap_localizations]
  exact LinearEquiv.map_zero _

theorem TorusFamily.obstruction_eq_zero_iff (hexact : CocharacterExactStatement.{u, u})
    (y : DirectSum (Place F) (LocalTorusClasses W X)) :
    torusObstruction ιF hW hX y = 0 ↔ ∃ x, I.total hW hX x = y := by
  obtain ⟨z, rfl⟩ := (torusSumEquiv ιF hW hX).surjective y
  rw [torusObstruction_sumEquiv, LinearEquiv.map_eq_zero_iff,
    torus_localizations_iff ιF hexact X.q hX.global.isTorus_bar]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, I.total_apply hW hX x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := (I X hX).surjective x
    exact ⟨a, (torusSumEquiv ιF hW hX).injective ((I.total_apply hW hX a).symm.trans hx)⟩

variable {I} (hI : I.Localizes) (L : ∀ v, LocalizingMap v E (W v))

include hI in
theorem TorusFamily.Localizes.total_apply (x : SchemeRigidH1 X.z E) (v : Place F) :
    (I.total hW hX (Additive.ofMul x) v).toMul = schemeLocalization X.z (L v) x := by
  have he := hI.apply hW v hX (L v) ((I X hX).symm (Additive.ofMul x))
  rw [(I X hX).apply_symm_apply] at he
  exact he

include hI hW hX in
theorem TorusFamily.Localizes.finite_support (x : SchemeRigidH1 X.z E) :
    {v | schemeLocalization X.z (L v) x ≠ 1}.Finite := by
  refine (DFinsupp.finite_support (I.total hW hX (Additive.ofMul x))).subset fun v hv he => hv ?_
  exact (hI.total_apply hW hX L x v).symm.trans (congrArg Additive.toMul he)

include hI in
theorem TorusFamily.Localizes.image_iff (hexact : CocharacterExactStatement.{u, u})
    (y : DirectSum (Place F) (LocalTorusClasses W X)) :
    torusObstruction ιF hW hX y = 0 ↔
      ∃ x : SchemeRigidH1 X.z E, ∀ v, schemeLocalization X.z (L v) x = (y v).toMul := by
  rw [I.obstruction_eq_zero_iff hW hX hexact]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.toMul, fun v => (hI.total_apply hW hX L x.toMul v).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨Additive.ofMul x, DirectSum.ext fun v => Additive.toMul.injective
      ((hI.total_apply hW hX L x v).trans (hx v))⟩

end Langlands.Endoscopy.Rigid.Global
