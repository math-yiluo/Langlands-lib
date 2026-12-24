import Langlands.Ngo.Hitchin.Picard
import Langlands.Ngo.Hitchin.Jet
import Langlands.Ngo.Hitchin.LineTwistGroup
import Langlands.Ngo.Hitchin.GroupPowers
import Langlands.Ngo.Hitchin.SmoothNorm
import Langlands.Ngo.Local.CameralNormalization
import Langlands.Ngo.ToralQuotientProof

/-! # Smooth affine commutative group schemes and their restrictions to discs -/

noncomputable section
set_option autoImplicit false
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A commutative group scheme whose structure morphism is affine and smooth. -/
def IsSmoothAffineGroup {Y : Scheme.{u}} (G : CommGroupScheme Y) : Prop :=
  IsAffineHom G.toGrp.X.hom ∧ Smooth G.toGrp.X.hom

namespace IsSmoothAffineGroup

variable {Y Y' : Scheme.{u}} {G : CommGroupScheme Y}

/-- Base change preserves smooth affine commutative group schemes. -/
theorem baseChange (h : IsSmoothAffineGroup G) (f : Y' ⟶ Y) :
    IsSmoothAffineGroup ((CommGroupScheme.baseChange f).obj G) := by
  have : IsAffineHom G.toGrp.X.hom := h.1
  have : Smooth G.toGrp.X.hom := h.2
  exact ⟨MorphismProperty.pullback_snd (P := @IsAffineHom) G.toGrp.X.hom f inferInstance,
    inferInstanceAs (Smooth (pullback.snd G.toGrp.X.hom f))⟩

/-- Over an affine base the total space is affine. -/
theorem isAffine (h : IsSmoothAffineGroup G) [IsAffine Y] : IsAffine G.toGrp.X.left := by
  have : IsAffineHom G.toGrp.X.hom := h.1
  exact isAffine_of_isAffineHom G.toGrp.X.hom

/-- The restriction to an affine scheme, for instance to a completed disc, has an affine
total space and a smooth structure morphism. -/
theorem baseChange_affine (h : IsSmoothAffineGroup G) (f : Y' ⟶ Y) [IsAffine Y'] :
    IsAffine ((CommGroupScheme.baseChange f).obj G).toGrp.X.left ∧
      Smooth ((CommGroupScheme.baseChange f).obj G).toGrp.X.hom :=
  ⟨(h.baseChange f).isAffine, (h.baseChange f).2⟩

end IsSmoothAffineGroup

/-- The regular centralizer `J_a` pulled back along a parameter is smooth and affine
when the group on the base is. -/
theorem isSmoothAffineGroup_centralizer {B : Scheme.{u}} (X : Over B) {S : Over B}
    {C : Over X.left} {J : CommGroupScheme C.left} (a : Parameter X C S)
    (h : IsSmoothAffineGroup J) : IsSmoothAffineGroup (centralizer X J a) :=
  h.baseChange a.left

/-- The line twist of a smooth affine commutative group scheme is smooth and affine. -/
theorem GroupDilation.isSmoothAffineGroup_commGroup {Y : Scheme.{u}} {C : Over Y}
    {J : CommGroupScheme C.left} {δ : Dilation C} {σ : Dilation ((Over.map C.hom).obj J.toGrp.X)}
    (h : GroupDilation J.toGrp δ σ) {D : LineBundle Y} (E : LineTwist σ D) (T : LineTwist δ D)
    (hJ : IsSmoothAffineGroup J) : IsSmoothAffineGroup (h.commGroup E T) := by
  have : IsAffineHom J.toGrp.X.hom := hJ.1
  have : Smooth J.toGrp.X.hom := hJ.2
  exact ⟨inferInstanceAs (IsAffineHom (h.group E T).X.hom),
    inferInstanceAs (Smooth (h.group E T).X.hom)⟩

/-- A natural number invertible in a ring `R` is invertible in the global sections of every
scheme over `Spec R`. -/
theorem isUnit_natCast_of_over {R : CommRingCat.{u}} {S : Scheme.{u}} (p : S ⟶ Spec R)
    {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : Γ(S, ⊤)) := by
  have h := hn.map ((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom
  rwa [map_natCast] at h

namespace PowerCoordinates

/-- The fixed group of an action on a power of a smooth affine commutative group scheme is
smooth and affine when the order of the acting group is invertible. -/
theorem isSmoothAffineGroup_fixedGroup {S : Scheme.{u}} {J K V : CommGroupScheme S}
    {I : Type v} [Fintype I] {G : Type w} [Group G] [Fintype G]
    (U : PowerCoordinates J K I) (Q : PowerCoordinates K V G) (a : G →* End K)
    (hJ : IsSmoothAffineGroup J) (hn : IsUnit (Fintype.card G : Γ(S, ⊤))) :
    IsSmoothAffineGroup (Q.fixedGroup a) := by
  have : IsAffineHom J.toGrp.X.hom := hJ.1
  have : Smooth J.toGrp.X.hom := hJ.2
  have : IsAffineHom K.toGrp.X.hom := U.affine
  have : Smooth K.toGrp.X.hom := U.smooth
  have : IsAffineHom V.toGrp.X.hom := Q.affine
  have : Smooth V.toGrp.X.hom := Q.smooth
  exact ⟨inferInstance, Q.fixedGroup_smooth a hn⟩

end PowerCoordinates

end Langlands.Ngo.Hitchin

namespace Langlands.Ngo.Local

/-- The pulled-back cameral algebra of an arc is finite over the power series ring. -/
theorem cameralAlgebra_finite {K : Type u} [Field K] {I : Type v} {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : RootDatum I X Y} [Finite P.weylGroup] (a : toralInvariants K P →ₐ[K] PowerSeries K) :
    Module.Finite (PowerSeries K) (cameralAlgebra a) := by
  let := a.toRingHom.toAlgebra
  have : Module.Finite (toralInvariants K P) (toralAlgebra K X) := toralAlgebra_finite K X I Y P
  exact Module.Finite.base_change (toralInvariants K P) (PowerSeries K) (toralAlgebra K X)

end Langlands.Ngo.Local
