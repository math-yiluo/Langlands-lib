import Langlands.GroupScheme.RelativeLevi.BlockPointDiagram
import Langlands.GroupScheme.Rational.SemigroupIntersectionGeometry
import Langlands.GroupScheme.Descent.EtaleReflection
import Langlands.GroupScheme.Torus.RelativeDescent
import Langlands.GroupScheme.RelativeLevi.BorelTransport

/-! # Étale descent of a Borel pair in block coordinates -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace BlockPointModel

open Langlands.GroupScheme.GeneralLinear BlockCoordinates

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {R : CommRingCat.{u}}
  {G H : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}
  {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
  (C : Diagram J n (T := T) t p δ)

include C in
/-- The diagonal inclusion is closed as a diagonal block Levi inside the general linear group. -/
theorem Diagram.diagonal_closed (ht : Mono t.hom.hom) : IsClosedSubgroup t := by
  have := C.model.mono
  have h : (blockLevi (Index J n) R (regular J n)).IsRepresentedBy (t ≫ C.model.hom) :=
    ⟨by rw [Grp.comp_hom_hom]; infer_instance, C.model.range_diagonal C.diagonal⟩
  exact IsClosedSubgroup.of_comp C.model.closed
    (h.isClosedSubgroup (isRepresentedBy_blockLevi _ _ _) (isClosedSubgroup_blockLeviHom _ _ _))

include C in
/-- The triangular inclusion is closed by pullback of a general linear parabolic. -/
theorem Diagram.triangular_closed (hp : Mono p.hom.hom) : IsClosedSubgroup p := by
  have h : ((blockParabolic (Index J n) R (regular J n)).comap C.model.hom).IsRepresentedBy p :=
    ⟨hp, C.model.range_triangular C.triangular⟩
  have hc := isClosedSubgroup_blockParabolicHom (Index J n) R (regular J n)
  exact h.isClosedSubgroup
    ((isRepresentedBy_blockParabolic _ _ _).comap_subgroupIntersectionFst hc C.model.hom)
    (isClosedSubgroup_subgroupIntersectionFst C.model.hom hc)

/-- The block presentation follows from the point tests and monicity. -/
def Diagram.presentation (ht : Mono t.hom.hom) (hp : Mono p.hom.hom) : BlockPresentation t p :=
  C.model.presentation (C.diagonal_closed ht) (C.triangular_closed hp) C.diagonal C.triangular

end BlockPointModel

variable {S : Scheme.{u}} {G H : GroupScheme S} {T : CommGroupScheme S}
  {t : T.toGrp ⟶ G} {p : H ⟶ G}

/-- Relative properties of the two inclusions obtained from a split block presentation. -/
def IsBlockBorelPair (t : T.toGrp ⟶ G) (p : H ⟶ G) : Prop :=
  IsReductive G ∧ IsClosedSubgroup t ∧ IsClosedSubgroup p ∧ RelativeTorus.IsTorus T.toGrp ∧
    IsFibrewiseMaximalTorus (T := T) t ∧ IsRelativeBorelSubgroup p

/-- A split block presentation over an étale cover suffices for the relative properties. -/
theorem IsBlockBorelPair.of_presentation {R : CommRingCat.{u}} (b : Spec R ⟶ S)
    [Etale b] [Surjective b]
    (D : BlockPresentation (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map t) ((GroupScheme.baseChange b).map p)) :
    IsBlockBorelPair (T := T) t p := by
  have hG := IsReductive.of_baseChange_of_etale b D.reductive
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have ht := IsClosedSubgroup.of_baseChange_of_etale b D.torus_closed
  have hp := IsClosedSubgroup.of_baseChange_of_etale b D.triangular_closed
  exact ⟨hG, ht, hp, RelativeTorus.IsTorus.of_baseChange_of_etale b
    (RelativeTorus.IsTorus.of_isSplitTorus D.split),
    IsFibrewiseMaximalTorus.of_baseChange b ht D.maximal,
    IsRelativeBorelSubgroup.of_baseChange_of_etale b hp D.borel⟩

/-- In particular, both generic and residue field points give geometric Borel pairs. -/
theorem IsBlockBorelPair.fieldPoint (h : IsBlockBorelPair (T := T) t p)
    {k : Type u} [Field k] (b : Spec (CommRingCat.of k) ⟶ S) :
    IsGeometricBorelSubgroup ((GroupScheme.baseChange b).map p) ∧
    IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T) ((GroupScheme.baseChange b).map t) := by
  obtain ⟨hG, -, -, -, ht, hp⟩ := h
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  exact ⟨hp.fieldPoint hG b, ht.fieldPoint b⟩

end Langlands.GroupScheme
