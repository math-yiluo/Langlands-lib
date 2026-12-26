import Langlands.Endoscopy.Weighted.FacetChamberStatement
import Langlands.Endoscopy.Weighted.FacetFaceParabolic
import Langlands.Endoscopy.Weighted.FacetSplitApartmentProof
import Langlands.Endoscopy.Weighted.SplittingAtZeroProof
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof

/-! # Relative splitting of the Arthur hull weight at a special base point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000

namespace Inherited

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t : Transport R k} {v₀ : ToralPoint D ℚ} {W : Words I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {Y : Inherited t S W v₀ e P}

/-- Equip a root parabolic with the local data for the weight. Use schematic
closure of its Levi in the given ambient model to realize the intersection
of the compact subgroup with the Levi. -/
theorem RootParabolic.nonempty_parabolic (X : Y.RootParabolic T q) (he : t.Invariant e) :
    Nonempty (Y.Parabolic T q) := by
  obtain ⟨L, a, ha⟩ := subsystemChart Y.realizes X.subsystem
  obtain ⟨s, hs, hl⟩ := subsystemTransportStatement Y.realizes ha
  let l := a.hom ≫ X.l
  have hlevi : IsRationalLeviSubgroup l := X.levi.iso_comp a
  have hrest : Y.C.Restricts L X.subsystem.subset (l ≫ X.p) := by
    rw [show l ≫ X.p = a.hom ≫ X.l ≫ X.p from Category.assoc _ _ _]
    exact ha
  have hle : SubgroupFunctor.range Y.i ≤ SubgroupFunctor.range (l ≫ X.p) := by
    rw [show l ≫ X.p = a.hom ≫ X.l ≫ X.p from Category.assoc _ _ _,
      SubgroupFunctor.range_iso_comp]
    exact X.le
  have hrep : (SubgroupFunctor.range (l ≫ X.p)).IsRepresentedBy (l ≫ X.p) :=
    ⟨hrest.closed.mono_overHom, rfl⟩
  let j := hrep.factorHom Y.i hle
  have hj : j ≫ l ≫ X.p = Y.i := hrep.factorHom_comp Y.i hle
  have hm := hrest.of_comp Y.levi X.contains hj
  obtain ⟨M, φ, hφ⟩ := integralModelSchematicClosure _ F _ Y.base.model _ (l ≫ X.p) hrest.closed
  obtain ⟨U, u, hu, _⟩ := X.levi.exists_unipotentRadical
  have : IsAffineHom U.X.hom := hu.1.isClosedSubgroup.isAffineHom
  have : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have : Smooth U.X.hom := hu.1.smooth
  exact ⟨{
    contains := X.contains
    sub := X.subsystem.subset
    roots := X.roots
    L := L
    j := j
    l := l ≫ X.p
    inclusion := hj
    restricts := hrest
    retains := hm
    Q := Y.parabolics.enlarge Y.C.redG X.p l X.parabolic hlevi hle
    affineQ := X.affineQ
    lie := X.lie
    U := U
    u := u
    radical := hu.1
    model := M
    compact := hφ.integralPoints_eq_comap
    height := bijective_eval_of_retains (Y := Y) he hs hl hm
  }⟩

end Inherited

/-- Each face inside a Levi has a rational parabolic with the required
compact subgroup and height coordinates. -/
theorem faceParabolicStatement : FaceParabolicStatement.{i,x,y,r,u,w} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ N _ _ he _ Y T q J h hh _
  exact (J.faceRootParabolic h hh).nonempty_parabolic he

/-- Relative splitting with common face indices and kernels in the two fields. -/
theorem faceSplittingStatement : FaceSplittingStatement.{i,x,y,r,u,u',w} :=
  faceSplitting_of_faceParabolic splittingAtZero
    (rootSet_of_splitApartment splitApartmentStatement)
    faceParabolicStatement faceParabolicStatement

end Langlands.Endoscopy.Weighted.Facet
