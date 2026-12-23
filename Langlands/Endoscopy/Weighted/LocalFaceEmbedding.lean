import Langlands.Endoscopy.Weighted.LocalFaceIsoRadicals
import Langlands.Endoscopy.Weighted.GeometricClassIso

/-! # Face identifications from embeddings and stable classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie LeviDescentActual
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) {e : V ≃ₗ[ℝ] RealCocharacters D}
    (C' : LocalLevi π ρ' S') {e' : V ≃ₗ[ℝ] RealCocharacters D'}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)

namespace LocalLevi

/-- An embedding onto the centralizer, respecting integral points, integral
Lie lattices and the specified inclusions of the base Levis. -/
structure FaceEmbedding where
  j : C'.G ⟶ C.G
  rep : (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy j
  unit : ∀ k, k ∈ C'.B.integralPoints ↔ rationalPoints.map j k ∈ C.B.integralPoints
  lattice : ∀ z : Space C'.G, z ∈ RationalLie.lattice C'.B ↔
    Lie.targetMapLinear j F z ∈ RationalLie.lattice C.B
  levi : C.M ≅ C'.M
  comp : levi.hom ≫ C'.i ≫ j = C.i

namespace FaceEmbedding
variable {C C' ν} (J : C.FaceEmbedding C' ν)
local notation "λ₀" => C.modelVector h ν
local notation "L₀" => C.B.cellLevi (λ₀)
local notation "ι₀" => C.B.cellLeviHom (λ₀)

include J in
theorem exists_iso : ∃ f : (L₀) ≅ C'.G, f.hom ≫ J.j = (ι₀) := by
  have hc := C.B.isRepresentedBy_cellLeviHom (λ₀)
  rw [C.generic_modelVector] at hc
  exact ⟨hc.isoOfIsRepresentedBy J.rep, hc.isoOfIsRepresentedBy_hom_comp J.rep⟩

def iso : (L₀) ≅ C'.G := (J.exists_iso h).choose

theorem iso_comp : (J.iso h).hom ≫ J.j = (ι₀) := (J.exists_iso h).choose_spec

theorem inv_comp : (J.iso h).inv ≫ (ι₀) = J.j := by
  rw [← J.iso_comp h, Iso.inv_hom_id_assoc]

variable (hs : S ⊆ (C.direction ν).zeros)

theorem base_comp : C.faceMap h ν hs ≫ (J.iso h).hom = J.levi.hom ≫ C'.i := by
  apply J.rep.hom_ext
  rw [Category.assoc, J.iso_comp, C.faceMap_comp, Category.assoc, J.comp]

variable {U} {U' : LocalLieFamily C' e'} {b : RegularParameter π ρ S}
    {b' : RegularParameter π ρ' S'}
    (ho : GeometricLie.Correspond (SeparableClosure F) J.levi (U.y b) (U'.y b'))

/-- Transport rational classes and choose a rational correction for each pair
of representatives using a single geometric conjugacy of base vectors. -/
def faceIso : U.FaceIso h ν hs b U' b' where
  iso := J.iso h
  unit := by
    ext k
    change rationalPoints.map (J.iso h).hom k ∈ C'.B.integralPoints ↔
      rationalPoints.map (ι₀) k ∈ C.B.integralPoints
    rw [J.unit]
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, J.iso_comp]
  lattice z := by
    rw [J.lattice, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, J.iso_comp]
  classes := ho.equiv (U.orbit b).A (U'.orbit b').A
  r c := (ho.correction (U.orbit b).A (U'.orbit b').A c).choose
  point c := by
    let x := GeometricLie.endpoint (SeparableClosure F) C.M (U.y b) ((U.orbit b).A.repr c)
    let m := (ho.correction (U.orbit b).A (U'.orbit b').A c).choose
    change rationalPoints.map C'.i m • Lie.targetMapLinear (J.iso h).hom F
      (Lie.targetMapLinear (C.faceMap h ν hs) F x) =
      Lie.targetMapLinear C'.i F (GeometricLie.endpoint (SeparableClosure F) C'.M
        (U'.y b') ((U'.orbit b').A.repr (ho.classMap (U.orbit b).A c)))
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, J.base_comp,
      Lie.targetMapLinear_comp, LinearMap.comp_apply, ← GeometricLie.target_smul]
    exact congrArg (Lie.targetMapLinear C'.i F)
      (ho.correction (U.orbit b).A (U'.orbit b').A c).choose_spec

theorem embedding_eq : (J.faceIso h hs ho).embedding = J.j := J.inv_comp h

theorem levi_inv_comp : J.levi.inv ≫ C.i = C'.i ≫ J.j := by
  rw [← J.comp, Iso.inv_hom_id_assoc]

theorem preservesLevi : (J.faceIso h hs ho).PreservesLevi := by
  unfold LocalLieFamily.FaceIso.PreservesLevi
  rw [J.embedding_eq, ← J.levi_inv_comp]
  have hi : IsClosedSubgroup C.i := by
    let P := C.parabolics.chart 0
    rw [← P.inclusion]
    exact P.levi.isClosedSubgroup.comp P.parabolic.isClosedSubgroup
  exact ⟨(IsClosedSubgroup.iso_comp J.levi.symm hi).mono_overHom,
    SubgroupFunctor.range_iso_comp J.levi.symm _⟩

theorem preservesLevi_hom : (J.preservesLevi h hs ho).iso.hom = J.levi.inv := by
  apply ((C.centralizer_iff _).mpr (C.chart_zeros 0)).hom_ext
  rw [LocalLieFamily.FaceIso.PreservesLevi.iso_comp, J.embedding_eq, J.levi_inv_comp]

end FaceEmbedding
end LocalLevi
end Langlands.Endoscopy.Weighted
