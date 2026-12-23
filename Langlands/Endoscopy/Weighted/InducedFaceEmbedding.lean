import Langlands.Endoscopy.Weighted.InducedClassModel
import Langlands.Endoscopy.Weighted.LocalFaceTorus

/-! # Geometric embeddings for induced Levi restrictions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u x y a b c v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}

namespace LocalLevi.FaceEmbedding.Torus
variable {D' : BasedDatum.{a,b,c}} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {C : LocalLevi π ρ S} {C' : LocalLevi π ρ' S'} {ν : cocharacterLattice C.P.torus}
    {J : C.FaceEmbedding C' ν} {d : D'.X ≃ₗ[ℤ] D.X} (T : J.Torus d)
local notation "Ω" => SeparableClosure F
local notation "p" => algebraBaseMap F Ω
local notation "BC" => GroupScheme.baseChange p

include T in
/-- The zero roots of the direction are precisely the pullbacks of the
roots of the smaller group. -/
theorem zero_iff (h : C.Integral) (i : D.I) :
    i ∈ (C.direction ν).zeros ↔ ∃ j, d (D'.datum.root j) = D.datum.root i := by
  have hc := J.rep.baseChange p
  rw [torusMap, ← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hc
  have hj : IsClosedSubgroup J.j := by
    rw [← J.inv_comp h]
    exact IsClosedSubgroup.iso_comp (J.iso h).symm (C.B.cellLeviHom_closed _)
  let f := (CommGroupScheme.baseChange p).map T.iso.hom
  have he : (CommGroupScheme.groupHom f ≫ (BC).map (C'.P.inclusion ≫ C'.i)) ≫
      (BC).map J.j = (BC).map (C.P.inclusion ≫ C.i) := by
    change ((BC).map (CommGroupScheme.groupHom T.iso.hom) ≫ _) ≫ _ = _
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, T.comp,
      Category.assoc, Category.assoc, J.comp]
  have hr := dynamicCentralizerRoots Ω _ C.Q.isConnectedReductive _ C.P.isSplitTorus _
    C.geometric_maximal (cocharacterLattice.baseChange p C.P.torus ν) _ ((BC).map J.j)
    (hj.baseChange p) hc C'.Q.isConnectedReductive _ he
  have hm : i ∈ (C.direction ν).zeros ↔ C.L.weight (D.datum.root i) ∈
      roots (CommGroupScheme.groupHom f ≫ (BC).map (C'.P.inclusion ≫ C'.i)) := by
    rw [hr, C.ambient_roots]
    exact ⟨fun hz => ⟨⟨i, rfl⟩, hz⟩, fun hz => hz.2⟩
  rw [hm, mem_roots_comp_iff C'.P.isSplitTorus C.P.isSplitTorus, C'.ambient_roots]
  constructor
  · rintro ⟨-, _, ⟨j, rfl⟩, hj'⟩
    exact ⟨j, C.L.weight.injective ((T.weight _).symm.trans hj')⟩
  · rintro ⟨j, hj'⟩
    exact ⟨(map_ne_zero_iff C.L.weight C.L.weight.injective).mpr (D.datum.ne_zero _),
      _, ⟨j, rfl⟩, (T.weight _).trans (congrArg C.L.weight hj')⟩

end LocalLevi.FaceEmbedding.Torus

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {R : Node S}
namespace InducedBlocks
variable {B : InducedBlocks.{u,x,y} ρ R e} {b : RegularParameter π ρ S}
namespace ClassModel
variable (K : B.ClassModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} ρ (B.datum.nodeAt A) e} (K' : B'.ClassModel b)

/-- An integral face embedding with the prescribed pullback of the
pinned torus in the common character lattice. -/
structure Embedding where
  ν : cocharacterLattice K.C.P.torus
  face : K.C.FaceEmbedding K'.C ν
  torus : face.Torus (B'.datum.restrict.e.trans B.datum.restrict.e.symm)

namespace Embedding
variable {K A K'} (P : K.Embedding A K')

theorem zeros : (K.C.direction P.ν).zeros = A.roots := by
  ext i
  rw [P.torus.zero_iff K.pinning]
  have he (j : B'.datum.H.I) :
      (B'.datum.restrict.e.trans B.datum.restrict.e.symm) (B'.datum.H.datum.root j) =
        B.datum.H.datum.root i ↔ (B'.datum.index j).val = (B.datum.index i).val := by
    rw [← B.datum.restrict.e.injective.eq_iff, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, B'.datum.root, B.datum.root, D.datum.root.injective.eq_iff]
  constructor
  · rintro ⟨j, hj⟩
    have h : (B.datum.index i).val ∈ B.datum.pushRoots A.roots :=
      (he j).mp hj ▸ (B'.datum.index j).property
    obtain ⟨k, hk, hki⟩ := h
    exact B.datum.index.injective (Subtype.ext hki) ▸ hk
  · intro hi
    obtain ⟨j, hj⟩ := B'.datum.index.surjective ⟨(B.datum.index i).val, ⟨i, hi, rfl⟩⟩
    exact ⟨j, (he j).mpr (congrArg Subtype.val hj)⟩

theorem correspond : GeometricLie.Correspond (SeparableClosure F) P.face.levi
    (K.U.y (B.datum.restrict.map b)) (K'.U.y (B'.datum.restrict.map b)) := by
  obtain ⟨X, hx⟩ := toralOrbit_surjective S b.val
  refine P.torus.correspond ?_ K.U K'.U (B.datum.restrict.map_rep hx) (B'.datum.restrict.map_rep hx)
  intro χ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- The coefficient condition can be checked on any rational conjugacy
of actual representatives after applying the Levi isomorphism. -/
def Coefficients : Prop :=
  ∀ c c' (n : rationalPoints K'.C.M),
    n • Lie.targetMapLinear P.face.levi.hom F (K.U.leviPoint (B.datum.restrict.map b) c) =
      K'.U.leviPoint (B'.datum.restrict.map b) c' → K'.coeff c' = K.coeff c

/-- The torus fixes the root set, the geometric class and the height
coordinates. The rational conjugacy condition handles arbitrary coefficients. -/
def toMatch (hc : P.Coefficients) : K.Match A K' where
  ν := P.ν
  zeros := P.zeros
  face := P.face.faceIso K.pinning (A.contains.trans P.zeros.ge) P.correspond
  levi := P.face.preservesLevi K.pinning (A.contains.trans P.zeros.ge) P.correspond
  characters χ := by
    rw [P.face.preservesLevi_hom, P.torus.restrict, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  coeff c := hc _ _ _ (P.correspond.correction (K.U.orbit _).A (K'.U.orbit _).A c).choose_spec

end Embedding
end ClassModel

namespace KeptModel
variable (K : B.KeptModel b) (A : B.directions.cut.Interval)
  {B' : InducedBlocks.{u,x,y} ρ (B.datum.nodeAt A) e} (K' : B'.KeptModel b)

theorem matches_of_embedding (P : K.classModel.Embedding A K'.classModel) : K.Matches A K' := by
  let Q := P.toMatch (fun _ _ _ _ => rfl)
  exact ⟨Q.ν, Q.zeros, Q.face, Q.heights⟩

end KeptModel
end InducedBlocks
end Langlands.Endoscopy.Weighted
