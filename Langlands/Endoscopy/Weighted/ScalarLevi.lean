import Langlands.Endoscopy.Weighted.ScalarIntegralTorus
import Langlands.Endoscopy.Weighted.ScalarVectors
import Langlands.Endoscopy.Weighted.ScalarWeights

/-! # A local Levi datum over an extended local field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology GroupScheme.GaloisPointComparison
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
set_option maxRecDepth 12000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum} {S : Set D.I}
  {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut} (C : LocalLevi π ρ S)

local notation "E" => SeparableClosure F
local notation "Ω" => SeparableClosure K
local notation "b" => algebraBaseMap F K
local notation "t" => algebraBaseMap K (SeparableClosure K)
local notation "BK" => GroupScheme.baseChange b
local notation "TK" => CommGroupScheme.baseChange b

private theorem commutes_baseChange :
    (BK).map C.P.inclusion ≫ (BK).map C.i =
      CommGroupScheme.groupHom ((TK).map C.torus.hom) ≫ (BK).map C.Q.inclusion := by
  rw [← Functor.map_comp, C.commutes, Functor.map_comp]
  rfl

variable [Algebra F (SeparableClosure K)] [Algebra (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F (SeparableClosure F) (SeparableClosure K)]
  [IsScalarTower F K (SeparableClosure K)]
  [Algebra.IsAlgebraic (SeparableClosure F) (SeparableClosure K)]

private theorem lattice_baseChange (χ : D.X) :
    (CommGroupScheme.baseChange t).map ((TK).map C.torus.hom) ≫
        (ScalarPinning.coordinates K Ω C.Q C.A).weight χ =
      (ScalarPinning.coordinates K Ω C.P C.L).weight χ := by
  rw [ScalarPinning.coordinates_weight, ScalarPinning.coordinates_weight,
    ← ScalarPinning.pull_comp, C.lattice]

private theorem mapped_id (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (χ : characterLattice ((CommGroupScheme.baseChange t).obj T)) :
    χ = (CommGroupScheme.baseChange t).map (𝟙 T) ≫ χ := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsAlgebraic F K] [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
  {π' : UnramifiedQuotient K Γ} (hC : C.Integral)
  (hπ : ∀ τ : Gal(SeparableClosure K/K), ∃ σ : Gal(SeparableClosure F/F),
    (∀ x, τ (algebraMap (SeparableClosure F) (SeparableClosure K) x) =
      algebraMap (SeparableClosure F) (SeparableClosure K) (σ x)) ∧ π'.proj τ = π.proj σ)

/-- Base change of the ambient model and the embedded Levi with the pinning
transported through the indicated map of separable closures. -/
def scalarExtension : LocalLevi π' ρ S where
  G := (BK).obj C.G
  M := (BK).obj C.M
  ag' := isAffine_of_isAffineHom ((BK).obj C.G).X.hom
  am' := isAffine_of_isAffineHom ((BK).obj C.M).X.hom
  sg := by
    change Smooth (Limits.pullback.snd C.G.X.hom b)
    infer_instance
  redG := C.redG.baseChange_of_algebraicExtension (K := K)
  redM := C.redM.baseChange_of_algebraicExtension (K := K)
  B := C.B.baseChange ↥𝒪[K] K
  smooth := C.B.isSmooth_baseChange ↥𝒪[K] K C.smooth
  special := (C.reductive_baseChange K).isConnectedReductive_algebraMap 𝓀[K]
  i := (BK).map C.i
  parabolics := (C.charts_baseChange K hC).some
  Q := ScalarPinning.extend K Ω C.Q
  P := ScalarPinning.extend K Ω C.P
  atM := show IsAffineHom ((BK).obj C.P.torus.toGrp).X.hom by infer_instance
  A := ScalarPinning.coordinates K Ω C.Q C.A
  L := ScalarPinning.coordinates K Ω C.P C.L
  torus := (TK).mapIso C.torus
  commutes := commutes_baseChange C
  lattice := lattice_baseChange C
  closed := by
    change IsClosedSubgroup ((GroupScheme.baseChange t).map ((BK).map C.P.inclusion ≫ (BK).map C.i))
    rw [← Functor.map_comp]
    exact (C.maximal.2.1.baseChange b).baseChange t
  ambient := ScalarPinning.compatible hπ C.ambient
  levi := ScalarPinning.compatible hπ C.levi
  weylG := ScalarPinning.weyl K Ω C.Q C.weylG
  weylM := ScalarPinning.weyl K Ω C.P C.weylM

/-- The comparison maps for this choice of the extended Levi are identities. -/
def scalarComparison : LeviExtension C.i (C.scalarExtension hC hπ).i where
  ambient := Iso.refl _
  levi := Iso.refl _
  square := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The original and extended character coordinates agree along the given
embedding of separable closures. -/
def scalarAlignment : TorusAlignment C (C.scalarExtension hC hπ) (C.scalarComparison hC hπ) where
  torus := Iso.refl _
  inclusion := (Category.comp_id _).trans (Category.id_comp _).symm
  sep := algebraBaseMap E Ω
  tower := (algebraBaseMap_comp_algebraBaseMap F E Ω).trans
    (algebraBaseMap_comp_algebraBaseMap F K Ω).symm
  weight x := by
    refine (ScalarPinning.coordinates_weight K Ω C.P C.L x).trans ?_
    refine (ScalarPinning.pull_tower K Ω C.P.torus (C.L.weight x)).trans ?_
    exact mapped_id ((TK).obj C.P.torus) _

end Langlands.Endoscopy.Weighted.LocalLevi
