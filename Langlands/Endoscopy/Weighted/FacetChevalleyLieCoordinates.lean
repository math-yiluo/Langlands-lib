import Langlands.Endoscopy.Weighted.FacetSplitBoundExtension
import Langlands.Endoscopy.Weighted.FacetRationalTorus
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates

/-! # Split chart descent and the lattice formula for a Chevalley pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite

section Coordinates

variable {D : BasedDatum.{i,x,y}} (R : Set D.I)
  {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]

/-- Split toral coordinates and Chevalley root coordinates up to individual factors
of order zero. The root indexing comes from `LeviCoordinates`. -/
structure ChevalleyLieCoordinates where
  p : SplitPinning G
  L : LeviCoordinates p D R
  data : SplitExistence.ChevalleyData p.rootDatum p.base
  model : data.ChevGroup l
  factor : R → lˣ
  order (a : R) : localFieldOrder l (factor a) = 0
  toral : ToralPoint D l → Additive (lieKernel G l)
  tangent (X : ToralPoint D l) : ∃ ξ : lieKernel p.torus.toGrp l,
    IsToralTangent ξ (L.coordinates X) ∧ toral X = toralVector p ξ

variable {R G}

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of l) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of l) 1

/-- The root vector associated to the derivative of a pinned Chevalley parametrization. -/
def ChevalleyLieCoordinates.root (c : ChevalleyLieCoordinates R G) (a : R) :
    Additive (lieKernel G l) :=
  (c.factor a : l) • Lie.targetMapLinear
    (c.p.chevalleyRootParametrization c.model (c.L.index.symm a)).hom l
    (VectorGroup.standardEpsilon l)

/-- The sum of the toral and root components over the split field. -/
def ChevalleyLieCoordinates.expand (c : ChevalleyLieCoordinates R G)
    (X : ToralPoint D l) (z : R → l) : Additive (lieKernel G l) :=
  c.toral X + ∑ a, z a • c.root a

end Coordinates

/-- Descent of the geometric chart coordinates to toral and Chevalley coordinates
of a split pinning over `l`. The ramification index and the point of the apartment
do not enter the conclusion. -/
def FacetChevalleyDescentStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w →
    ∀ (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
      (j : l →ₐ[F] SeparableClosure F),
      IsValuationExtension F l → C.RationalOver j →
      (∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (∀ a : l, σ (j a) = j a) →
        ∀ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F),
          ∃ h', σ • C.point h = C.point h' ∧ ∀ χ : D.X,
            σ (Lie.characterValue (C.L.weight χ) h : SeparableClosure F) =
              (Lie.characterValue (C.L.weight χ) h' : SeparableClosure F)) →
      ∃ c : ChevalleyLieCoordinates R (baseChanged F l C.G),
        ∀ (X : ToralPoint D l) (z : R → l),
          lieAlongEmbedding C.G j (c.expand X z) =
            C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, fun a => j (z a))

/-- The split Moy–Prasad lattice formula in pinned Chevalley coordinates,
with the valuation normalized on the split field. -/
def KPSplitChevalleyLatticesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    (∀ (F' : Type u) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
      [IsNonarchimedeanLocalField F'] (G' : GroupScheme (Spec (CommRingCat.of F')))
      [IsAffineHom G'.X.hom] (hG' : IsConnectedReductive G'),
      (𝔅.datum F' G' hG').SatisfiesUnramifiedDescent) →
    ∀ (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l]
      (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G) (c : ChevalleyLieCoordinates R G)
      (v : ToralPoint D ℚ)
      (hP : (𝔅.datum l G hG).base.SatisfiesApartmentAxioms),
      ∃ (x' : (𝔅.datum l G hG).base.Apartment) (h : rationalPoints G),
        ∀ (s : ℚ) (X : ToralPoint D l) (z : R → l),
          ((∀ χ, ((s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation l l (X χ)) ∧
            ∀ a : R, ((rootDepth v s a : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation l l (z a)) ↔
          GenericLie.adjoint 𝒪[l] h⁻¹ (c.expand X z) ∈
            (kpLieFiltration (𝔅.datum l G hG) hP).lieFiltrationReal x' (s : ℝ)

/-- Applying the split formula at `e • v` and depth `e * d` gives the full lattices
of the chart. Coordinate descent is used for arbitrary vectors of the Lie algebra. -/
theorem facetTameSplitFullLattice_of_chevalley
    (hD : FacetChevalleyDescentStatement.{i,x,y,r,u})
    (hK : KPSplitChevalleyLatticesStatement.{i,x,y,u}) :
    FacetTameSplitFullLatticeStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N 𝔅 hV hU hgood hrank hnorm hreal _
    l _ _ _ _ _ _ _ e j hv he _ hrat hPl
  obtain ⟨c, hc⟩ := hD hgood hrank hnorm l j hv hrat (hrat.torus hgood hrank hreal)
  obtain ⟨x', h, hlat⟩ := hK 𝔅 hV hU l (baseChanged F l C.G)
    (isConnectedReductive_baseChanged F l C.G C.redG) c ((e : ℚ) • v) hPl
  refine ⟨x', h, fun d Y => ?_⟩
  obtain ⟨X, z, hz⟩ := hrat.exists_coordinates Y
  have hy : c.expand X z = Y := lieAlongEmbedding_injective C.G j ((hc X z).trans hz)
  subst Y
  have hdep (a : R) : rootDepth ((e : ℚ) • v) ((e : ℚ) * d) a = (e : ℚ) * rootDepth v d a := by
    simp [rootDepth, mul_sub]
  rw [hc, C.splitBound_expand_embedding_iff j hv he]
  simpa only [hdep, Rat.cast_mul, Rat.cast_natCast] using hlat ((e : ℚ) * d) X z

end Langlands.Endoscopy.Weighted.Facet
