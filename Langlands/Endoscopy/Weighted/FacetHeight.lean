import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # Heights and individual weighted orbits in a tame apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Transport

variable (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Invariance of the metric under the Weyl group of the subsystem and
the common descent on the character lattice. -/
structure Invariant : Prop where
  weyl (a : D.X ≃ₗ[ℤ] D.X) (ha : a ∈ leviWeyl D R) (v : V) :
    ‖e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v))‖ = ‖v‖
  descent (τ : TameOperator k) (v : V) :
    ‖e.symm (LinearEquiv.congrLeft ℝ ℝ ((t.weight τ).baseChange ℤ ℚ _ _) (e v))‖ = ‖v‖

/-- The fixed part of the centre of the Levi with roots `S`. -/
def flat (S : Set D.I) : Submodule ℝ V where
  carrier := {v | v ∈ geometricFlat e S ∧ ∀ τ z,
    e v ((t.weight τ).baseChange ℤ ℚ _ _ z) = e v z}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨(geometricFlat e S).add_mem ha.1 hb.1, fun τ z => by simp [ha.2 τ z, hb.2 τ z]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨(geometricFlat e S).smul_mem c ha.1, fun τ z => by simp [ha.2 τ z]⟩

/-- The relative Euclidean space for the weight of a Levi with roots
`S` in an intermediate group with roots `U`. -/
def relative (S U : Set D.I) : Submodule ℝ V := t.flat e S ⊓ (t.flat e U)ᗮ

end Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance pointTop : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local instance pointGroup : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
local instance pointMeas : MeasurableSpace (rationalPoints G) := borel _
local instance pointBorel : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance quotientMeas (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
local instance quotientBorel (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

/-- Quotient integration on one orbit. The model compact open and the
largest compact subgroup of the stabilizer both have mass one. -/
structure OrbitMeasure (B : IntegralModel ↥𝒪[F] F G) (z : RationalLie.Space G) where
  dt : Measure (stabilizer (rationalPoints G) z)
  [haar : dt.IsHaarMeasure]
  [right : dt.IsMulRightInvariant]
  standard : ∃ H : Subgroup (stabilizer (rationalPoints G) z),
    IsCompact (H : Set (stabilizer (rationalPoints G) z)) ∧
    (∀ J : Subgroup (stabilizer (rationalPoints G) z),
      IsCompact (J : Set (stabilizer (rationalPoints G) z)) → J ≤ H) ∧
    dt (H : Set (stabilizer (rationalPoints G) z)) = 1
  ν : Measure (LeftQuotient (stabilizer (rationalPoints G) z))
  compatible : IsCompatible (stabilizer (rationalPoints G) z) (RationalLie.groupHaar B) dt ν

attribute [instance] OrbitMeasure.haar OrbitMeasure.right

variable [Finite k] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  (M : Chart S P) (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Evaluate a fixed central vector on rational Levi characters. -/
def Chart.eval : t.flat e S →ₗ[ℝ] (rationalCharacters M.G →+ ℝ) where
  toFun a := (e a.val).toAddMonoidHom.comp
    ((ratMap D.X).toAddMonoidHom.comp (LeviHeight.restrict M.p M.L))
  map_add' a b := by ext χ; exact LinearMap.congr_fun (map_add e a.val b.val) _
  map_smul' c a := by ext χ; exact LinearMap.congr_fun (map_smul e c a.val) _

variable [FiniteDimensional ℝ V] (h : Function.Bijective (M.eval t e))
  (U : Set D.I)

/-- Project a valuation height onto the relative space of `M` in `U`. -/
def Chart.project : (rationalCharacters M.G →+ ℝ) →ₗ[ℝ] t.relative e S U :=
  (t.relative e S U).orthogonalProjectionOnto.toLinearMap.comp
    ((t.flat e S).subtype.comp (LinearEquiv.ofBijective (M.eval t e) h).symm.toLinearMap)

local instance relativeMeas : MeasurableSpace (t.relative e S U) := borel _
local instance relativeBorel : BorelSpace (t.relative e S U) := ⟨rfl⟩

variable [Smooth G.X.hom] {N : IntegralModel ↥𝒪[F] F G} {j : M.G ⟶ G}

/-- The individual integral in the group with roots `U`, using all the
rational parabolics with Levi `j` and the induced Euclidean measure. -/
def Chart.integral (p : LocalParabolics N j) (z : RationalLie.Space M.G)
    (hz : stabilizer (rationalPoints G) (Lie.targetMapLinear j F z) ≤ (rationalPoints.map j).range)
    (m : OrbitMeasure N (Lie.targetMapLinear j F z)) (f : RationalLie.Space G → ℂ) : ℂ :=
  weightedLieIntegral F (rationalPoints G) (Lie.targetMapLinear j F z) m.ν volume
    (p.vertices (M.project t e h U) _ hz) f

end Langlands.Endoscopy.Weighted.Facet
