import Langlands.Endoscopy.Weighted.GeometricLieProof
import Langlands.Endoscopy.Weighted.GeometricWeight
import Langlands.Endoscopy.Weighted.LocalVertices
import Langlands.Endoscopy.Weighted.StandardTransfer

/-! # Local class sums on an embedded Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open StableOrbit LocalDuality Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Each stabilizer has a largest compact subgroup and the Haar measure
assigns it mass one. This is the standard centralizer normalization. -/
def LieSumData.Measures.Standard {F : Type*} [Field F] {D : LieSumData F}
    (m : D.Measures) : Prop :=
  ∀ c : D.C, ∃ H : Subgroup (stabilizer D.G (D.point c)),
    IsCompact (H : Set (stabilizer D.G (D.point c))) ∧
      (∀ J : Subgroup (stabilizer D.G (D.point c)),
        IsCompact (J : Set (stabilizer D.G (D.point c))) → J ≤ H) ∧
      m.dt c (H : Set (stabilizer D.G (D.point c))) = 1

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom]
local notation "K" => SeparableClosure F

local instance pointTop {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

/-- The class index of a rational Levi vector, formed over the separable closure. -/
abbrev LeviClasses (x : RationalLie.Space M) :=
  RationalClasses (GeometricLie.Points K M) (GeometricLie.extend K M x)

/-- A class in the stable orbit of `x` contributes the image of a Levi
representative. Its ambient stabilizer must be a closed subgroup of the Levi. -/
structure LocalOrbit (i : M ⟶ G) (x : RationalLie.Space M) where
  A : LieClassPoints (GeometricLie.Points K M) (GeometricLie.extend K M x)
  [finite : Finite (LeviClasses x)]
  closed (c : LeviClasses x) : IsClosed (stabilizer (rationalPoints G)
    (GeometricLie.point K M i x A c) : Set (rationalPoints G))
  inside (c : LeviClasses x) : stabilizer (rationalPoints G)
    (GeometricLie.point K M i x A c) ≤ (rationalPoints.map i).range

namespace LocalOrbit

variable {i : M ⟶ G} {x : RationalLie.Space M} (O : LocalOrbit i x)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A change of representatives acts by a rational point of the Levi. -/
theorem point_change [IsAffine M.X.left] (O' : LocalOrbit i x) (c : LeviClasses x) :
    ∃ m : rationalPoints M, rationalPoints.map i m • GeometricLie.point K M i x O.A c =
      GeometricLie.point K M i x O'.A c := by
  obtain ⟨m, hm⟩ := (GeometricLie.rationalClass_eq_iff K M x (O'.A.repr c) (O.A.repr c)).mp
    ((O'.A.class_repr c).trans (O.A.class_repr c).symm)
  refine ⟨m, ?_⟩
  rw [GeometricLie.point_eq, GeometricLie.point_eq, ← GeometricLie.target_smul, hm]

variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    {B : IntegralModel ↥𝒪[F] F G} (D : LocalParabolics B i)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (pr : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]

/-- The ambient integral uses the model lattice and integral subgroup, with
vertices descending to each actual centralizer quotient. -/
def data : LieSumData.{u,u,u,0,v,u} F :=
  letI := O.finite
  RationalLie.ofModel B (GeometricLie.point K M i x O.A) O.closed dv
    (fun c => D.vertices pr _ (O.inside c))

/-- Evaluation on Levi transporters. The inverse on the dual side follows
the convention of `KostantNormalizationStatement`. -/
def character [IsAffine M.X.left] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ M) (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (d : TorusH1 F K T ≃* TorusClasses F K T) (κ : fixedDual (torusAction F K T)) :
    (O.data D pr dv).C → ℂ :=
  GeometricLie.classWeight K M x j hj O.A d κ⁻¹

/-- Evaluating the quotient vertices on any representative gives precisely
the hull volume of the rational Iwasawa heights. -/
theorem weight (c : LeviClasses x) (g : rationalPoints G) :
    arthurWeight (O.data D pr dv).μ ((O.data D pr dv).Y c (Quotient.mk _ g)) =
      arthurWeight dv (D.vertex pr g) :=
  D.weight_vertices pr _ (O.inside c) dv g

variable {Γ : Type*} [Group Γ] [Finite Γ] {R : BasedDatum} {ρ : Γ →* R.datum.Aut}
    {π : UnramifiedQuotient F Γ} {S : Set R.I}

/-- Assemble a family using the same integral model, parabolics, projection
and relative measure at every parameter. The relation of `y` to its toral
parameter is imposed separately. -/
def family (y : RegularParameter π ρ S → RationalLie.Space M)
    (A : ∀ b, LocalOrbit i (y b)) (m : ∀ b, ((A b).data D pr dv).Measures) :
    LieUnitFamily π ρ S where
  data b := (A b).data D pr dv
  measures := m

/-- Support of this family is the pointwise lattice test on rational
conjugates of the chosen Lie vectors. -/
theorem supported_iff (y : RegularParameter π ρ S → RationalLie.Space M)
    (A : ∀ b, LocalOrbit i (y b)) (m : ∀ b, ((A b).data D pr dv).Measures) :
    (family D pr dv y A m).Supported ↔
      ∀ b (c : LeviClasses (y b)) (g : rationalPoints G),
        g • GeometricLie.point K M i (y b) (A b).A c ∈ RationalLie.lattice B →
          b.Integral := Iff.rfl

end LocalOrbit

/-- With the standard compact normalization the class sum is independent
of Levi transporters, parabolic charts and compatible quotient measures. -/
def LocalOrbitIndependenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    [IsAffineHom M.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (B : IntegralModel ↥𝒪[F] F G) (i : M ⟶ G) (x : RationalLie.Space M),
    IsConnectedReductive G →
    ∀ (D E : LocalParabolics B i) (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (pr : (rationalCharacters M →+ ℝ) →ₗ[ℝ] V) (dv : Measure V) [dv.IsAddHaarMeasure]
      (O O' : LocalOrbit i x) (m : (O.data D pr dv).Measures) (m' : (O'.data E pr dv).Measures),
      m.Standard → m'.Standard → ∀ w : LeviClasses x → ℂ,
        (O.data D pr dv).value m w = (O'.data E pr dv).value m' w

end Langlands.Endoscopy.Weighted
