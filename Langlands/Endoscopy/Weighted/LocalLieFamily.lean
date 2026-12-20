import Langlands.Endoscopy.Weighted.RationalPinned
import Langlands.Endoscopy.Weighted.LeviHeight
import Langlands.Endoscopy.Weighted.LocalOrbit
import Langlands.Endoscopy.Weighted.ToralIntegral
import Langlands.GroupScheme.Torus.Relative

/-! # Unramified local Levi data and their weighted Lie families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open StableOrbit LocalDuality Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
local notation "K" => SeparableClosure F

/-- The ambient group and the Levi in common torus coordinates. The ambient
model gives the lattice and hyperspecial subgroup. The parabolic charts
range over all rational parabolics with this embedded Levi. -/
structure LocalLevi (π : UnramifiedQuotient F Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I) where
  G : GroupScheme (Spec (CommRingCat.of F))
  M : GroupScheme (Spec (CommRingCat.of F))
  [ag : IsAffineHom G.X.hom]
  [ag' : IsAffine G.X.left]
  [fg : LocallyOfFiniteType G.X.hom]
  [sg : Smooth G.X.hom]
  [am : IsAffineHom M.X.hom]
  [am' : IsAffine M.X.left]
  [fm : LocallyOfFiniteType M.X.hom]
  redG : IsConnectedReductive G
  redM : IsConnectedReductive M
  B : IntegralModel ↥𝒪[F] F G
  smooth : B.IsSmooth
  special : IsConnectedReductive ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj B.group)
  i : M ⟶ G
  parabolics : LocalParabolics B i
  Q : GaloisPinningData F K G
  P : GaloisPinningData F K M
  [atM : IsAffineHom P.torus.toGrp.X.hom]
  A : LeviCoordinates Q.toSplitPinning D Set.univ
  L : LeviCoordinates P.toSplitPinning D S
  torus : P.torus ≅ Q.torus
  commutes : P.inclusion ≫ i = CommGroupScheme.groupHom torus.hom ≫ Q.inclusion
  lattice (χ : D.X) : (CommGroupScheme.baseChange (algebraBaseMap F K)).map torus.hom ≫
    A.weight χ = L.weight χ
  closed : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map (P.inclusion ≫ i))
  ambient : RationalKostant.Compatible π ρ Q A
  levi : RationalKostant.Compatible π ρ P L
  weylG : IsUnit (Nat.card Q.rootDatum.weylGroup : K)
  weylM : IsUnit (Nat.card P.rootDatum.weylGroup : K)

attribute [instance] LocalLevi.ag LocalLevi.ag' LocalLevi.fg LocalLevi.sg
  LocalLevi.am LocalLevi.am' LocalLevi.fm LocalLevi.atM

variable {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Extend the ambient Lie lattice by taking all finite linear combinations
over the valuation ring of the separable closure. -/
def LocalLevi.geometricLattice : Set (Additive (lieKernel C.G K)) :=
  {x | ∃ (n : ℕ) (y : Fin n → RationalLie.Space C.G) (a : Fin n → K),
    (∀ i, y i ∈ RationalLie.lattice C.B) ∧
    (∀ i, 0 ≤ LocalField.algebraicExtensionAddValuation F K (a i)) ∧
    ∑ i, a i • (GeometricLie.extend K C.G (y i)).val = x}

/-- A primitive vector generates the intersection of its line with the
geometric lattice. -/
def LocalLevi.Primitive (x : Additive (lieKernel C.G K)) : Prop :=
  ∀ a : K, a • x ∈ C.geometricLattice ↔
    0 ≤ LocalField.algebraicExtensionAddValuation F K a

/-- The common torus extends to a closed torus with maximal special
fibre and the simple root vectors are primitive in the model lattice. -/
structure LocalLevi.Integral : Prop where
  torus : ∃ (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : T.toGrp ⟶ C.B.group),
    RelativeTorus.IsTorus T.toGrp ∧ IsClosedSubgroup j ∧
    IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) ∧
    ∃ t : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T ≅ C.P.torus,
      (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ C.B.genericIso.hom =
        CommGroupScheme.groupHom t.hom ≫ C.P.inclusion ≫ C.i
  ambient (a : C.Q.base.support) : C.Primitive
    (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.Q.pinning.rootVector a))
  levi (a : C.P.base.support) : C.Primitive
    (Lie.targetMapLinear C.i K
      (Lie.kernelBaseChangeLinearEquiv F K C.M K (C.P.pinning.rootVector a)))

local instance relativeMeasurable : MeasurableSpace (relativeFlat e ρ S Set.univ) := borel _
local instance relativeBorel : BorelSpace (relativeFlat e ρ S Set.univ) := ⟨rfl⟩

/-- The Lie sum attached to a single rational base point with the
Euclidean measure on the relative flat in the specified frame. -/
def LocalLevi.data (h : Function.Bijective (LeviHeight.eval C.P C.L ρ e))
    {y : RationalLie.Space C.M} (O : LocalOrbit C.i y) : LieSumData.{u,u,u,0,w,u} F :=
  O.data C.parabolics (LeviHeight.project C.P C.L ρ e h) volume

/-- Representatives and compatible quotient measures for all regular
parameters. Only the standard normalization fixes the mass of the
largest compact subgroup in each stabilizer. -/
structure LocalLieFamily where
  height : Function.Bijective (LeviHeight.eval C.P C.L ρ e)
  c : C.P.base.support → ℤ
  invariant : RationalPinned.Invariant C.P c
  units (a : C.P.base.support) : IsUnit (c a : K)
  r : KostantRootMaps C.P.toSplitPinning c
  y : RegularParameter π ρ S → RationalLie.Space C.M
  represents (b : RegularParameter π ρ S) (X : ToralPoint D K) : toralOrbit S X = b.val →
    RationalPinned.Represents π ρ C.P C.L r (y b) X
  orbit (b : RegularParameter π ρ S) : LocalOrbit C.i (y b)
  measures (b : RegularParameter π ρ S) : (C.data e height (orbit b)).Measures

namespace LocalLieFamily

variable {C e} (U : LocalLieFamily C e)

/-- Standard compact normalization on all centralizers. -/
def Standard : Prop := ∀ b, (U.measures b).Standard

/-- The pinning is integral and the scaling remains invertible on the
special fibre, including in mixed characteristic. -/
structure Integral : Prop where
  pinning : C.Integral
  units (a : C.P.base.support) : IsUnit (U.c a : 𝓀[F])

/-- The ordinary family used for transfer and stable subtraction. -/
def family : LieUnitFamily π ρ S :=
  LocalOrbit.family C.parabolics (LeviHeight.project C.P C.L ρ e U.height) volume
    U.y U.orbit U.measures

/-- The weight at a coset is the projected volume of the negative
Iwasawa heights over all rational parabolics. -/
theorem weight (b : RegularParameter π ρ S) (c : LeviClasses (U.y b)) (g : rationalPoints C.G) :
    arthurWeight (U.family.data b).μ ((U.family.data b).Y c (Quotient.mk _ g)) =
      pairedProjectedWeight (relativeFlat e ρ S Set.univ)
        (fun a => (LeviHeight.lift C.P C.L ρ e U.height (-(C.parabolics.chart a).height g)).val) :=
  ((U.orbit b).weight C.parabolics (LeviHeight.project C.P C.L ρ e U.height) volume c g).trans
    (LeviHeight.weight C.P C.L ρ e U.height (fun a => -(C.parabolics.chart a).height g))

/-- Integrality of toral coordinates on the model Lie lattice suffices
for support of every such family. -/
theorem supported (h : ToralIntegralStatement.{u}) : U.family.Supported := by
  intro b c g hg
  obtain ⟨X, hx⟩ := toralOrbit_surjective S b.val
  obtain ⟨z, hz, -, _, -, -, -, -, m, hm, -⟩ := U.represents b X hx
  refine GeometricLie.integral_of_point_mem h C.B C.i C.P.torus C.P.inclusion
    C.P.isSplitTorus C.closed (U.y b) (U.orbit b).A b X hx C.L.weight z.ξ ?_ m hm c g hg
  intro χ
  rw [← C.L.coordinates_apply X χ, ← hz]
  exact z.tangent _

end LocalLieFamily

/-- Existence of the rational class sum and standard measures for any
pinned representative of an ambient-regular parameter. -/
def LocalLieFamilyStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    (C : LocalLevi π ρ S) {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D) : Prop :=
  ∀ (h : Function.Bijective (LeviHeight.eval C.P C.L ρ e))
    (c : C.P.base.support → ℤ) (r : KostantRootMaps C.P.toSplitPinning c)
    (b : RegularParameter π ρ S) (X : ToralPoint D (SeparableClosure F)) (y : RationalLie.Space C.M),
    toralOrbit S X = b.val → RationalPinned.Represents π ρ C.P C.L r y X →
      ∃ O : LocalOrbit C.i y, ∃ m : (C.data e h O).Measures, m.Standard

/-- Combine rational descent, real heights and the pointwise existence
of standard measures. The scaling can be chosen independently of the parameter. -/
theorem LocalLieFamilyStatement.assemble (h : LocalLieFamilyStatement C e)
    (hp : RationalPinnedStatement π ρ S C.M C.P C.L)
    (he : LeviHeightStatement π ρ S C.M C.P C.L e)
    (c : C.P.base.support → ℤ) (hc : RationalPinned.Invariant C.P c)
    (hu : ∀ a, IsUnit (c a : K)) :
    ∃ U : LocalLieFamily C e, U.c = c ∧ U.Standard := by
  have ht := he C.redM C.levi.action
  obtain ⟨⟨r⟩, hr⟩ := hp C.levi C.weylM c hc hu
  choose y hy _ using (hr r).2.2
  have aux (b : RegularParameter π ρ S) :
      ∃ O : LocalOrbit C.i (y b), ∃ m : (C.data e ht O).Measures, m.Standard := by
    obtain ⟨X, hx⟩ := toralOrbit_surjective S b.val
    exact h ht c r b X (y b) hx (hy b X hx)
  choose O m hm using aux
  exact ⟨⟨ht, c, hc, hu, r, y, hy, O, m⟩, rfl, hm⟩

/-- Unit scaling gives an integral standard family for integral pinnings. -/
theorem LocalLieFamilyStatement.unit (h : LocalLieFamilyStatement C e)
    (hp : RationalPinnedStatement π ρ S C.M C.P C.L)
    (he : LeviHeightStatement π ρ S C.M C.P C.L e) (hi : C.Integral) :
    ∃ U : LocalLieFamily C e, U.Integral ∧ U.Standard := by
  obtain ⟨U, hc, hU⟩ := h.assemble C e hp he (fun _ => 1) (RationalPinned.invariant_one C.P)
    (fun _ => by simp)
  exact ⟨U, ⟨hi, fun a => by simp [hc]⟩, hU⟩

end Langlands.Endoscopy.Weighted
