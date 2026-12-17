import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.Group.LeftQuotient
import Langlands.Representation.Plancherel.RationalCharacterTopology

/-! # Projected Iwasawa vertices for central projection -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open _root_.AlgebraicGeometry CategoryTheory MeasureTheory QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u v w i j k

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left] :
    TopologicalSpace (GroupScheme.rationalPoints M) := rationalPointTopology F M.X

/-- The rational subgroups, Levi projections and compact open used in the
family of decompositions `G = P K`. -/
structure IwasawaFamily (G : Type*) [Group G] [TopologicalSpace G]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left] (I : Type*) where
  incl : GroupScheme.rationalPoints M →* G
  par : I → Subgroup G
  closed : ∀ p, IsClosed (par p : Set G)
  mem : ∀ p m, incl m ∈ par p
  proj : ∀ p, par p →* GroupScheme.rationalPoints M
  continuous : ∀ p, Continuous (proj p)
  retract : ∀ p m, proj p ⟨incl m, mem p m⟩ = m
  K : OpenSubgroup G
  compact : IsCompact (K : Set G)
  factor : ∀ p (g : G), ∃ a : par p, a.val⁻¹ * g ∈ K

namespace IwasawaFamily

variable {G H I : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {M N : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left] [IsAffine N.X.left]
  (A : IwasawaFamily G M I)
  {V : Type*} [AddCommGroup V] [Module ℝ V]
  (π : (GroupScheme.rationalCharacters M →+ ℝ) →ₗ[ℝ] V)

/-- The projected negative logarithmic height. -/
def raw (g : G) (p : I) : V :=
  π (-(localHeight M (A.proj p (A.factor p g).choose)).toAdd)

/-- Translate the vertex for `p₀` to zero to obtain vertices on the left quotient. -/
def vertices (p₀ : I) (T : Subgroup G) (q : LeftQuotient T) (p : I) : V :=
  A.raw π q.out p - A.raw π q.out p₀

/-- The covering homomorphism carries parabolics and compact subgroups into
their counterparts and commutes with projection to the Levi. -/
structure Compatible (B : IwasawaFamily H N I) (j : H →* G) (l : N ⟶ M) : Prop where
  compact : ∀ h ∈ B.K, j h ∈ A.K
  par : ∀ p (a : B.par p), j a.val ∈ A.par p
  proj : ∀ p (a : B.par p), A.proj p ⟨j a.val, par p a⟩ =
    GroupScheme.rationalPoints.map l (B.proj p a)

end IwasawaFamily

/-- The translated family on the stabilizer quotient has the original weight.
It is right invariant by the compact open, and comparison of the two sets
of projected heights gives exact transport of the translated vertices. -/
def IwasawaVerticesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    {I : Type i} [Finite I] (A : IwasawaFamily G M I) (p₀ : I)
    {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (dm : Measure V) [dm.IsAddHaarMeasure]
    (π : (GroupScheme.rationalCharacters M →+ ℝ) →ₗ[ℝ] V)
    (T : Subgroup G), T ≤ A.incl.range →
      (∀ p (a : A.par p) (k : A.K),
        A.raw π (a.val * k.val) p = π (-(localHeight M (A.proj p a)).toAdd)) ∧
      (∀ g, arthurWeight dm (A.vertices π p₀ T (Quotient.mk _ g)) = arthurWeight dm (A.raw π g)) ∧
      (∀ g, ∀ k ∈ A.K, A.vertices π p₀ T (Quotient.mk _ (g * k)) =
        A.vertices π p₀ T (Quotient.mk _ g)) ∧
      ∀ {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
        {N : GroupScheme (Spec (CommRingCat.of F))} [IsAffine N.X.left]
        (B : IwasawaFamily H N I) (j : H →* G) (l : N ⟶ M), A.Compatible B j l →
        ∀ {W : Type k} [AddCommGroup W] [Module ℝ W]
          (π' : (GroupScheme.rationalCharacters N →+ ℝ) →ₗ[ℝ] W) (e : W ≃ₗ[ℝ] V),
          (∀ h : GroupScheme.rationalCharacters N →+ ℝ,
            π (h.comp (GroupScheme.characterRestrict l)) = e (π' h)) →
          ∀ (S : Subgroup H), S ≤ B.incl.range →
          ∀ a ∈ A.incl.range, ∀ h p, A.vertices π p₀ T (Quotient.mk _ (a * j h)) p =
            e (B.vertices π' p₀ S (Quotient.mk _ h) p)

end Langlands.Endoscopy.Weighted.CentralProjection
