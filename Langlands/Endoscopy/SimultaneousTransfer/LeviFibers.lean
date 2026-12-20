import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances

universe u

variable {F : Type u} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J}

abbrev geometricGroup (G : GroupScheme (Spec (CommRingCat.of F))) :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).obj G

abbrev geometricTwist (α : G ≅ G) := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso α

/-- The geometric twisted conjugacy class is defined over the ground field. -/
def InvariantClass (α : G ≅ G) (p : rationalPoints (geometricGroup G)) : Prop :=
  let b := toAlgebraicClosure F
  ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∃ x,
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ (baseChangeBasePointsEquiv b G p).left =
      (baseChangeBasePointsEquiv b G ((rationalTwist (geometricTwist α)).conj x p)).left

/-- Strongly regular rational points of a geometric orbit. -/
def rationalFiber (α : G ≅ G) (p : rationalPoints (geometricGroup G)) : Set (rationalPoints G) :=
  {q | Nonempty (RegularModel α q) ∧
    ∃ x, (rationalTwist (geometricTwist α)).conj x p = baseChangeBasePoint (toAlgebraicClosure F) G q}

theorem NormData.locus_eq_fiber [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [CharZero F] (unique : NormClassStatement.{u}) (N : NormData α θ) (E : Auxiliary θ φ)
    (δ : N.rows E) (p : rationalPoints (geometricGroup G))
    (rel : N.chart.Related (baseChangeBasePoint (toAlgebraicClosure F) H (E.project δ.val.val)) p) :
    N.locus E δ.val = rationalFiber α p := by
  ext q
  constructor
  · rintro ⟨_, hq, h⟩
    exact ⟨hq, unique _ _ _ _ N.chart N.weyl _ _ _ rel h⟩
  · rintro ⟨hq, x, hx⟩
    obtain ⟨t, y, z, hy, hz⟩ := rel
    refine ⟨δ.property, hq, t, y * x, z, ?_, hz⟩
    rw [TwistedSpace.conj_mul, hy]
    exact hx

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

namespace LeviCoordinates
variable (L : LeviCoordinates α β)

/-- The twisted Levi inclusion after extension of the base field. -/
def geometricInclusion (p : rationalPoints (geometricGroup M)) : rationalPoints (geometricGroup G) :=
  rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map (L.levi ≫ L.incl)) p *
    baseChangeBasePoint (toAlgebraicClosure F) G L.z

/-- Restriction on rational orbits, before choosing any representatives. -/
structure Corresponds (X : Set (rationalPoints M)) (Y : Set (rationalPoints G)) : Prop where
  image : ∀ p ∈ X, L.chart.j p ∈ Y
  covers : ∀ q ∈ Y, ∃ p ∈ X, (rationalTwist α).IsConjugate ⊤ (L.chart.j p) q
  reflects : ∀ p ∈ X, ∀ q ∈ X, (rationalTwist α).IsConjugate ⊤ (L.chart.j p) (L.chart.j q) →
    (rationalTwist β).IsConjugate ⊤ p q

end LeviCoordinates

/-- Rational orbit descent for a common strongly regular geometric point.
The geometric class is assumed invariant, with no assumption of a rational match. -/
def LeviClassDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (α : G ≅ G) (β : M ≅ M)
    (L : LeviCoordinates α β) (p : Regular (geometricTwist β)),
      Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion p.val)) →
      InvariantClass β p.val →
      L.Corresponds (rationalFiber β p.val) (rationalFiber α (L.geometricInclusion p.val))

namespace LeviCoordinates

private theorem invConj {A X : Type u} [Group A] (C : TwistedSpace A X) {p q : X} {x : A}
    (hx : C.conj x p = q) : C.conj x⁻¹ q = p := by
  rw [← hx, ← C.conj_mul, mul_inv_cancel]
  exact (C.centralizer p).one_mem

omit [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- Any two chosen rational transversals correspond by a permutation and
pointwise ambient conjugations. -/
theorem Corresponds.equiv {L : LeviCoordinates α β} {X : Set (rationalPoints M)}
    {Y : Set (rationalPoints G)} (c : L.Corresponds X Y) {I J : Type u}
    {a : I → rationalPoints M} {b : J → rationalPoints G}
    (A : Weighted.MatchingRepresentatives (rationalTwist β) ⊤ X a)
    (B : Weighted.MatchingRepresentatives (rationalTwist α) ⊤ Y b) :
    ∃ e : I ≃ J, ∃ g : I → rationalPoints G,
      ∀ i, (rationalTwist α).conj (g i) (L.chart.j (a i)) = b (e i) := by
  choose f hf using fun i => B.covers _ (c.image _ (A.mem i))
  have wit (i : I) : ∃ g, (rationalTwist α).conj g (b (f i)) = L.chart.j (a i) := by
    obtain ⟨g, _, hg⟩ := hf i
    exact ⟨g, hg⟩
  choose g hg using wit
  have inj : Function.Injective f := by
    intro i j h
    apply A.separates
    apply c.reflects _ (A.mem i) _ (A.mem j)
    refine ⟨(g i)⁻¹ * g j, Subgroup.mem_top _, ?_⟩
    rw [TwistedSpace.conj_mul, invConj _ (hg i), h, hg j]
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨p, hp, x, _, hx⟩ := c.covers _ (B.mem j)
    obtain ⟨i, m, _, hm⟩ := A.covers _ hp
    refine ⟨i, B.separates _ _ ⟨g i * (L.chart.i m * x), Subgroup.mem_top _, ?_⟩⟩
    have h : (rationalTwist α).conj (L.chart.i m) (L.chart.j (a i)) = L.chart.j p := by
      rw [← hm, TwistedSpace.conj, TwistedSpace.conj, L.chart.right, L.chart.left, map_inv]
    rw [TwistedSpace.conj_mul, hg, TwistedSpace.conj_mul, h, hx]
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun i => (g i)⁻¹, fun i => invConj _ (hg i)⟩

end LeviCoordinates
end Langlands.Endoscopy.SimultaneousTransfer
