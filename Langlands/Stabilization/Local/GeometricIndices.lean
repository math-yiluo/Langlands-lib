import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.LeviSeparationReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Geometric indices for the local twisted trace formula, Mœglin–Waldspurger X.3.1–2 -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open Langlands.AlgebraicGeometry.PointTopology

universe u

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))} {θ : M ≅ M}

/-- The largest split subtorus of the fixed centre, in the chart for `θ`. -/
structure TwistedSplitComponent (θ : M ≅ M) where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  i : A.toGrp ⟶ M
  central : IsCentralSplitTorus i
  fixed : i ≫ θ.hom = i
  largest : ∀ {B : CommGroupScheme (Spec (CommRingCat.of F))} (j : B.toGrp ⟶ M),
    IsCentralSplitTorus j → j ≫ θ.hom = j → ∃ f : B.toGrp ⟶ A.toGrp, f ≫ i = j

namespace GeometricIndices

/-- The rational points in the stable class of a strongly regular point. -/
abbrev StableFibre (g : Regular θ) :=
  {q : rationalPoints M // geometricConjugate θ g.val q}

/-- Rational conjugation, restricted to the stable class. -/
def rationalConjugacy (g : Regular θ) : Setoid (StableFibre g) where
  r p q := ∃ x, (rationalTwist θ).conj x p.val = q.val
  iseqv := by
    have h (p : rationalPoints M) : (rationalTwist θ).conj 1 p = p :=
      ((rationalTwist θ).centralizer p).one_mem
    constructor
    · exact fun p => ⟨1, h p.val⟩
    · rintro p q ⟨x, hx⟩
      exact ⟨x⁻¹, by rw [← hx, ← TwistedSpace.conj_mul, mul_inv_cancel, h]⟩
    · rintro p q r ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x * y, by rw [TwistedSpace.conj_mul, hx, hy]⟩

/-- `X(γ)` in X.3.2. -/
abbrev X (g : Regular θ) := Quotient (rationalConjugacy g)

/-- A transversal of the Library's stable orbital sum enumerates precisely `X(γ)`. -/
def classesEquiv {g : Regular θ} (R : StableRepresentatives θ g) : ↥R.reps ≃ X g := by
  let c : ↥R.reps → X g := fun q => Quotient.mk _ ⟨q.val.val, R.stable q.val q.property⟩
  refine Equiv.ofBijective c ⟨?_, ?_⟩
  · intro p q h
    obtain ⟨x, hx⟩ := Quotient.exact h
    exact Subtype.ext (R.unique p.val p.property q.val q.property x hx)
  · intro a
    induction a using Quotient.inductionOn with
    | _ q =>
      obtain ⟨p, hp, x, hx⟩ := R.covers q.val q.property
      exact ⟨⟨p, hp⟩, Quotient.sound ⟨x, hx⟩⟩

theorem finiteX {g : Regular θ} (R : StableRepresentatives θ g) : Finite (X g) :=
  Finite.of_equiv _ (classesEquiv R)

/-- The cardinality `k(γ)` in X.3.2, used on finite stable fibres modulo conjugacy. -/
def k (g : Regular θ) : ℕ := Nat.card (X g)

theorem k_eq_card {g : Regular θ} (R : StableRepresentatives θ g) : k g = R.reps.card := by
  rw [k, Nat.card_congr (classesEquiv R).symm, Nat.card_eq_fintype_card, Fintype.card_coe]

instance nonemptyX (g : Regular θ) : Nonempty (X g) := by
  refine ⟨Quotient.mk _ ⟨g.val, ?_⟩⟩
  let b := toAlgebraicClosure F
  let e := (GroupScheme.baseChange b).mapIso θ
  exact ⟨1, ((rationalTwist e).centralizer (baseChangeBasePoint b M g.val)).one_mem⟩

/-- Rational index of the identity component in the full twisted centralizer. -/
def centralizerCount {p : rationalPoints M} (m : RegularModel θ p) : ℕ :=
  componentIndex (neutralPoints m.i) ((rationalTwist θ).centralizer p)

theorem centralizerCount_eq {p : rationalPoints M} (m : RegularModel θ p) :
    centralizerCount m = Nat.card (IdentityComponent.RationalComponentQuotient m.Z) :=
  Nat.card_congr (schemeCentralizer M θ p m.Z m.i m.represents).2.2.some

theorem centralizerCount_congr {p : rationalPoints M} (m n : RegularModel θ p) :
    centralizerCount m = centralizerCount n := by
  unfold centralizerCount
  rw [neutralPoints_eq_of_isRepresentedBy m.represents n.represents]

theorem centralizerCount_pos {p : rationalPoints M} (m : RegularModel θ p) :
    0 < centralizerCount m := by
  rw [centralizerCount_eq]
  exact Nat.card_pos

/-- The factor `x(γ)` in X.3.2. -/
def x (g : Regular θ) [Finite (X g)] (m : RegularModel θ g.val) : ℝ :=
  (centralizerCount m : ℝ) / (k g : ℝ)

theorem x_pos (g : Regular θ) [Finite (X g)] (m : RegularModel θ g.val) : 0 < x g m := by
  rw [x, k]
  exact div_pos (Nat.cast_pos.mpr (centralizerCount_pos m)) (Nat.cast_pos.mpr Nat.card_pos)

/-- The normalized local absolute value of the descended moving determinant. -/
def dTheta [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    {φ : H ≅ H} (N : NormData θ φ) : ℝ :=
  distribHaarChar F (Units.mk0 N.det N.nonzero)

theorem twistRoot_sq [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    {φ : H ≅ H} (N : NormData θ φ) : N.twistRoot ^ 2 = (dTheta N : ℂ) := by
  rw [NormData.twistRoot, ← Complex.ofReal_pow, Real.sq_sqrt (AbsoluteValue.nonneg _ _),
    dTheta, HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
  rfl

section Measures

variable [TopologicalSpace F] [IsTopologicalRing F] [IsAffine M.X.left]
  [LocallyOfFiniteType M.X.hom]

local instance pointTopology : TopologicalSpace (rationalPoints M) := rationalPointTopology F M.X
local instance pointMeasurable : MeasurableSpace (rationalPoints M) := borel _
local instance pointBorel : BorelSpace (rationalPoints M) := ⟨rfl⟩
local instance pointGroup : IsTopologicalGroup (rationalPoints M) :=
  rationalPoint_isTopologicalGroup F M

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Haar measures and their compatible quotient measure at an elliptic point. -/
structure EllipticMeasure (a : TwistedSplitComponent θ) (g : Regular θ)
    (m : RegularModel θ g.val) where
  le : (rationalPoints.map a.i).range ≤ neutralPoints m.i
  dh : Measure (neutralPoints m.i)
  [haar : dh.IsHaarMeasure]
  quotient : OrbitMeasure dh ((rationalPoints.map a.i).range.subgroupOf (neutralPoints m.i))
  compact : IsCompact (Set.univ : Set (LeftQuotient
    ((rationalPoints.map a.i).range.subgroupOf (neutralPoints m.i))))
  [finite : IsFiniteMeasure quotient.ν]

/-- The local geometric density `i′(γ)` of X.3.1. -/
def iPrime {a : TwistedSplitComponent θ} {g : Regular θ} {m : RegularModel θ g.val}
    (d : EllipticMeasure a g m) : ℝ :=
  d.quotient.ν.real Set.univ / (centralizerCount m : ℝ)

theorem iPrime_mul_x {a : TwistedSplitComponent θ} {g : Regular θ} [Finite (X g)]
    {m : RegularModel θ g.val} (d : EllipticMeasure a g m) :
    iPrime d * x g m = d.quotient.ν.real Set.univ / (k g : ℝ) := by
  rw [iPrime, x, ← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
    (centralizerCount_pos m).ne')]

end Measures
end GeometricIndices
end Langlands.Stabilization.Local
