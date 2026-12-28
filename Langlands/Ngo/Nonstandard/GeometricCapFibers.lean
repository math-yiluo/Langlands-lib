import Langlands.Ngo.Nonstandard.AmbientColumns
import Langlands.Ngo.Nonstandard.RadicalCoordinates
import Langlands.Ngo.DeltaStrataProof

/-! # Geometric cap fibres and the affine defect on the pointed base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory MonoidalCategory IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry AbelianScheme

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X] {x : X} {H A C : Db ℓ X}
    {d δ : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X}
    {c : H ⊗ A ⟶ A} {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)}

/-- A geometric model of the rank and polarization at a scheme point. The
geometric lift may be taken over any algebraically closed field in the base universe. -/
def HasNeutralCapRanks {T : Modules ℓ X} (b : CondensedQbarPairing ℓ X T) (d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (x : X) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (z : Spec (.of K) ⟶ X)
    (P : CommGroupScheme (Spec (.of K))) (a : ℕ), z (closedPoint K) = x ∧
    SmoothOfRelativeDimension d P.X.hom ∧ HasChevalleyRanks P a (Δ K (z ≫ r ≫ p)) ∧
    RealizesNeutralPairing P b x

/-- At a single point the cap model only needs a quotient by the radical.
Its coordinates can be chosen independently of those in the weight comparison. -/
def HasGeometricCapFiber (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (x : X) : Prop :=
  HasNeutralCapRanks ω d p Δ r x ∧ HasCapNeighbourhood ℓ x ∧
    ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
      (q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V),
      IsRadicalProjection ω x q ∧ HasCapProductModel c x q

variable {k : Type u} [Field k] {T : Modules ℓ X}
    {b : CondensedQbarPairing ℓ X T} {h : HasMiddleCut ℓ X 0} {e : Retract C A}

/-- Use the structure morphism for invertibility of the prime and extension
invariance to compute the pointed defect using the given geometric lift. -/
theorem HasNeutralCapRanks.coordinates (ranks : HasNeutralCapRanks b d p Δ r x)
    (π : X ⟶ Spec (.of k)) (hne : ringChar k ≠ ℓ) (hinv : DeltaExtensionInvariant Y Δ)
    (hb : IsAlternatingCoefficientPairing ℓ X T b) (hδ : pointedDefect p Δ r x δ)
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V} (hq : IsRadicalProjection b x q) :
    Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = 2 * (d - δ) ∧
      IsTateCoordinate b d x q := by
  obtain ⟨K, _, _, z, P, a, hz, hd, hr, pol⟩ := ranks
  have hu := CharP.cast_ne_zero_of_ne_of_prime k (Fact.out : Nat.Prime ℓ) hne
  have hℓ : IsUnit (ℓ : K) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hu).map (Spec.preimage (z ≫ π)).hom
  have eq : Δ K (z ≫ r ≫ p) = δ := by
    rw [← deltaAtPoint_closedPoint Δ hinv K (z ≫ r ≫ p)]
    change deltaAtPoint Y Δ (p (r (z (closedPoint K)))) = δ
    rw [hz]
    exact hδ
  rw [eq] at hr
  exact pol.coordinates hb hℓ.ne_zero hd hr hq

/-- The weight comparison depends on the subspace of affine classes alone. -/
theorem HasWeightedAffineModel.changeProjection {P F : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (F n) (P n)} {m : ℤ}
    {l : stalkTotal ℓ C x ≃ₗ[PadicAlgCl ℓ] ⨁ i : ℤ, supportRow ℓ P x (-i)}
    {D : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (stalkTotal ℓ A x)}
    {V W : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V} {q' : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] W}
    (model : HasWeightedAffineModel e s l m q D) (hb : IsAlternatingCoefficientPairing ℓ X T b)
    (hq : IsRadicalProjection b x q) (hq' : IsRadicalProjection b x q') :
    HasWeightedAffineModel e s l m q' D := by
  obtain ⟨_, M, hM, u⟩ := hq
  obtain ⟨_, N, hN, v⟩ := hq'
  have same := ((condensedQbarPairing ℓ X T b hb).1 x).unique hM hN
  subst N
  unfold HasWeightedAffineModel HasAffineCapComparison
  rw [← v, u]
  exact model

/-- Strict local tests for the larger-support columns, with weights computed
using any quotient by the same radical. -/
def HasWeightedColumns (h : HasMiddleCut ℓ X 0) (c : H ⊗ A ⟶ A) (e : Retract C A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (j : U ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  ∀ i t : meetingSupports h C j, i < t → ∀ x y, IsGenericPoint x i.val →
    IsGenericPoint y t.val → ∀ z : ℕ, topologicalKrullDim t.val = (z : ℕ∞) →
    ∀ (F : ℤ → Heart ℓ X) (s : ∀ n, Retract (F n) (P n)), IsSupportSummand h C t.val F s →
      HasStrictColumns F x y z ∧ ∀ a b, PerverseSum ℓ C P a b →
        ∀ l : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P y (-k),
          StalkRowCoordinates ℓ C P a b y l →
          ∃ (W : Type (u+1)) (_ : AddCommGroup W) (_ : Module (PadicAlgCl ℓ) W)
            (q : (fiber ℓ X y).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] W),
            IsRadicalProjection ω y q ∧ HasWeightedAffineModel e s l z q (derivedCap c y)

/-- Assemble the ambient model by choosing product coordinates pointwise and
changing the quotient used by each weight comparison. -/
theorem HasAmbientColumnModels.of_geometric (π : X ⟶ Spec (.of k)) (hne : ringChar k ≠ ℓ)
    (hinv : DeltaExtensionInvariant Y Δ)
    (hb : IsAlternatingCoefficientPairing ℓ X _ ω)
    (models : ∀ i : meetingSupports h C j, ∀ x, IsGenericPoint x i.val → x ∈ Set.range j.base →
      HasGeometricCapFiber c ω d p Δ r x) (cols : HasWeightedColumns h c e ω j) :
    HasAmbientColumnModels h c e d p Δ r j := by
  refine ⟨ω, hb, ?_⟩
  intro x z δ par gen
  have atPt (i) := models i (x i) (gen i) (par i).1.2
  choose V add mod q hq prod using fun i => (atPt i).2.2
  have coord (i) := (atPt i).1.coordinates π hne hinv hb (par i).2.2.1 (hq i)
  refine ⟨V, add, mod, fun i => (coord i).1, q, fun i => (coord i).2.1,
    fun i => (coord i).2.2, prod, fun i => (atPt i).2.1, ?_⟩
  intro i t hit F s hs
  obtain ⟨chart, wt⟩ := cols i t hit (x i) (x t) (gen i) (gen t) (z t) (par t).2.1 F s hs
  refine ⟨chart, ?_⟩
  intro a b sum l hl
  obtain ⟨W, _, _, w, hw, model⟩ := wt a b sum l hl
  exact model.changeProjection hb hw (hq t)

end Langlands.Ngo.Nonstandard
