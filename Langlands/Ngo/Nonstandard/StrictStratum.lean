import Langlands.Ngo.Nonstandard.GeometricCapFibers
import Langlands.Ngo.Nonstandard.DerivedStratum

/-! # Strict local tests on a generic stratum of the larger support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived restrictionAdditive
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X V S : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {A C H : Db ℓ X} {h : HasMiddleCut ℓ X 0} {Z : Set X} {x y : X} {z : ℕ}
    {B : ℤ → Heart ℓ X} {s : ∀ n, Retract (B n) ((perverseCohomology ℓ X h n).obj C)}
    {k : Type u} [Field k] {π : X ⟶ Spec (.of k)} {j : S ⟶ X}
    {e : Retract C A} {c : H ⊗ A ⟶ A} {ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)}

/-- A pointed chart over a specified stratum. Only the normalized simple
retracts with the given support are tested for perversity and boundary. -/
def HasSimpleChart (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (Z : Set X) (x y : X) (z : ℕ)
    (i : V ⟶ X) : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : IsStrictlyHenselianLocalRing R)
    (_ : TopologicalSpace.NoetherianSpace (Spec (.of R))) (g : Spec (.of R) ⟶ X)
    (_ : HasFiniteBiproducts (Heart ℓ (Spec (.of R))))
    (U : Scheme.{u}) (_ : IsLocallyNoetherian U) (_ : CompactSpace U)
    (_ : IrreducibleSpace U) (_ : IsRegular U) (_ : TopologicalSpace.NoetherianSpace U)
    (d : ℕ) (a : U ⟶ Spec (.of R)) (_ : IsOpenImmersion a) (w : U) (f : U ⟶ V),
    g (closedPoint R) = x ∧ g (a w) = y ∧
    (g.residueFieldMap (closedPoint R)).hom.IsIntegral ∧
    (g.residueFieldMap (a w)).hom.IsIntegral ∧
    topologicalKrullDim (closure ({a w} : Set (Spec (.of R)))) = (d : ℕ∞) ∧
    IsGenericPoint w Set.univ ∧ a ≫ g = f ≫ i ∧
    (∀ L : Heart ℓ (Spec (.of R)), NoBoundary ((heart ℓ _).ι ⋙ pull ℓ a) L →
      LisseCohomology ℓ ((pull ℓ a).obj L.obj) → HasGenericEndomorphisms L (a w) (-(d : ℤ))) ∧
    ∀ (T : Heart ℓ X) [Simple T], closedSupport ℓ T.obj = Z →
      (∃ n, Nonempty (Retract T ((perverseCohomology ℓ X h n).obj C))) →
      IsCleanColumn ((heart ℓ _).ι ⋙ pull ℓ a) (((pull ℓ g).obj T.obj) ⟦-((z : ℤ) - d)⟧)

/-- A local test applicable after shrinking an irreducible reduced model to
any nonempty smooth affine open of the indicated kind. -/
def HasSimpleCharts (π : X ⟶ Spec (.of k)) (h : HasMiddleCut ℓ X 0) (C : Db ℓ X)
    (Z : Set X) (x y : X) (z : ℕ) : Prop :=
  ∀ (V : Scheme.{u}) [AlgebraicGeometry.IsReduced V] [IrreducibleSpace V]
    (i : V ⟶ X) [IsClosedImmersion i], Set.range i.base = Z →
    ∀ (W : V.Opens) (m : ℕ), IsAffineOpen W → IrreducibleSpace W →
      SmoothOfRelativeDimension m (W.ι ≫ i ≫ π) → HasSimpleChart h C Z x y z (W.ι ≫ i)

section Perverse
variable {a : ∀ n, ((perverseCohomology ℓ X h n).obj C).obj⟦-n⟧ ⟶ C}
    {b : ∀ n, C ⟶ ((perverseCohomology ℓ X h n).obj C).obj⟦-n⟧}

theorem HasSimpleChart.strict {i : V ⟶ X} (chart : HasSimpleChart h C Z x y z i)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) (sum : PerverseSum ℓ C (fun n => (perverseCohomology ℓ X h n).obj C) a b)
    (hs : IsSupportSummand h C Z B s) (hl : LisseCohomology ℓ ((pull ℓ i).obj C)) :
    HasStrictGenericColumns B x y z := by
  obtain ⟨R, _, _, _, g, _, U, _, _, _, _, _, d, u, _, w, f,
    hx, hy, ho, ht, hd, _, sq, full, test⟩ := chart
  refine ⟨R, inferInstance, inferInstance, inferInstance, u w, g, hx, hy, ho, ht, ?_⟩
  exact HasGenericColumns.of_stratum (n := (z : ℤ) - d) len degrees e sum hs hd
    (by omega) sq hl full test

/-- Choose one stratum by generic lissity of the total complex on the
reduced support. The chart on that stratum suffices for every summand. -/
theorem HasSimpleCharts.strict [PerfectField k] [LocallyOfFiniteType π] [QuasiCompact π]
    (charts : HasSimpleCharts π h C Z x y z) (hZ : IsClosed Z) (irr : IsIrreducible Z)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) (sum : PerverseSum ℓ C (fun n => (perverseCohomology ℓ X h n).obj C) a b) :
    ∀ (B : ℤ → Heart ℓ X) (s : ∀ n, Retract (B n) ((perverseCohomology ℓ X h n).obj C)),
      IsSupportSummand h C Z B s → HasStrictGenericColumns B x y z := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZ⟩ : TopologicalSpace.Closeds X)
  let i := J.subschemeι
  have hi : Set.range i.base = Z := by
    rw [J.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IrreducibleSpace J.subscheme := by
    rw [i.isClosedEmbedding.toIsEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace, hi]
    exact irr
  obtain ⟨W, m, ha, hu, hd, hl⟩ := exists_columnStratum (i ≫ π) i C
  have chart := charts _ i hi W m ha hu hd
  exact fun _ _ hs => chart.strict len degrees e sum hs hl

end Perverse

/-- The two tests for nested supports. A chart may be chosen before
choosing the summand or its splitting. -/
def HasSimpleColumnTests (π : X ⟶ Spec (.of k)) (h : HasMiddleCut ℓ X 0)
    (c : H ⊗ A ⟶ A) (e : Retract C A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (j : S ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  ∀ i t : meetingSupports h C j, i < t → ∀ x y, IsGenericPoint x i.val →
    IsGenericPoint y t.val → ∀ z : ℕ, topologicalKrullDim t.val = (z : ℕ∞) →
    HasSimpleCharts π h C t.val x y z ∧
    ∀ (F : ℤ → Heart ℓ X) (s : ∀ n, Retract (F n) (P n)), IsSupportSummand h C t.val F s →
      ∀ a b, PerverseSum ℓ C P a b →
        ∀ l : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P y (-k),
          StalkRowCoordinates ℓ C P a b y l →
          ∃ (W : Type (u+1)) (_ : AddCommGroup W) (_ : Module (PadicAlgCl ℓ) W)
            (q : (fiber ℓ X y).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] W),
            IsRadicalProjection ω y q ∧ HasWeightedAffineModel e s l z q (derivedCap c y)

/-- Combined local columns and weight comparison for each larger summand. -/
def HasWeightedGenericColumns (h : HasMiddleCut ℓ X 0) (c : H ⊗ A ⟶ A) (e : Retract C A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (j : S ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  ∀ i t : meetingSupports h C j, i < t → ∀ x y, IsGenericPoint x i.val →
    IsGenericPoint y t.val → ∀ z : ℕ, topologicalKrullDim t.val = (z : ℕ∞) →
    ∀ (F : ℤ → Heart ℓ X) (s : ∀ n, Retract (F n) (P n)), IsSupportSummand h C t.val F s →
      HasStrictGenericColumns F x y z ∧ ∀ a b, PerverseSum ℓ C P a b →
        ∀ l : stalkTotal ℓ C y ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P y (-k),
          StalkRowCoordinates ℓ C P a b y l →
          ∃ (W : Type (u+1)) (_ : AddCommGroup W) (_ : Module (PadicAlgCl ℓ) W)
            (q : (fiber ℓ X y).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] W),
            IsRadicalProjection ω y q ∧ HasWeightedAffineModel e s l z q (derivedCap c y)

theorem HasSimpleColumnTests.weighted [PerfectField k] [LocallyOfFiniteType π] [QuasiCompact π]
    [IsOpenImmersion j] (data : HasSimpleColumnTests π h c e ω j)
    (hk : IsFiniteOrGeometric k) (hne : ringChar k ≠ ℓ) (cap : SupportCapRowsStatement.{u,u})
    (degrees : SplitPerverseDegrees ℓ h A) (van : VanishingSteps ℓ X h C) :
    HasWeightedGenericColumns h c e ω j := by
  obtain ⟨a, b, sum, -⟩ := cap k hk ℓ hne X π h C van
  have len := finiteLength k hk ℓ hne X π
  intro i t hit x y hx hy z hz F s hs
  obtain ⟨chart, wt⟩ := data i t hit x y hx hy z hz
  obtain ⟨closed, irr, -⟩ := meetingSupports_generic hk hne π t
  exact ⟨chart.strict closed irr len degrees e sum F s hs, wt F s hs⟩

end Langlands.Ngo.Nonstandard
