import Langlands.Ngo.Nonstandard.ColumnChart
import Langlands.Ngo.Nonstandard.StableProductGeometry

/-! # Geometric quotient and column models for pointed support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj DirectSum

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry
open CategoryTheory.Limits hiding kernel
open CommGroupScheme AbelianScheme

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U B Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
variable {H A C : Db ℓ X} {h : HasMiddleCut ℓ X 0}
    {d : ℕ} {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {r : X ⟶ B} {j : U ⟶ X}

/-- The quotient used in the product model is the geometric Chevalley
quotient of the chosen fibre. The comparisons for nested supports are
given by perverse columns and weights, independently of row actions. -/
def HasPointedColumnModels (h : HasMiddleCut ℓ X 0) (c : H ⊗ A ⟶ A) (e : Retract C A)
    (d : ℕ) (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (r : X ⟶ B) (j : U ⟶ X) : Prop :=
  let P := fun n => (perverseCohomology ℓ X h n).obj C
  let T := (ordinary ℓ X (-1)).obj H
  ∃ (G : CommGroupScheme X) (ω : CondensedQbarPairing ℓ X T),
    SmoothOfRelativeDimension d G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    IsAlternatingCoefficientPairing ℓ X T ω ∧
    ∀ x z δ, SupportParameters h C p Δ r j x z δ → (∀ i, IsGenericPoint (x i) i.val) →
      let L := fun i => AlgebraicClosure (X.residueField (x i))
      let D := fun i => (CommGroupScheme.baseChange (GroupScheme.geometricPoint X (x i))).obj G
      ∃ (M : ∀ i, AbelianScheme (Spec (.of (L i))))
        (a : ∀ i, D i ⟶ (M i).toCommGroupScheme)
        (u : ∀ i, (D i).TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X (x i)).obj T)
        (b : ∀ i, LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ X (x i)).obj T)),
        (∀ i, (ℓ : L i) ≠ 0) ∧ (∀ i, (M i).HasRelativeDimension (d - δ i)) ∧
        (∀ i, IsGeometricChevalleyQuotient (D i) (M i) (a i)) ∧
        (∀ i, IsGeometricFiberPairing ℓ X T ω (x i) (b i)) ∧
        (∀ i, IsTatePolarizationAt ℓ (M i) (a i)
          ((b i).compl₁₂ (u i).toLinearMap (u i).toLinearMap)) ∧
        let l : ∀ i, (M i).toCommGroupScheme.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ]
            ULift.{u+1} ((M i).toCommGroupScheme.TateSpace ℓ) := fun _ => ULift.moduleEquiv.symm
        let q := fun i => (l i).toLinearMap.comp ((tateSpaceMap ℓ (a i)).comp (u i).symm.toLinearMap)
        (∀ i, HasCapProductModel c (x i) (q i)) ∧
        (∀ i, HasCapNeighbourhood ℓ (x i)) ∧
        ∀ i t : meetingSupports h C j, i < t →
        ∀ (F : ℤ → Heart ℓ X) (s : ∀ n, Retract (F n) (P n)),
          IsSupportSummand h C t.val F s →
          HasPolarizedColumns F H (x i) (x t) (z t) (q i) (q t) ∧
          ∀ a b, PerverseSum ℓ C P a b →
            ∀ l : stalkTotal ℓ C (x t) ≃ₗ[PadicAlgCl ℓ] ⨁ k : ℤ, supportRow ℓ P (x t) (-k),
              StalkRowCoordinates ℓ C P a b (x t) l →
              HasWeightedAffineModel e s l (z t) (q t) (derivedCap c (x t))

/-- Chevalley exactness gives the polarized residue quotient and its
rank. The affine weight bound supplies the vanishing required by the
strict chart at the generic row of the larger support. -/
theorem HasPointedColumnModels.products {c : H ⊗ A ⟶ A} {e : Retract C A}
    (data : HasPointedColumnModels h c e d p Δ r j) (strict : StrictLocalCapStatement.{u}) :
    HasPointedProductModels h c e d p Δ r j := by
  obtain ⟨G, ω, hd, hc, hω, fibers⟩ := data
  intro x z δ par gen
  obtain ⟨M, a, u, b, hℓ, hm, ha, hb, hp, prod, nb, pairs⟩ := fibers x z δ par gen
  let D := fun i => (CommGroupScheme.baseChange (GroupScheme.geometricPoint X (x i))).obj G
  have hs (i) : SmoothOfRelativeDimension d (D i).X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd G.X.hom (GroupScheme.geometricPoint X (x i))))
  have hn (i) : ConnectedSpace (D i).X.left :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := G.X.hom))
      _ (GroupScheme.geometricPoint X (x i))
  have ranks (i) := geometricChevalleyTate _ ℓ (hℓ i) (D i) d (hs i) (hn i) (M i) _ (hm i)
    (a i) (ha i)
  let V := fun i => ULift.{u+1} ((M i).toCommGroupScheme.TateSpace ℓ)
  let L : ∀ i, (M i).toCommGroupScheme.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] V i :=
    fun _ => ULift.moduleEquiv.symm
  have fin (i) : Module.Finite (PadicAlgCl ℓ) (V i) := by
    have := (ranks i).2.2.2.2.2.2.1
    exact Module.Finite.of_surjective (L i).toLinearMap (L i).surjective
  refine ⟨V, fun _ => inferInstance, fun _ => inferInstance, fin,
    fun i => (L i).toLinearMap.comp ((tateSpaceMap ℓ (a i)).comp (u i).symm.toLinearMap),
    fun i => (L i).symm.finrank_eq.trans (ranks i).2.2.2.2.2.2.2.2,
    fun i => (IsPolarizedResidueQuotient.of_chevalley
      (hℓ i) (hs i) (hn i) (ha i) hω (hb i) (u i) (hp i)).map (L i), prod, nb, ?_⟩
  intro F s sums v w sum
  have models (i t : meetingSupports h C j) (hit : i < t) :=
    pairs i t hit (F (ambientSupport t)) (s (ambientSupport t)) (sums (ambientSupport t))
  refine ⟨fun i t hit => (models i t hit).2 v w sum, ?_⟩
  intro E R actA towerA actC towerC l coord lifts inc actRow towerRow block _ i t hit
  exact (models i t hit).1.chart strict (coord i) (coord t) (lifts i) (lifts t) (inc i) (inc t)
    (block i (ambientSupport t)) (block t (ambientSupport t))
    ((models i t hit).2 v w sum (l t) (coord t)).kills

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Supply the geometric product criterion for all corrected stable
summands from column models for the same derived cap map. -/
theorem HasStableProductModels.of_columns (D : PerverseAction.{u,v} ℓ X)
    {h : HasMiddleCut ℓ (geometricFiberOver X).left 0} {d : ℕ}
    {p : B ⟶ Y} {Δ : GeometricDeltaFunction Y} {b : (geometricFiberOver X).left ⟶ B}
    {j : U ⟶ (geometricFiberOver X).left} {φ : D.Γ → End D.geometricTotal}
    {τ : D.Γ →* End ((ordinary ℓ (geometricFiberOver X).left (2 * (d : ℤ))).obj
      D.geometricTotal)} (strict : StrictLocalCapStatement.{u})
    {H : Db ℓ (geometricFiberOver X).left} (c : H ⊗ D.geometricTotal ⟶ D.geometricTotal)
    (com : ∀ g, H ◁ (φ g).asHom ≫ c = c ≫ (φ g).asHom)
    (models : let S := geometricFiberOver X
              let _ := Fintype.ofFinite D.Γ
              let e := characterAverage ℓ S 1 φ
              ∀ (C : Db ℓ S.left) (q : Retract C D.geometricTotal) (m : ℕ),
                End.of (q.r ≫ q.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
                CharacterRealization ℓ S h 1 D.geometricTotal C d (D.geometricAction h) τ →
                HasPointedColumnModels h c q d p Δ b j) :
    D.HasStableProductModels h d p Δ b j φ τ :=
  ⟨H, c, com, fun C q m eq real => (models C q m eq real).products strict⟩

end PerverseAction
end Langlands.Ngo.Nonstandard
