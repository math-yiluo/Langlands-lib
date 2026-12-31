import Langlands.Endoscopy.Weighted.FacetHeckeRealization

/-! # The orbit comparisons in the single-field Hecke formula -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u w

/-- The geometric steps of the proof of Waldspurger 2009, Proposition 4.5, for a
normalized chart. The three lifts occur in the order of the Hecke operators.
The two left factors can be moved to the right across the indicated lifts up
to the stabilizer of the height function. The last lift identifies the two
orbits of the base vertex coming from the alcove fixer and the grade kernel. -/
def HeckeOrbitStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v v' c₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    ∀ {Y : Inherited t S W v₀ e P} {Z : Residual t v} (U : Y.At Z) (J : Y.Parabolic T q)
      (b : t.flat e R) (τ : ∀ d, t.grade v d ≃+ t.grade v' d) (m : rationalPoints Y.C.G),
    Y.f.GradedTranslation v v' m τ → valuationHeight Y.C.G m = Y.C.eval t e b →
    t.Adapted v₀ c₀ q →
    ∀ (n n' n₁ n₂ n₅ : t.iwahoriWeyl v₀) (l₄ : ToralPoint D ℚ),
    t.Indexes v₀ c₀ Z τ n n' n₁ n₂ l₄ n₅ →
    t.flatHeight e R ((n : Equiv.Perm (ToralPoint D ℚ)) v - v) = b →
    let L := Y.C.alcoveFixer t c₀
    let K := Y.base.model.integralPoints
    L ≤ K ∧
    ∃ a b' c d : rationalPoints Y.C.G,
      Y.C.Lifts t n₅ a ∧ Y.C.Lifts t (n₂⁻¹ * n' * n₁ : t.iwahoriWeyl v₀) b' ∧
      Y.C.Lifts t (n₁⁻¹ : t.iwahoriWeyl v₀) c ∧
      (∃ y ∈ L, ∃ z ∈ L, m = d * (a * (y * (b' * (z * c))))) ∧
      (∀ x, J.heightVector (d * x) = t.flatHeight e T l₄ + J.heightVector x) ∧
      (∀ i ∈ L, ∃ j ∈ L, ∀ x, J.heightVector (i * (a * x)) = J.heightVector (a * (j * x))) ∧
      (∀ i ∈ L, ∃ j ∈ L, ∀ x,
        J.heightVector (a * (i * (b' * x))) = J.heightVector (a * (b' * (j * x)))) ∧
      (∀ k' ∈ U.gradeKernel, c * k' * c⁻¹ ∈ L) ∧
      (∀ i ∈ L, ∃ k' ∈ U.gradeKernel, ∃ z ∈ K, i * c = c * k' * z)

/-- Reduction of the single-field formula to the geometric orbit comparisons,
the double-coset indices and the realization of the Bernstein module. -/
def HeckeFormulaReductionStatement : Prop :=
  HeckeOrbitStatement.{i,x,y,r,u,w} → IwahoriIndexStatement.{i,x,y,r,u,w} →
  BernsteinRealizationStatement.{i,x,y,r,u,w} → HeckeFormulaStatement.{i,x,y,r,u,w}

end Langlands.Endoscopy.Weighted.Facet
