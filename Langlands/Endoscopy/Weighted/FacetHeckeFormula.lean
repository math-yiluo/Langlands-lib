import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Endoscopy.Weighted.FacetFibreLawReduction
import Langlands.Endoscopy.Weighted.FacetNormalizerTransfer

/-! # The single-field Iwahori–Hecke formula for fibre laws of heights

One-field statements relating the generic Iwahori–Hecke algebra of the common data to a
realization: lifts of the Iwahori–Weyl group, the Bruhat decomposition and the indices for
the pointwise fixer of an alcove, the formula for the fibre laws of Iwasawa heights on
translates of grade kernels, and the existence of its index data. Two applications of the
formula give the translation form of `FibreLawStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u u' w

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Full pointwise fixer of the alcove of `c₀`. A point stabilizer can be larger. -/
def Chart.alcoveFixer (C : Chart R P) (t : Transport R k) (c₀ : ToralPoint D ℚ) :
    Subgroup (rationalPoints C.G) :=
  ⨅ y, ⨅ (_ : t.Position y ∧ t.SameAlcove c₀ y), C.fixer y

/-- The rational point `g` lifts the affine map `n`: it carries every position `u` to `n u`. -/
def Chart.Lifts (C : Chart R P) (t : Transport R k)
    (n : Equiv.Perm (ToralPoint D ℚ)) (g : rationalPoints C.G) : Prop :=
  ∀ u : ToralPoint D ℚ, t.Position u → C.Carries u (n u) g

/-- **Lifts of the Iwahori–Weyl group.** Every element of the Iwahori–Weyl group of the common
data is lifted by a rational normalizer element, and each such element lifts a unique motion. -/
def IwahoriWeylLiftStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ →
    ∀ Y : Inherited t S W v₀ e P,
      (∀ n : t.iwahoriWeyl v₀, ∃ g : rationalPoints Y.C.G,
        Y.C.NormalizesSplitTorus g ∧ Y.C.Lifts t n g) ∧
      (∀ g : rationalPoints Y.C.G, Y.C.NormalizesSplitTorus g →
        ∃! n : t.iwahoriWeyl v₀, Y.C.Lifts t n g)

/-- **Bruhat decomposition for the full fixer of an alcove.** For a regular position `c₀`
whose alcove has `v₀` in its closure, every rational point lies in the double coset of the
pointwise fixer of its alcove through a lift of exactly one element of the Iwahori–Weyl group. -/
def IwahoriBruhatStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ c₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Regular c₀ → t.InClosure v₀ c₀ →
    ∀ (Y : Inherited t S W v₀ e P) (g : rationalPoints Y.C.G),
      ∃! n : t.iwahoriWeyl v₀, ∃ h : rationalPoints Y.C.G, Y.C.Lifts t n h ∧
        ∃ a ∈ Y.C.alcoveFixer t c₀, ∃ b ∈ Y.C.alcoveFixer t c₀, g = a * h * b

/-- **Indices of the Iwahori double cosets.** For a lift `g` of an element `n` of the
Iwahori–Weyl group, the double coset of the pointwise fixer `I` of the alcove of `c₀`
through `g` is the union of `q_n` left cosets of `I`: `[I : I ∩ g I g⁻¹] = q_n`. -/
def IwahoriIndexStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ c₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Regular c₀ → t.InClosure v₀ c₀ →
    ∀ (Y : Inherited t S W v₀ e P) (n : t.iwahoriWeyl v₀) (g : rationalPoints Y.C.G),
      Y.C.Lifts t n g →
        ((((Y.C.alcoveFixer t c₀).map (MulAut.conj g).toMonoidHom).relIndex (Y.C.alcoveFixer t c₀) : ℕ) : ℝ) =
          t.param c₀ n

/-- **The single-field Iwahori–Hecke formula** (Waldspurger 2009, proof of Proposition 4.5).
Let `m` be a graded translation from `v` to `v'` with grade maps `τ` and central height `b`,
and let `c₀` be a base point adapted to the parabolic roots `q`. For combinatorial index data
`n, n', n₁, n₂, l₄, n₅` of `τ` (`t.Indexes`) whose central displacement is `b`, the fibre law
of the Iwasawa height of `Q` on the translate of the grade kernel by `m` is the coefficient
at `H` of `t.formula v₀ c₀ e T l₄ n₅ (n₂⁻¹ n' n₁) n₁`. -/
def HeckeFormulaStatement : Prop :=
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
    ∀ H, J.fibreLaw U.gradeKernel m H =
      (t.formula v₀ c₀ e T l₄ n₅ (n₂⁻¹ * n' * n₁) n₁).coeff H

/-- **Index data exist.** If a realization has a graded translation from `v` to `v'` with
grade maps `τ` and central height `b`, then there are a base point `c₀` adapted to the
parabolic roots `q` and combinatorial index data of `τ` whose central displacement is `b`. -/
def HeckeIndexStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v v' : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ → t.Position v → t.Position v' →
    ∀ {Y : Inherited t S W v₀ e P} {Z : Residual t v} (_U : Y.At Z) (_J : Y.Parabolic T q)
      (b : t.flat e R) (τ : ∀ d, t.grade v d ≃+ t.grade v' d) (m : rationalPoints Y.C.G),
    Y.f.GradedTranslation v v' m τ → valuationHeight Y.C.G m = Y.C.eval t e b →
    ∃ (c₀ : ToralPoint D ℚ) (n n' n₁ n₂ n₅ : t.iwahoriWeyl v₀) (l₄ : ToralPoint D ℚ),
      t.Adapted v₀ c₀ q ∧ t.Indexes v₀ c₀ Z τ n n' n₁ n₂ l₄ n₅ ∧
        t.flatHeight e R ((n : Equiv.Perm (ToralPoint D ℚ)) v - v) = b

/-- The formula and the existence of index data give the translation form of
`FibreLawStatement`, its case `g = g' = 1`: graded translations with the same grade maps and
central height in two realizations have the same fibre laws. -/
theorem fibreLaw_translation_of_hecke
    (hF : HeckeFormulaStatement.{i,x,y,r,u,w}) (hF' : HeckeFormulaStatement.{i,x,y,r,u',w})
    (hI : HeckeIndexStatement.{i,x,y,r,u,w})
    : FibreLawTranslationStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v v' N
    hN hD he h₀ hv hv' Y Y' Z U U' J J' b τ m m' hm hm' hb hb' H
  obtain ⟨c₀, n, n', n₁, n₂, n₅, l₄, hc, hx, hn⟩ :=
    hI hN hD he h₀ hv hv' U J b τ m hm hb
  rw [hF hN hD he h₀ hv hv' U J b τ m hm hb hc n n' n₁ n₂ n₅ l₄ hx hn H,
    hF' hN hD he h₀ hv hv' U' J' b τ m' hm' hb' hc n n' n₁ n₂ n₅ l₄ hx hn H]

end Langlands.Endoscopy.Weighted.Facet
