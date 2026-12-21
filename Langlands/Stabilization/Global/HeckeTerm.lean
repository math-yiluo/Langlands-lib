import Langlands.Stabilization.Global.HeckeMatching

/-! # The contribution of one datum to the Hecke decomposition -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum

namespace HeckeMatching
variable {F : Type} [Field F] [NumberField F] {X Y : HeckeStage F}

/-- A level expansion on the ambient tests of the stable summand for one datum.
The formula on classes allows any matching test on the auxiliary group. -/
structure Term (M : HeckeMatching X Y) (S : Finset (FinitePlace F))
    (L : Y.D.space →ₗ[ℂ] ℂ) (P : Y.U.LevelParts Y.D) (A : Y.U.ClassParts Y.D)
    (R : X.Level S →ₗ[ℂ] (↥(X.U.CAAt X.D S) →₀ ℂ)) : Prop where
  level : ∀ (f : X.Level S) (g : Y.Level S), M.Matches (includeLevel f) (includeLevel g) →
    ∀ a, R f a = M.levelTerm (P S g) a
  total : ∀ (f : X.Level S) (g : Y.D.space), M.Matches (includeLevel f) g →
    (R f).sum (fun _ z => z) = L g
  bound : ∀ b : X.D.Bound, ∃ C : Finset (X.U.CAAt X.D S),
    ∀ f : X.Level S, X.D.HasBound b f.val → (R f).support ⊆ C
  eigen : ∀ (h : X.U.SphericalTest S) (f u : X.Level S), u.val = convolve h f.val →
    ∀ a, R u a = transform h a.val * R f a
  group : ∀ (f : X.Level S) (g : Y.D.space), M.Matches (includeLevel f) g →
    Finsupp.mapDomain classOf (R f) = M.classTerm id (A g)

end HeckeMatching

/-- The fundamental lemma, Satake compatibility and stability transport the
lower group's expansion to a linear family on the ambient level. -/
def HeckeTermStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X Y : HeckeStage F) (M : HeckeMatching X Y)
    (S : Finset (FinitePlace F)), X.V ⊆ S → M.Lifts → M.AtLevel S →
    (∀ (h : X.U.SphericalTest S) (f : X.Level S), ∃ u : X.Level S, u.val = convolve h f.val) →
    ∀ (L : Y.D.space →ₗ[ℂ] ℂ) (P : Y.U.LevelParts Y.D) (A : Y.U.ClassParts Y.D),
      Y.StableExpansion L P A →
      (∀ (g : Y.Level S) (b : Y.U.CAAt Y.D S), b ∈ (P S g).support →
        ∃! a : X.U.CAAt X.D S, M.RelatedAt b a ∧ M.T.transfer.val (classOf b) = classOf a) ∧
      (∃! R, M.Term S L P A R)

end Langlands.Stabilization.Global
