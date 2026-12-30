import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferHeckeOperators

/-! # Simultaneous trace transport to one factor of the finite adelic group -/

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open _root_.CategoryTheory Langlands.Global KottwitzUnramified LevelHecke

/-- One equivariant endomorphism accounts for the difference of the two traces
at every compatible product level. The local test acts through the second factor. -/
def RegularCellAwayTraceStatement : Prop :=
  ∀ {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
    {G H Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Γ]
    (τ : AlgebraInvolution ℚ A)
    (X : Action (SmoothRep.{0,0,0} ℂ τ.FiniteAdelicPoints) Γ), X.V.IsAdmissible →
    ∀ (γ : Γ) (n : ℕ) (e : τ.FiniteAdelicPoints ≃ₜ* G × H)
      (R : CompactOpenLevel H) (y : H) (p : ℕ) [Fact p.Prime]
      (Lp : Subgroup (τ.Points (FiniteCompletion ℚ (rationalPrimePlace p))))
      (f : LevelHeckeAlgebra ℚ Lp), (∀ x, (e (localInclusion p τ x)).1 = 1) →
    ∃ V : SmoothRep.{0,0,0} ℂ G, V.IsAdmissible ∧
    ∃ u : V.representation.IntertwiningMap V.representation,
    ∀ (J : CompactOpenLevel G) (U : CompactOpenLevel τ.FiniteAdelicPoints),
      U.subgroup.map e.toMulEquiv.toMonoidHom = J.subgroup.prod R.subgroup →
      ∀ (Kaway : Subgroup (τ.PrimeToPoints p))
        (hsplit : U.subgroup.map (τ.finiteAdelicPointsSplit p
            (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (Lp.comap (τ.dividingLocalMap p
            ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
        (g : τ.FiniteAdelicPoints), (e g).2 = y →
      (n : ℂ) * LinearMap.trace ℂ _ (heckeOperator X.V.representation U U g ∘ₗ
          fixedGroupOperator X U.subgroup γ) -
        LinearMap.trace ℂ _ (heckeOperator X.V.representation U U g ∘ₗ
          splitLocalHeckeAction X.V.representation hsplit f) =
        LinearMap.trace ℂ _ (heckeOperator V.representation J J (e g).1 ∘ₗ
          fixedVectorsMap u J.subgroup)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
