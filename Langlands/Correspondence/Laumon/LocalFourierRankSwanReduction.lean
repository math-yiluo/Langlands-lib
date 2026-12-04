import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LocalFourierRankSwan
import Langlands.Correspondence.Laumon.CanonicalExtensionLisse
import Langlands.Correspondence.Laumon.InfinityEndLisseProof
import Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange

/-!
# Reduction of the rank and Swan conductor of `F^(0,∞')` to the global transform

Laumon 1987, (2.5.5), printed pp. 167–168, proves Théorème (2.4.3)(i) b) as follows. For a
lisse input `V` at the origin, choose a lisse sheaf `F` on `𝔾_m` with `F|η₀ ≅ V`, tame at `∞`,
and let `M` be Laumon's transform `Fψ(j_!F)`, here `FTψ(j_!F[1])[-1]`. The restriction of `M`
to the punctured trait at `∞'` is `F^(0,∞')(V)`, the generic rank of `M` is `r(V) + s(V)`, and
its Swan conductor at `∞'` is `s(V)`.

This module states the identification and the two numerical facts as propositions about `M`.
It proves that they imply `LocalFourierZeroInfinityRankSwanStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open LocalNumerical

section Global

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The unshifted transform `M = FTψ(j_!F[1])[-1]` of the extension by zero of a lisse sheaf `F`
on `𝔾_m`, as in `FourierZeroExtensionRanksStatement`. -/
abbrev zeroExtensionTransform (ψ : AddChar k (PadicAlgCl ℓ))
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (shiftFunctor _ (-1 : ℤ)).obj
    ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))

end Global

/-- **The generic monodromy of `FTψ(j_!F)` at `∞'` is `F^(0,∞')(V)`** (Laumon 1987, (2.5.5),
printed p. 168, from (2.3.3.1)(iii), Lemme (2.4.2.1)(i) and (iii), p. 162, and (2.5.3); the text
of (2.5.5) prints (2.4.2.1)(ii), but the comparison for the origin summand with target `∞'` is
clause (i), with uniformizers `π ↦ x` and `π' ↦ 1/x'`). Let `ψ ≠ 1`, `F` a lisse
sheaf on `𝔾_m` tame at `∞` whose restriction to the punctured trait at the origin is isomorphic
to `V`, and `M = FTψ(j_!F[1])[-1]`. For every compatible system `S`, the field monodromy of
`(𝓗⁰M)|η_∞'` is linearly isomorphic to the local Fourier stalk `F^(0,∞')(V)`, and the
isomorphism intertwines the arithmetic Galois actions. -/
def LocalFourierZeroInfinityGlobalMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (S : LocalFourierSystem k) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
      (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
      IsTameLisseAt k ℓ .infinity F →
      Nonempty (F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V) →
      let W := fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ (zeroExtensionTransform k ℓ ψ F) 0)
      ∃ θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj (localFourierZeroInfinity ℓ ψ V),
        IsLocalFourierStalkIdentification ℓ (localFourierZeroInfinityAction ℓ ψ S V) W θ

/-- **Rank and Swan conductor of `FTψ(j_!F)` at `∞'`** (Laumon 1987, (2.5.5), printed p. 168,
from (2.3.1.3)(i), Fourier inversion and the Grothendieck–Ogg–Shafarevich formula). Let `ψ ≠ 1`,
`F` a lisse sheaf on `𝔾_m` tame at `∞` whose restriction to the punctured trait at the origin is
isomorphic to `V`, of rank `r` and Swan conductor `s`, and `M = FTψ(j_!F[1])[-1]`. The local
monodromy of `𝓗⁰M` at `∞'` has rank `r + s` and Swan conductor `s`. -/
def LocalFourierZeroInfinityGlobalRankSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
      IsTameLisseAt k ℓ .infinity F →
      Nonempty (F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V) →
      let A := fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V
      let s := ladicSwan (MonoidHom.id _) (A.restrict (completionRestriction k))
      let N := infinityMonodromy k ℓ (zeroExtensionTransform k ℓ ψ F) 0
      (N.rank : ℝ) = (A.rank : ℝ) + s ∧ ladicSwan (MonoidHom.id _) N = s

/-- The global monodromy comparison and the global rank and Swan conductor imply the rank and
Swan conductor formulas for `F^(0,∞')`. -/
def LocalFourierZeroInfinityRankSwanReductionStatement : Prop :=
  LocalFourierZeroInfinityGlobalMonodromyStatement.{u} →
    LocalFourierZeroInfinityGlobalRankSwanStatement.{u} →
      LocalFourierZeroInfinityRankSwanStatement.{u}

/-- Choose the lisse extension `F` of `V`, tame at `∞`. The field monodromy of `(𝓗⁰M)|η_∞'`
is a continuous finite-model representation; the comparison identifies it with the stalk,
and its restriction to the completion is the local monodromy of `M` at `∞'`. -/
theorem localFourierZeroInfinityRankSwanReduction :
    LocalFourierZeroInfinityRankSwanReductionStatement.{u} := by
  intro hMonodromy hRankSwan k _ _ ℓ _ hℓ ψ hψ S V
  obtain ⟨F, hF, hTame⟩ := exists_lisse_upperStar_puncturedEndToGm k ℓ hℓ.out.symm .zero V
  have hTame' : IsTameLisseAt k ℓ .infinity F := hTame
  obtain ⟨θ, hθ⟩ := hMonodromy k ℓ ψ hψ S F V hTame' hF
  obtain ⟨hRank, hSwan⟩ := hRankSwan k ℓ ψ hψ F V hTame' hF
  have hW := (ladicFieldMonodromyStatement.{u, u + 1}.1 ℓ (endField k) (endGenericClosure k)).1
    (infinityEndLisseSheaf k ℓ (zeroExtensionTransform k ℓ ψ F) 0)
  have hN := infinityMonodromy_eq_of_isAdicLisseSheaf k ℓ (zeroExtensionTransform k ℓ ψ F) 0
    (infinityEndLisse k ℓ (zeroExtensionTransform k ℓ ψ F) 0)
  refine ⟨_, θ, hθ, hW.1, hW.2, ?_, ?_⟩
  · rw [hN] at hRank
    exact hRank
  · rw [hN] at hSwan
    exact hSwan

end Langlands.Henniart.Laumon
