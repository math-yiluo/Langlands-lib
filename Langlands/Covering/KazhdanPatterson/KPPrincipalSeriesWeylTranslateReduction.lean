import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacterWeylTwist
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityInputStatements
import Langlands.Covering.KazhdanPatterson.WeylMatrices

/-! # Reduction of Weyl-translate isomorphisms to adjacent transpositions -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section AtCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- The rank-one input at a fixed cover: if the root character of `ω'` at an adjacent pair of
positions differs from the absolute value and from its inverse, then the genuine principal series
of `ω'` is isomorphic to that of its pullback by a lift of the transposition of the two
positions. -/
def KPSimpleWeylTranslateAtCover : Prop :=
  ∀ (P : KPPrincipalSeriesCharacter σ D ε) (i j : Fin r), i.val + 1 = j.val →
    kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j ≠ kpAbsoluteValueCharacter F →
    kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j ≠ (kpAbsoluteValueCharacter F)⁻¹ →
    ∀ (g : σ.Extension) (hg : projection σ g = permutation r F (Equiv.swap i j)),
      Nonempty ((P.principalSeries hn).obj ≅ ((P.weylTwist hg).principalSeries hn).obj)

private theorem nonempty_iso_of_word {s : ℕ}
    {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t u : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (h₁ : KPSimpleWeylTranslateAtCover D ε hn H c hA hσ) (l : List (Fin s)) :
    ∀ (P Q : KPPrincipalSeriesCharacter σ D ε),
      IsKPRootNonresonant σ H c hA hσ P.centralCharacter →
      ∀ (w : Equiv.Perm (Fin (s + 1))), (l.map simpleSwap).prod = w →
      ∀ (g : σ.Extension) (hg : projection σ g = permutation (s + 1) F w),
        kpWeylTwist σ hg P.centralCharacter = Q.centralCharacter →
        Nonempty ((P.principalSeries hn).obj ≅ (Q.principalSeries hn).obj) := by
  induction l with
  | nil =>
    intro P Q _ w hw g hg hQ
    subst hw
    exact KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn P Q
      ((kpWeylTwist_one σ hg P.centralCharacter).symm.trans hQ)
  | cons a l ih =>
    intro P Q hP w hw g hg hQ
    subst hw
    obtain ⟨g₂, hg₂⟩ := projection_surjective σ (permutation (s + 1) F (l.map simpleSwap).prod)
    obtain ⟨g₁, hg₁⟩ := projection_surjective σ (permutation (s + 1) F (simpleSwap a))
    have hg₁₂ : projection σ (g₁ * g₂) =
        permutation (s + 1) F (simpleSwap a * (l.map simpleSwap).prod) := by
      rw [map_mul, hg₁, hg₂, map_mul]
    let R := P.weylTwist hg₂
    obtain ⟨e₁⟩ := ih P R hP _ rfl g₂ hg₂ rfl
    have hR : IsKPRootNonresonant σ H c hA hσ R.centralCharacter := hP.kpWeylTwist σ H c hA hσ hg₂
    have hne : a.castSucc ≠ a.succ := (Fin.castSucc_lt_succ (i := a)).ne
    obtain ⟨e₂⟩ := h₁ R a.castSucc a.succ (by simp) (hR _ _ hne).1 (hR _ _ hne).2 g₁ hg₁
    obtain ⟨e₃⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn (R.weylTwist hg₁) Q (by
      rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
        KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
        kpWeylTwist_kpWeylTwist σ hg₁ hg₂ hg₁₂, ← hQ]
      exact kpWeylTwist_eq σ hg₁₂ hg _)
    exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩

/-- At a fixed cover, the rank-one input gives isomorphisms for every Weyl element: if all root
characters of the central character of `P` are non-resonant and `Q` has the Weyl twist of that
central character, the genuine principal series of `P` and `Q` are isomorphic. -/
theorem nonempty_principalSeries_iso_of_kpWeylTwist
    (h₁ : KPSimpleWeylTranslateAtCover D ε hn H c hA hσ) (P Q : KPPrincipalSeriesCharacter σ D ε)
    (hP : IsKPRootNonresonant σ H c hA hσ P.centralCharacter) {w : Equiv.Perm (Fin r)}
    {g : σ.Extension} (hg : projection σ g = permutation r F w)
    (hQ : kpWeylTwist σ hg P.centralCharacter = Q.centralCharacter) :
    Nonempty ((P.principalSeries hn).obj ≅ (Q.principalSeries hn).obj) := by
  cases r with
  | zero =>
    have hw : w = 1 := Subsingleton.elim _ _
    subst hw
    rw [kpWeylTwist_one σ hg] at hQ
    exact KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn P Q hQ
  | succ s =>
    exact nonempty_iso_of_word D ε hn H c hA hσ h₁ _ P Q hP w (weylReducedWord_prod w) g hg hQ

end AtCover

/-- Rank-one input for the parameter-`c` Kazhdan–Patterson cover with the normalized diagonal
section: for every open local splitting and faithful coefficient character, an adjacent
transposition whose root character is non-resonant gives an isomorphism of genuine principal
series. -/
def KPSimpleWeylTranslateStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y),
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    let hσ (t v : Fin r → Fˣ) : σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun i => hψ (TypeARoot.simple i))
        (inverseHilbertPairing_mul_swap hζ H hH) t v
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      KPSimpleWeylTranslateAtCover D ε hn H c hA hσ

/-- The Weyl-translate isomorphism follows from its rank-one case. -/
theorem kpPrincipalSeriesWeylTranslate_of_simple (h : KPSimpleWeylTranslateStatement.{u}) :
    KPPrincipalSeriesWeylTranslateStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ _ hA σ hσ D ε Ω hΩ ω₁' ω₂' hΩι ω₁ ω₂ hc₁ hc₂
    hω₁ hω₂ hroot w g hg htw
  let P : KPPrincipalSeriesCharacter σ D ε := ⟨Ω, hΩ, ω₁', hc₁, hω₁⟩
  let Q : KPPrincipalSeriesCharacter σ D ε := ⟨Ω, hΩ, ω₂', hc₂, hω₂⟩
  exact nonempty_principalSeries_iso_of_kpWeylTwist D ε hn H c hA hσ
    (h F r n hζ hn H hH c hc ψ hψ D ε) P Q
    ((isKPRootNonresonant_iff σ H c hA hσ _).mpr hroot) hg htw

end Langlands.KazhdanPatterson
