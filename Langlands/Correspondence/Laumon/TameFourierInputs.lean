import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TameFourier

/-!
# The inputs of the Kummer, Gauss and Fourier formulas

`Langlands.Henniart.Laumon.KummerGaussFourierStatement` (Laumon 1987, Lemme (1.4.3.1) and
Proposition (1.4.3.2), pp. 149–150) collects seven clauses. This module separates them into
independent inputs and states the reduction of the whole statement to them:

* `KummerLineBoundaryVanishingStatement`: for a nontrivial Kummer character `χ`, the derived
  restriction to the origin of `Rj_* K_χ` vanishes. By the open–closed triangle
  `j_! j^* M → M → i_* i^* M →` and `j^* Rj_* K_χ ≅ K_χ`, this is equivalent to the cleanliness
  `Rj_* K_χ ≅ j_! K_χ` of Laumon's Lemme (1.4.3.1).
* `GaussLineRankStatement`: Laumon (1.4.3.2)(i), the geometric Gauss line is free of rank one in
  degree `0`.
* `KummerFourierTransformStatement`: Laumon (1.4.3.2)(iii), the Fourier transform of `j_! K_χ[1]`.
* `ArithmeticFourierPunctualStatement` and `ArithmeticFourierConstantStatement`: the transforms
  of the skyscraper at the origin and of the unit, `FTψ(δ₀) ≅ E_{A'}[1]` (Laumon, Théorème
  (1.4.2.1)(i), p. 149, at the point `0`) and `FTψ(E_A) ≅ δ_{0'}(-1)[-1]` (Laumon, Proposition
  (1.2.2.2), p. 142).
* `KummerGaussFourierReductionStatement`: these five inputs imply
  `KummerGaussFourierStatement`. The two clauses on bounded constructibility of the Kummer
  lines are not inputs: they hold for every character.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Vanishing of the Kummer line at the boundary** (Laumon 1987, Lemme (1.4.3.1), p. 150,
whose proof refers to SGA 4½ *Sommes trig.* (4.20)). For a nontrivial character `χ` of
`μ_n(k) = ⟨ζ₀⟩ ≅ ℤ/n`, the derived restriction `Li₀^* Rj_* K_χ` to the origin
`i₀ : Spec k → A` of the derived direct image of the Kummer line along `j : 𝔾_m ↪ A` is zero.
Geometrically its cohomology is the cohomology of the tame inertia at `0`, which acts on `K_χ`
through the nontrivial character `χ`. With `j^* Rj_* K_χ ≅ K_χ` and the open–closed triangle on
`A`, this vanishing is equivalent to the isomorphism `j_! K_χ ≅ Rj_* K_χ` of the lemma. -/
def KummerLineBoundaryVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)), χ ≠ 1 →
    IsZero ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
        (fourierOrigin k).left).leftDerivedFunctor.obj
      ((CondensedRing.lowerStar (Profinite.padicAlgClRingObj ℓ)
          (puncturedLineInclusion k)).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ))))

/-- **The Gauss line has rank one** (Laumon 1987, Proposition (1.4.3.2)(i), p. 150, and SGA 4½
*Sommes trig.* (4.3)(i)). For nontrivial characters `χ` of `μ_n(k) = ⟨ζ₀⟩` and `ψ` of `k`, the
pullback of the Gauss line `RΓ_c(𝔾_m ⊗ k̄, K_χ ⊗ Lψ)[1]` to `Spec k̄` is the free module of rank
one in degree `0`: `H_c^i(𝔾_m ⊗ k̄, K_χ ⊗ Lψ)` vanishes for `i ≠ 1` and has rank one for
`i = 1`. -/
def GaussLineRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → χ ≠ 1 →
    Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).leftDerivedFunctor.obj
        (gaussLine k ℓ n hζ₀ χ ψ) ≅
      (DerivedCategory.singleFunctor _ 0).obj (Mod.regular
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of (AlgebraicClosure k))))))

/-- **The Fourier transform of a Kummer line** (Laumon 1987, Proposition (1.4.3.2)(iii),
p. 150). For nontrivial characters `χ` of `μ_n(k) = ⟨ζ₀⟩` and `ψ` of `k`,
`FTψ(j_! K_χ[1]) ≅ j'_! K_{χ⁻¹}[1] ⊗ G(χ, ψ)`, where `j_!` is extension by zero along
`𝔾_m ↪ A` and the Gauss line `G(χ, ψ)` is pulled back to `A'`, as arithmetic complexes. -/
def KummerFourierTransformStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (n : ℕ) [NeZero n] (ζ₀ : k) (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → χ ≠ 1 →
    Nonempty ((ambientArithmeticFourier k ℓ ψ).obj ((shiftFunctor _ (1 : ℤ)).obj
        ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ)
          (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ)))) ≅
      (tensorRight ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
          (affineLine k ↘ Spec (.of k))).leftDerivedFunctor.obj (gaussLine k ℓ n hζ₀ χ ψ))).obj
        ((shiftFunctor _ (1 : ℤ)).obj
          ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ)
            (Compactification.ofIsOpenImmersion (puncturedLineInclusion k))).obj
            ((DerivedCategory.singleFunctor _ 0).obj (kummerLine k ℓ n hζ₀ χ⁻¹)))))

/-- **The punctual formula** (Laumon 1987, Théorème (1.4.2.1)(i), p. 149, first formula, at the
point `s = 0` and for `F = E`; it follows from Définition (1.2.1.1), p. 141, by proper base
change and the projection formula). For a nontrivial character `ψ`, the transform of the
skyscraper `δ₀ = i₀,* E` at the origin of `A` is the shifted unit `E_{A'}[1]`, as arithmetic
complexes. -/
def ArithmeticFourierPunctualStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    Nonempty ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
        ((boundedConstructibleLowerStarOfIsProper ℓ (fourierOrigin k)).obj (𝟙_ _)) ≅
      (shiftFunctor _ (1 : ℤ)).obj (𝟙_ _))

/-- **The constant formula** (Laumon 1987, Proposition (1.2.2.2), p. 142, for `S = Spec k`,
`r = 1` and `L = E`, which gives `FTψ(E_A[1]) ≅ δ_{0'}(-1)`). For a nontrivial character `ψ`,
the transform of the unit `E_A` is the skyscraper at the origin of `A'` of the Tate twist
`E(-1)` placed in degree `1`, `δ_{0'}(-1)[-1]`, as arithmetic complexes. -/
def ArithmeticFourierConstantStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    Nonempty ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (𝟙_ _) ≅
      (boundedConstructibleLowerStarOfIsProper ℓ (fourierOrigin k)).obj
        (boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-1)))

/-- **Reduction of the Kummer, Gauss and Fourier formulas to their inputs**. The boundary
vanishing of the Kummer lines, the rank of the Gauss line, the transform of a Kummer line and
the punctual and constant formulas imply `KummerGaussFourierStatement`. -/
def KummerGaussFourierReductionStatement : Prop :=
  KummerLineBoundaryVanishingStatement.{u} → GaussLineRankStatement.{u} →
    KummerFourierTransformStatement.{u} → ArithmeticFourierPunctualStatement.{u} →
    ArithmeticFourierConstantStatement.{u} → KummerGaussFourierStatement.{u}

end Langlands.Henniart.Laumon
