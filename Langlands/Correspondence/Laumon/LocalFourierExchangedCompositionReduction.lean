import Langlands.Correspondence.Laumon.FourierEndFunctors
import Langlands.Correspondence.Laumon.LocalFourierLisseLift
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.FourierRealization

/-!
# Reduction of the exchanged composition of local Fourier transforms

Laumon 1987, (2.5.6), p. 169, first constructs the functorial isomorphism
`a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V` for every `V` (placed at the origin of the line in the proof),
then states that the analogous construction gives `a^* F^(0',∞)(F^(∞,0')(V))(1) ≅ V` for `V`
with all slopes `< 1` (placed at infinity), and uses also the isomorphisms obtained by exchanging
the roles of the traits `T` and `T'`. With the two lines exchanged, the latter is the isomorphism
`a'^* F^(0,∞')(F^(∞',0)(W))(1) ≅ W`, functorial in a lisse sheaf `W` at the dual infinity `∞'`
with all slopes `< 1`, which is `LocalFourierExchangedCompositionStatement`. The analogous
calculation runs as follows.

1. Let `F` be the canonical extension of `W` to the punctured line, tamely ramified at the
   origin (Laumon (2.2.2.2)), and `M` the Fourier–Deligne transform of its extension by zero
   `j_!F`, in Laumon's normalization (`j_!F` is a sheaf in degree `0`). By (2.3.1.3)(i), as in
   the computation of (2.5.5), p. 168, the restriction of `M` to the complement of the origin is
   a lisse sheaf of rank `r(W)` placed in degree `0`. At the origin, the additive rank of `M` (the
   alternating sum of the ranks of its cohomology, (2.2.1), p. 155) is `s(W)`. The stalk of `M`
   at the origin need not be concentrated in one degree: for constant `F` (trivial `W`) its
   geometric stalk is `RΓ_c(𝔾_m, ℚ̄_ℓ)[1]`, with cohomology of rank one in degrees `0` and `1`,
   while `s(W) = 0`.
2. By (2.3.2.1)(iii) and (2.4.2.1)(ii), the degree-zero vanishing cycles `R⁰Φ` of `M` at the
   origin compute `F^(∞',0)(W)`. They are the vanishing cycles of the whole complex `M`; its
   stalk at the origin enters the vanishing-cycles triangle ((2.3.2), p. 160).
3. By (2.3.3.1)(iii) and (2.4.2.1), the restriction of `M` to the punctured trait at infinity
   is the local transform at the origin of the restriction of `F` there, which is tame by
   (2.5.3) since `F` is tamely ramified at the origin, plus the local transform of `W` at
   infinity, which vanishes by the slope vanishing of (2.5.4) because the slopes of `W` are
   `< 1`. So `M` is tamely ramified at infinity.
4. Involutivity of the Fourier–Deligne transform ((1.2.2.1), Corollaire (1.2.2.3)) identifies
   the second transform of `j_!F` with the pullback of `j_!F(-1)` by the negation of the line
   carrying `F`, functorially in `F` and hence in `W`. Its restriction to the punctured trait at
   `∞'` is therefore `a'^*W(-1)`.
5. By (2.3.3.1)(iii), the restriction of the second transform to the punctured trait at `∞'` is
   the sum of local contributions of `M` at its singular points and at infinity. By
   (2.4.2.1)(iii) the term at infinity is the local transform `F^(∞,∞')` of the restriction of
   `M` to the punctured trait at infinity, a tame module by step 3, so it vanishes ((2.5.3)); and
   `M` is lisse away from the origin. Lemma (2.4.2.1)(i) identifies the contribution of the
   origin only for an input that is an extension by zero at the origin, and by step 1 the stalk
   of `M` there need not vanish. The comparison needed is its form for perverse inputs (here
   the perverse complex `M[1]`), through the vanishing cycles at the origin: the contribution
   of the origin is `F^(0,∞')` of the vanishing cycles of step 2.

Steps 4 and 5 give `a'^*W(-1) ≅ F^(0,∞')(F^(∞',0)(W))`. In the Library, both transforms are
the transform `boundedConstructibleArithmeticFourier` of the single line `fourierLine k`, and the
extension by zero is taken of `F` shifted by `1`. The first transform is then `M[1]`, a perverse
complex: its restriction to the complement of the origin is a lisse sheaf placed in degree `-1`,
its stalk at the origin may have cohomology in degrees `-1` and `0`, and the vanishing cycles
`R⁰Φ` of step 2 are its vanishing cycles in degree `-1`. The second transform is taken of the
whole complex `M[1]`. The end `∞'` is the punctured trait at infinity of that line, and the
restriction of the second transform to it is read off in degree `-1` (the cohomology sheaf
`𝓗⁻¹`).

This module states the two global inputs of that argument as statements natural in the input,
and derives `LocalFourierExchangedCompositionStatement` from them, from the concentration of the
local Fourier transforms (`LocalFourierConcentrationStatement`) and from the inversion formula
(`ArithmeticFourierInversionStatement`, the Library's form of step 4). It does not prove the two
global inputs.

* `InversionTargetInfinityRestrictionStatement` (the restriction in step 4): for a lisse sheaf
  `F` on `𝔾_m = A - {0}`, the reflected Tate-corrected restriction to `η_∞` of
  `𝓗⁻¹(a^*(j_!F[1])(-1))` is `F|η_∞'`, naturally in `F`. It involves no Fourier transform.
* `LocalFourierExchangedDoubleTransformStatement` (steps 1–3 and 5): there is a functor `Can`
  from the lisse sheaves at `∞'` to the lisse sheaves on `𝔾_m`, whose restriction to `η_∞'` is
  isomorphic to the identity, such that `W ↦ 𝓗⁻¹(FTψ(FTψ(j_!Can(W)[1])))|η_∞` lifts
  `F^(0,∞')` on the inputs `G(W)` for every lisse lift `G` of `F^(∞',0)` on the inputs with
  slopes `< 1`.

## Main results

* `LocalFourierExchangedCompositionReduction`: the implication from
  `LocalFourierConcentrationStatement`, `ArithmeticFourierInversionStatement` and the two
  statements above to `LocalFourierExchangedCompositionStatement`.
* `localFourierExchangedCompositionReduction`: its proof.
* `nonempty_iso_of_doubleTransform`: the category-theoretic assembly used in the proof.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

section Statements

/-- **The inversion target at infinity.** For a finite field `k` and a prime `ℓ` different from
its characteristic, consider the functor on lisse sheaves `F` on `𝔾_m = A - {0}` that takes the
shifted extension by zero `j_!F[1]` to the affine line `A`, applies the target
`K ↦ a^*K ⊗ ℚ̄_ℓ(-1)` of the Fourier inversion formula (`a(x) = -x`, as in
`ArithmeticFourierInversionStatement`), takes the cohomology sheaf `𝓗⁻¹`, restricts it to the
punctured trait at infinity regarded as the end `∞'` (`lineEndCohomologyFunctor`), and applies
the reflected Tate twist `W ↦ a'^*W(1)` (`localFourierReflectionTateFunctor`). It is naturally
isomorphic to the restriction `F ↦ F|η_∞'` along `puncturedEndToGm k .dualInfinity`
(`gmEndRestriction`). This is the restriction to `η_∞'` in step 4 of the module docstring (the
exchanged analogue of Laumon (2.5.6), p. 169), with the reflection and Tate twist of the target
of the inversion formula moved to the other side. -/
def InversionTargetInfinityRestrictionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    Nonempty ((zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k) ⋙ shiftFunctor _ (1 : ℤ)) ⋙
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierNegation k) ⋙
          tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)) ⋙
        lineEndCohomologyFunctor k ℓ .dualInfinity (-1) ⋙
          localFourierReflectionTateFunctor ℓ .dualInfinity ≅
      gmEndRestriction k ℓ .dualInfinity)

/-- **The double transform of an extension computes `F^(0,∞')` of `F^(∞',0)`** (steps 1–3 and
5 of the module docstring: the exchanged analogue of Laumon (2.5.6), p. 169, using (2.3.1.3),
(2.3.2.1), (2.3.3.1), (2.4.2.1), (2.5.3), (2.5.4) and the comparison at the origin for perverse
inputs through vanishing cycles). For a finite field `k`, a prime `ℓ` different from its
characteristic, a nontrivial character `ψ` and a compatible system `S`, there is a functor `Can` from the lisse sheaves at `∞'` to the lisse sheaves on `𝔾_m` whose
composite with the restriction to `η_∞'` is isomorphic to the identity, such that for every lisse
lift `G` of the exchanged transform `F^(∞',0)` (the phase `.infinityZero`) on the inputs with
all slopes `< 1`, the functor `W ↦ 𝓗⁻¹(FTψ(FTψ(j_!Can(W)[1])))|η_∞` is a lisse lift of
`F^(0,∞')` (the phase `.zeroInfinity`) on the inputs `G(W)`. In Laumon's argument `Can` is the
canonical extension (Laumon (2.2.2.2)). -/
def LocalFourierExchangedDoubleTransformStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    ∃ Can : LocalFourierEndLisse k ℓ .dualInfinity ⥤ ProEtale.LisseSheaf ℓ (gmOpen k),
      Nonempty (Can ⋙ gmEndRestriction k ℓ .dualInfinity ≅ 𝟭 _) ∧
      ∀ G : LocalFourierSlopeLisse k ℓ ⥤ LocalFourierEndLisse k ℓ .zero,
        IsLocalFourierLisseLift ℓ ψ .infinityZero S
            (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) G →
          IsLocalFourierLisseLift ℓ ψ .zeroInfinity S G
            (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ) ⋙ Can ⋙
              (zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k) ⋙ shiftFunctor _ (1 : ℤ)) ⋙
              boundedConstructibleArithmeticFourier k ℓ ψ ⋙
              boundedConstructibleArithmeticFourier k ℓ ψ ⋙
              lineEndCohomologyFunctor k ℓ .dualInfinity (-1))

/-- **Reduction of the exchanged composition** (the exchanged analogue of Laumon (2.5.6),
p. 169): the concentration of the local Fourier transforms
(`LocalFourierConcentrationStatement`), the inversion formula
(`ArithmeticFourierInversionStatement`), the computation of the inversion target at infinity
(`InversionTargetInfinityRestrictionStatement`) and the double-transform computation
(`LocalFourierExchangedDoubleTransformStatement`) imply
`LocalFourierExchangedCompositionStatement`. -/
def LocalFourierExchangedCompositionReduction : Prop :=
  LocalFourierConcentrationStatement.{u} → ArithmeticFourierInversionStatement.{u} →
    InversionTargetInfinityRestrictionStatement.{u} →
    LocalFourierExchangedDoubleTransformStatement.{u} →
    LocalFourierExchangedCompositionStatement.{u}

end Statements

section Assembly

/-- The assembly of the reduction in an arbitrary situation of functors: if `G ⋙ F` is isomorphic
to `ι ⋙ Can ⋙ j ⋙ FT ⋙ FT ⋙ H`, `FT ⋙ FT` to `T`, `j ⋙ T ⋙ H ⋙ RT` to `res`, and `Can ⋙ res`
to the identity, then `G ⋙ F ⋙ RT` is isomorphic to `ι`. -/
theorem nonempty_iso_of_doubleTransform {A B C D Z : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category Z] (ι : A ⥤ B) (Can : B ⥤ C) (j : C ⥤ D)
    (FT T : D ⥤ D) (H : D ⥤ B) (RT : B ⥤ B) (res : C ⥤ B) (G : A ⥤ Z) (F : Z ⥤ B)
    (e₁ : G ⋙ F ≅ ι ⋙ Can ⋙ j ⋙ FT ⋙ FT ⋙ H) (e₂ : FT ⋙ FT ≅ T)
    (e₃ : j ⋙ T ⋙ H ⋙ RT ≅ res) (e₄ : Can ⋙ res ≅ 𝟭 B) :
    Nonempty (G ⋙ F ⋙ RT ≅ ι) :=
  ⟨Functor.isoWhiskerRight e₁ RT ≪≫
    Functor.isoWhiskerLeft (ι ⋙ Can ⋙ j) (Functor.isoWhiskerRight e₂ (H ⋙ RT)) ≪≫
    Functor.isoWhiskerLeft (ι ⋙ Can) e₃ ≪≫ Functor.isoWhiskerLeft ι e₄ ≪≫ Functor.rightUnitor ι⟩

end Assembly

/-- **Proof of the reduction.** Concentration gives a system `S₀` for which every local Fourier
stalk is a continuous finite-model representation; by `localFourierStalkAction_eq_of_systems` this
holds for every system `S`, so `exists_isLocalFourierLisseLift` gives lisse lifts `F` of
`F^(0,∞')` on all inputs and `G` of `F^(∞',0)` on the inputs with slopes `< 1`. Precomposing `F`
with `G` gives a lift of `F^(0,∞')` on the inputs `G(W)` (`IsLocalFourierLisseLift.precomp`); so
does the double-transform functor of
`LocalFourierExchangedDoubleTransformStatement`, and the two are isomorphic by
`nonempty_iso_of_isLocalFourierLisseLift`. The inversion formula and
`InversionTargetInfinityRestrictionStatement` then identify `G ⋙ F ⋙ a'^*(-)(1)` with the
inclusion (`nonempty_iso_of_doubleTransform`). -/
theorem localFourierExchangedCompositionReduction :
    LocalFourierExchangedCompositionReduction.{u} := by
  intro hconc hinv hres hdt k _ _ ℓ _ _ ψ hψ S
  obtain ⟨S₀, hS₀⟩ := hconc k ℓ ψ hψ
  have hfm : ∀ (φ : LocalFourierPhase) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
      IsContinuousFiniteModelStalk ℓ (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))
        (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V)) := by
    intro φ V
    obtain ⟨-, -, h⟩ := hS₀ φ V
    have e : localFourierStalkAction ℓ ψ φ S₀ (localFourierInput ℓ V) =
        localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V) :=
      funext (localFourierStalkAction_eq_of_systems ℓ ψ φ S₀ S _)
    rw [e] at h
    exact h
  obtain ⟨F, hF⟩ := exists_isLocalFourierLisseLift ℓ ψ .zeroInfinity S .dualInfinity
    (𝟭 (LocalFourierEndLisse k ℓ .zero)) (fun V => hfm .zeroInfinity V)
  obtain ⟨G, hG⟩ := exists_isLocalFourierLisseLift ℓ ψ .infinityZero S .zero
    (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) (fun W => hfm .infinityZero W.obj)
  obtain ⟨Can, ⟨e₄⟩, hCan⟩ := hdt k ℓ ψ hψ S
  have hGF : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S G (G ⋙ F) := hF.precomp G
  obtain ⟨e₁⟩ := nonempty_iso_of_isLocalFourierLisseLift ℓ ψ .zeroInfinity S hGF (hCan G hG)
  obtain ⟨⟨e₂⟩, -⟩ := hinv k ℓ ψ hψ
  obtain ⟨e₃⟩ := hres k ℓ
  exact ⟨F, G, hF, hG, nonempty_iso_of_doubleTransform
    (ObjectProperty.ι (endLisseSlopesLessThanOne k ℓ)) Can
    (zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k) ⋙ shiftFunctor _ (1 : ℤ))
    (boundedConstructibleArithmeticFourier k ℓ ψ)
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierNegation k) ⋙
      tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0))
    (lineEndCohomologyFunctor k ℓ .dualInfinity (-1))
    (localFourierReflectionTateFunctor ℓ .dualInfinity)
    (gmEndRestriction k ℓ .dualInfinity) G F e₁ e₂ e₃ e₄⟩

end Langlands.Henniart.Laumon
