import Langlands.Correspondence.Laumon.CanonicalExtensionFunctor
import Langlands.Correspondence.Laumon.FourierEndFunctors
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalFourierLisseLift
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity

/-!
# Reduction of the left composition isomorphism to global comparisons

Laumon (1987), (2.5.6), printed p. 169, constructs `a^* F^(∞',0)(F^(0,∞')(V))(1) ≅ V` for a
lisse sheaf `V` on the punctured trait `η₀` by passing through the canonical extension `F` of
`V` to `𝔾_m = A - {0}` and the global Fourier transform `𝓕ψ`. This module states the three
global inputs of that argument for the concrete functors

* `gmFourierDualInfinityFunctor`: `F ↦ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'`,
* `gmFourierSquareZeroFunctor`: `F ↦ 𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀`,

and proves that, together with the concentration of the local Fourier transforms
(`LocalFourierConcentrationStatement`), they imply `LocalFourierLeftCompositionStatement`
(`localFourierLeftCompositionReduction`). The inputs are:

* `LocalFourierZeroInfinityGlobalStatement` (second display of (2.5.6)): for `F` lisse on
  `𝔾_m` and tame at `∞`, `𝓗⁰(𝓕ψ(j_!F))|η'_∞'` lifts `F^(0,∞')(F|η₀)`, naturally in `F`;
* `LocalFourierInfinityZeroGlobalStatement` (first display of (2.5.6)): for such `F`,
  `𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀` lifts `F^(∞',0)(𝓗⁰(𝓕ψ(j_!F))|η'_∞')`, naturally in `F`;
* `FourierInvolutivityZeroEndStatement` (involutivity, Laumon Théorème (1.2.2.1) and
  Corollaire (1.2.2.3)): `a^*(𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀)(1) ≅ F|η₀`, naturally in `F`.

The proof takes the canonical extension functor at `0` (`exists_canonicalExtensionFunctor`),
which is a section of the restriction to `η₀` with values tame at `∞`, lifts of `F^(0,∞')` and
`F^(∞',0)` on all inputs (`exists_isLocalFourierLisseLift`, available by concentration), and
compares lifts on the same inputs by their uniqueness up to natural isomorphism.
-/

noncomputable section

universe u v w v' w'

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

open LocalNumerical

/-- The finite-model conclusion of `LocalFourierConcentrationStatement` holds for every
compatible system, not only for the one it provides: the stalk actions do not depend on the
system (`localFourierStalkAction_eq_of_systems`). -/
theorem isContinuousFiniteModelStalk_of_concentration
    (h : LocalFourierConcentrationStatement.{u}) {k : Type u} [Field k] [Fintype k] {ℓ : ℕ}
    [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
    (S : LocalFourierSystem k) (φ : LocalFourierPhase)
    (V : LisseSheaf ℓ (puncturedEnd k .zero)) :
    IsContinuousFiniteModelStalk ℓ (localFourierStalk ℓ ψ φ (localFourierInput ℓ V))
      (localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V)) := by
  obtain ⟨S₀, hS₀⟩ := h k ℓ ψ hψ
  have e : localFourierStalkAction ℓ ψ φ S₀ (localFourierInput ℓ V) =
      localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V) :=
    funext fun σ => localFourierStalkAction_eq_of_systems ℓ ψ φ S₀ S _ σ
  exact e ▸ (hS₀ φ V).2.2

section Functors

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The lisse sheaves on `𝔾_m` that are tame at `∞`. -/
def gmTameAtInfinity : ObjectProperty (LisseSheaf ℓ (gmOpen k)) :=
  fun F => IsTameLisseAt k ℓ .infinity F

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- The extension by zero `F ↦ j_!F` of lisse sheaves on `𝔾_m` to the affine line, as complexes
concentrated in degree `0`. -/
abbrev gmZeroExtensionFunctor :
    LisseSheaf ℓ (gmOpen k) ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k)

variable (ψ : AddChar k (PadicAlgCl ℓ))

/-- `F ↦ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'`: the Fourier transform of the extension by zero of a lisse
sheaf on `𝔾_m`, in degree `0`, restricted to the punctured trait at the infinity `∞'` of the
dual line (coordinate `1/x'`). -/
def gmFourierDualInfinityFunctor :
    LisseSheaf ℓ (gmOpen k) ⥤ LocalFourierEndLisse k ℓ .dualInfinity :=
  gmZeroExtensionFunctor k ℓ ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
    lineEndCohomologyFunctor k ℓ .dualInfinity 0

/-- `F ↦ 𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀`: the twice applied Fourier transform of the extension by zero
of a lisse sheaf on `𝔾_m`, in degree `0`, restricted to the punctured trait at `0`. -/
def gmFourierSquareZeroFunctor : LisseSheaf ℓ (gmOpen k) ⥤ LocalFourierEndLisse k ℓ .zero :=
  gmZeroExtensionFunctor k ℓ ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
    boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ .zero 0

end Functors

/-- **The transform of `j_!F` at `∞'`** (Laumon (1987), (2.5.6), second display, printed
p. 169, from (2.3.3.1), (2.4.2.1) (i) and (iii) and (2.5.3)). For a nontrivial `ψ`, every
compatible system `S` and every lisse sheaf `F` on `𝔾_m` tame at `∞`, the restriction
`𝓗⁰(𝓕ψ(j_!F))|η'_∞'` of the Fourier transform of `j_!F` to the punctured trait at `∞'` lifts the
local Fourier transform `F^(0,∞')` of the restriction `F|η₀`, naturally in `F`. -/
def LocalFourierZeroInfinityGlobalStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    IsLocalFourierLisseLift ℓ ψ .zeroInfinity S
      ((gmTameAtInfinity k ℓ).ι ⋙ gmEndRestriction k ℓ .zero)
      ((gmTameAtInfinity k ℓ).ι ⋙ gmFourierDualInfinityFunctor k ℓ ψ)

/-- **The transform of `𝓕ψ(j_!F)` at `0`** (Laumon (1987), (2.5.6), first display, printed
p. 169, from (2.3.2.1) and (2.4.2.1) (ii)). For a nontrivial `ψ`, every compatible system `S`
and every lisse sheaf `F` on `𝔾_m` tame at `∞`, the restriction `𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀` lifts the
local Fourier transform `F^(∞',0)` of `𝓗⁰(𝓕ψ(j_!F))|η'_∞'`, naturally in `F`. Laumon's display
has the degree-zero vanishing cycles at `0` of `𝓕ψ(𝓕ψ(j_!F))`. By global inversion
`𝓕ψ(𝓕ψ(j_!F)) ≅ a^*j_!F(-1)`, so its stalk at `0` is zero, and those vanishing cycles are the
restriction to `η₀` used here. The paired Markdown explains this step. -/
def LocalFourierInfinityZeroGlobalStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ S : LocalFourierSystem k,
    IsLocalFourierLisseLift ℓ ψ .infinityZero S
      ((gmTameAtInfinity k ℓ).ι ⋙ gmFourierDualInfinityFunctor k ℓ ψ)
      ((gmTameAtInfinity k ℓ).ι ⋙ gmFourierSquareZeroFunctor k ℓ ψ)

/-- **Involutivity at `0`** (Laumon (1987), Théorème (1.2.2.1), printed p. 141, and Corollaire
(1.2.2.3), printed p. 143, as used in (2.5.6), printed p. 169). For a nontrivial `ψ`,
`𝓕ψ ∘ 𝓕ψ ≅ a^*(-)(-1)` with `a = -1`; hence
for every lisse sheaf `F` on `𝔾_m`, `a^*(𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀)(1) ≅ F|η₀`, naturally in `F`,
where `a` is the coordinate reflection of `η₀` and `(1)` the Tate twist
(`localFourierReflectionTateFunctor`). -/
def FourierInvolutivityZeroEndStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    Nonempty (gmFourierSquareZeroFunctor k ℓ ψ ⋙ localFourierReflectionTateFunctor ℓ .zero ≅
      gmEndRestriction k ℓ .zero)

/-- **Reduction of the left composition isomorphism** (Laumon (1987), (2.5.6), printed p. 169).
The concentration of the local Fourier transforms and the three global inputs of (2.5.6) imply
`LocalFourierLeftCompositionStatement`. -/
def LocalFourierLeftCompositionReductionStatement : Prop :=
  LocalFourierConcentrationStatement.{u} → LocalFourierZeroInfinityGlobalStatement.{u} →
    LocalFourierInfinityZeroGlobalStatement.{u} → FourierInvolutivityZeroEndStatement.{u} →
      LocalFourierLeftCompositionStatement.{u}

theorem localFourierLeftCompositionReduction :
    LocalFourierLeftCompositionReductionStatement.{u} := by
  intro hC hB hA hI k _ _ ℓ _ _ ψ hψ S
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_canonicalExtensionFunctor k ℓ .zero
  let Φ' : LocalFourierEndLisse k ℓ .zero ⥤ (gmTameAtInfinity k ℓ).FullSubcategory :=
    (gmTameAtInfinity k ℓ).lift Φ hΦ
  have hconc := isContinuousFiniteModelStalk_of_concentration hC hψ S
  obtain ⟨F, hF⟩ := exists_isLocalFourierLisseLift ℓ ψ .zeroInfinity S .dualInfinity
    (𝟭 (LocalFourierEndLisse k ℓ .zero)) fun V => hconc _ V
  obtain ⟨G, hG⟩ := exists_isLocalFourierLisseLift ℓ ψ .infinityZero S .zero
    (𝟭 (LocalFourierEndLisse k ℓ .dualInfinity)) fun W => hconc _ W
  refine ⟨F, G, hF, hG, ?_⟩
  let T := gmFourierDualInfinityFunctor k ℓ ψ
  let Y := gmFourierSquareZeroFunctor k ℓ ψ
  let U₀ := gmEndRestriction k ℓ .zero
  have hB' : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (Φ ⋙ U₀) (Φ ⋙ T) :=
    (hB k ℓ ψ hψ S).precomp Φ'
  have hF' : IsLocalFourierLisseLift ℓ ψ .zeroInfinity S (Φ ⋙ U₀) ((Φ ⋙ U₀) ⋙ F) :=
    hF.precomp (Φ ⋙ U₀)
  have hA' : IsLocalFourierLisseLift ℓ ψ .infinityZero S (Φ ⋙ T) (Φ ⋙ Y) :=
    (hA k ℓ ψ hψ S).precomp Φ'
  have hG' : IsLocalFourierLisseLift ℓ ψ .infinityZero S (Φ ⋙ T) ((Φ ⋙ T) ⋙ G) :=
    hG.precomp (Φ ⋙ T)
  obtain ⟨i₁⟩ := nonempty_iso_of_isLocalFourierLisseLift ℓ ψ .zeroInfinity S hF' hB'
  obtain ⟨i₂⟩ := nonempty_iso_of_isLocalFourierLisseLift ℓ ψ .infinityZero S hG' hA'
  obtain ⟨j⟩ := hI k ℓ ψ hψ
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁ _ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₂ _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ j ≪≫ e⟩

end Langlands.Henniart.Laumon
