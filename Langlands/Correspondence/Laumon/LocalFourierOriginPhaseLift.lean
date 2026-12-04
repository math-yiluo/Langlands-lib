import Langlands.Correspondence.Laumon.FourierEndFunctors
import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.LocalTameFourier

/-!
# The finite-origin phase of the global transform at `∞'`, as a lisse lift

Laumon (1987), Proposition (2.3.3.1) (iii), printed p. 161, decomposes the monodromy at `∞'` of
the Fourier transform `𝓕ψ(K)` of a perverse complex `K` on the affine line `A` into contributions
of the finite singular points of `K`, each induced from the decomposition group of its point to
the decomposition group at `∞'` (trivially so at the rational origin), and of `∞`. Lemme
(2.4.2.1) (i), printed p. 162, identifies the contribution of the origin with the local Fourier
transform `F^(0,∞')(V)` when the restriction of `K` to the trait at `0` is a shifted extension by
zero `V₁[1]`; by Lemme (2.4.2.1) (iii) the contribution of `∞` is `F^(∞,∞')` of the restriction
of `K` to `η_∞`, and (2.5.3), printed pp. 165–167, shows that it vanishes when `K` is tame at
`∞`. This module states the resulting comparison in the form of a lisse lift
(`IsLocalFourierLisseLift`), naturally in the input: `LocalFourierOriginPhaseLiftStatement`.

The vanishing cycles at `0` are encoded by a natural map `q : K|_{T₀}[-1] ⟶ j₀! V` from the
shifted restriction of `K` to the henselian trait `T₀` at the origin to the extension by zero of
a lisse sheaf `V` on the punctured trait `η₀`, whose cone is `Lb^* P[1]` for a complex `P`
pulled back along the structure map `b : T₀ ⟶ Spec k` (`endTraitBase`). Such a pulled-back
complex is geometrically constant on `T₀`, with the arithmetic Galois action of `P`, and its
identity vanishing cycles vanish; so `q` identifies `V`, in degree `0`, with the vanishing cycles
of `K|_{T₀}[-1]`. For `K = j_!F[1]` with `F` lisse on `𝔾_m`, `q` can be taken invertible, with
`V = F|η₀` and `P = 0`, and (2.4.2.1) (i) applies directly. For a general `K` the passage from
such a triangle to the term `F^(0,∞')(V)` is a separate step, not (2.4.2.1) (i) itself: after the
finite-origin Fourier kernel is applied, the vanishing cycles at `∞'` of the pulled-back term
vanish by Laumon's Théorème (1.3.1.2), printed p. 146, as in the proof of Fu (2014), Lemma 4.1,
pp. 112–113. For a perverse `K`, the specialization triangle `Lb^* Li^* K ⟶ K|_{T₀} ⟶ j₀! C ⟶`
of `TraitSpecializationTriangleStatement`, with the generic cone `C ≅ V[1]` of
`CurvePerverseOriginGenericConeStatement`, has the required form after the shift `[-1]`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Functors

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- `K ↦ K|_{T₀}[-1]`: the derived pullback of a bounded constructible complex on the affine line
to the henselian trait at the origin (`endTraitToChart k .zero`), shifted by `[-1]`. It is the
source restriction `localFourierSourceRestriction ℓ .zeroInfinity` of the chart comparison,
followed by the shift `[-1]`. -/
def originTraitShiftedRestriction :
    Dᵇc((fourierLine k).left)⟦Λ⟧ ⥤
      DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab.{u + 1})
        (condensedRingObj Λ (endTrait k .zero))) :=
  localFourierSourceRestriction ℓ .zeroInfinity ⋙ shiftFunctor _ (-1 : ℤ)

theorem originTraitShiftedRestriction_obj (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    (originTraitShiftedRestriction k ℓ).obj K =
      (L((endTraitToChart k .zero)^*⟦Λ⟧).obj K.obj) ⟦(-1 : ℤ)⟧ :=
  rfl

/-- `V ↦ j₀! V`: the derived extension by zero along `puncturedEndToTrait k .zero` of a lisse
sheaf on the punctured trait at the origin, as a complex concentrated in degree `0`; its value at
`V` is the extension by zero of `localFourierInput ℓ V`. -/
def originZeroExtensionInput :
    LocalFourierEndLisse k ℓ .zero ⥤
      DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab.{u + 1})
        (condensedRingObj Λ (endTrait k .zero))) :=
  lisseComplexFunctor ℓ (puncturedEnd k .zero) ⋙ (boundedConstructible _).ι ⋙
    D((puncturedEndToTrait k .zero)_!open⟦Λ⟧)

theorem originZeroExtensionInput_obj (V : LocalFourierEndLisse k ℓ .zero) :
    (originZeroExtensionInput k ℓ).obj V =
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V) :=
  rfl

end Functors

/-- **The finite-origin phase at `∞'` as a lisse lift** (Laumon (1987), Proposition (2.3.3.1),
printed p. 161, Lemme (2.4.2.1) (i) and (iii), printed p. 162, and (2.5.3), printed
pp. 165–167). Let `ψ ≠ 1`, `S` a compatible system, `K` a functor to bounded constructible
complexes on the affine line and `V` a functor to lisse sheaves on the punctured trait `η₀`, with
a natural map `q : K|_{T₀}[-1] ⟶ j₀! V`. Assume that every `K X` is perverse, that its cohomology
sheaves are lisse on `𝔾_m`, that `𝓗⁻¹(K X)|η_∞` is tame, and that the cone of every `q X` is
pulled back along `b : T₀ ⟶ Spec k`: there is a distinguished triangle
`Lb^* P ⟶ K X|_{T₀}[-1] ⟶ j₀! V X ⟶ Lb^* P[1]` with second arrow `q X`. Then
`X ↦ 𝓗⁻¹(𝓕ψ(K X))|η'_∞'` lifts the local Fourier transform `F^(0,∞')` on the inputs `V`. -/
def LocalFourierOriginPhaseLiftStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (S : LocalFourierSystem k)
    (C : Type v) [Category.{w} C]
    (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (V : C ⥤ LocalFourierEndLisse k ℓ .zero)
    (q : K ⋙ originTraitShiftedRestriction k ℓ ⟶ V ⋙ originZeroExtensionInput k ℓ),
    (∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) →
    (∀ (X : C) (n : ℤ), IsAdicLisseSheaf (((gmOpen k).ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left (K.obj X) n))) →
    (∀ X : C, IsTameEndLisse k ℓ ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj (K.obj X))) →
    (∀ X : C, ∃ (P : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k))) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of k)))))
      (a : L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj P ⟶
        (originTraitShiftedRestriction k ℓ).obj (K.obj X))
      (c : (originZeroExtensionInput k ℓ).obj (V.obj X) ⟶
        (L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj P) ⟦(1 : ℤ)⟧),
      Triangle.mk a (q.app X) c ∈ distTriang _) →
    IsLocalFourierLisseLift ℓ ψ .zeroInfinity S V
      (K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        lineEndCohomologyFunctor k ℓ .dualInfinity (-1))

end Langlands.Henniart.Laumon
