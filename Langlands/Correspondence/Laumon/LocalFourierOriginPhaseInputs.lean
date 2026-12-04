import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs

/-!
# The inputs of the finite-origin phase of the local Fourier transform

`Langlands.Henniart.Laumon.LocalFourierOriginPhaseFromVanishingCyclesStatement` compares, for a
perverse `K` on the affine line, the stalk at the closed pair of the vanishing cycles of the
global kernel on the chart at `∞'` with Laumon's local Fourier transform `F^(0,∞')` of the generic
cone `V` of the specialization triangle of `K` at the origin (Fu 2014, Lemma 4.1, printed
pp. 112–113; Laumon 1987, Proposition (2.3.3.1), printed p. 161). This file states two
additional inputs and a reduction that uses them together with
`TraitSpecializationTriangleStatement` and `InfiniteFourierLisseVanishingStatement`.

The first input is the perversity computation of the generic cone: for a perverse `K` the cone
`cone(K_s̄ → K_η̄)` is concentrated in degree `−1`. The second input is the form of Laumon's
Lemme (2.4.2.1) in which the identification of the shifted source restriction is replaced by an
arbitrary morphism `d` of complexes on the source trait: the comparison of vanishing cycles
induced by `d` intertwines the arithmetic actions. The quotient map of the specialization triangle
is such a morphism, and it is not invertible when `K` has a nonzero stalk at the origin.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **The generic cone of a perverse complex at the origin is a shifted lisse sheaf** (Laumon 1987,
(2.2.1) and the proof of Lemme (2.2.1.1), printed p. 155; Beilinson–Bernstein–Deligne 1982,
(4.0.1)–(4.0.2), printed p. 102; Fu 2014, proof of Lemma 4.1, printed pp. 112–113). Let `k` be a
finite field, `ℓ ≠ char k` a prime and `K` a bounded constructible complex on the affine line
whose Weil realization is perverse. Restrict `K` to the arithmetic henselian trait at the origin.
For every proof that the restriction of sections to the closed point is invertible, the
restriction to the generic point of the cone of the specialization map is isomorphic to `V[1]`
for a lisse sheaf `V` on the generic point. -/
def CurvePerverseOriginGenericConeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K) →
      ∀ h : IsIso (traitSectionsRestriction (Profinite.padicAlgClRingObj ℓ)
          (localFourierOriginRestriction ℓ K)),
        ∃ V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero),
          Nonempty (traitSpecializationGenericCone (Profinite.padicAlgClRingObj ℓ)
            (localFourierOriginRestriction ℓ K) h ≅ (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)

/-- **Laumon's chart comparison for an arbitrary morphism of source complexes** (Laumon 1987,
Lemme (2.4.2.1), printed p. 162, with the functoriality of the vanishing cycles, SGA 7 XIII
(2.1.1)–(2.1.2), printed pp. 98–100). For every finite field `k`, prime `ℓ ≠ char k`, character
`ψ` and phase `φ`, there are a system `S` of vanishing-cycles maps on the global chart, a system
`T` on the local chart and a natural kernel identification `bc` such that, for every input `K`,
some exchange `t` of vanishing-cycles triangles along the map of charts satisfies
`IsLocalFourierChartExchange`, and for every complex `Y` on the source trait some shift
comparison `θ` of the local vanishing cycles of the kernel of `Y` satisfies
`IsChartVanishingShift`, and for every morphism `d : R(K)[-1] ⟶ Y` the induced comparison
`localFourierChartComparison` intertwines the arithmetic actions. -/
def LocalFourierChartFunctorialComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase),
    ∃ (S : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (T : LocalFourierSystem k)
      (bc : LocalFourierKernelIdentification ℓ ψ φ),
      S.IsSystem ∧
      ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        ∃ t : LocalFourierChartExchange ℓ ψ φ K,
          IsLocalFourierChartExchange ℓ ψ φ K t ∧
          ∀ Y : DerivedCategory (CategoryTheory.Mod
              (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab)
              (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (endTrait k .zero))),
            ∃ θ, IsChartVanishingShift (Profinite.padicAlgClRingObj ℓ) (localFourierChart k)
                (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
                  (localFourierChart k) ((localFourierTraitKernel ℓ ψ φ).obj Y)) 2 θ ∧
              ∀ d : ((localFourierSourceRestriction ℓ φ).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y,
                IsLocalFourierChartEquivariant ℓ ψ φ S T K
                  ((localFourierTraitKernel ℓ ψ φ).obj Y)
                  (localFourierChartComparison ℓ ψ φ T bc K d t θ)

/-- **Reduction of the finite-origin phase to its inputs**: the specialization triangle on the
arithmetic trait (`TraitSpecializationTriangleStatement`), the vanishing of the vanishing cycles
of the kernel at infinity over the lisse locus (`InfiniteFourierLisseVanishingStatement`, a part
of `InfiniteFourierChartAcyclicityStatement`), the perversity computation of the generic cone
(`CurvePerverseOriginGenericConeStatement`) and the chart comparison for arbitrary source
morphisms (`LocalFourierChartFunctorialComparisonStatement`) imply
`LocalFourierOriginPhaseFromVanishingCyclesStatement`. -/
def LocalFourierOriginPhaseReductionStatement : Prop :=
  TraitSpecializationTriangleStatement.{u} → InfiniteFourierLisseVanishingStatement.{u} →
    CurvePerverseOriginGenericConeStatement.{u} →
    LocalFourierChartFunctorialComparisonStatement.{u} →
      LocalFourierOriginPhaseFromVanishingCyclesStatement.{u}

end Langlands.Henniart.Laumon
