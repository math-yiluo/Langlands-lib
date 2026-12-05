import Langlands.Correspondence.Laumon.OriginPhaseVanishing

/-!
# The two parts of the finite-origin phase

`IsLocalFourierOriginPhase` (in `Langlands.Correspondence.Laumon.LocalFourierComparison`) ends
with a conjunction under a chain of local definitions `q`, `Θ`, `m`, `d`: the map `d` is an
isomorphism, and it intertwines the arithmetic actions. This file states the two conjuncts
separately, with the same chain:
- `LocalFourierOriginPhaseIso` states that `d` is an isomorphism;
- `LocalFourierOriginPhaseEquivariant` states that `d` intertwines the actions.

`isLocalFourierOriginPhase_of_parts` assembles `IsLocalFourierOriginPhase` from them. The
assembly identifies the two elaborations of the chain with `opaque_cast`.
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


section Statements

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The isomorphism part of `IsLocalFourierOriginPhase`: for the data `h, h₀, V, c, t, θ`, the map
`d` from degree `−1` of the stalk at the closed pair of the global vanishing cycles of `K` to the
stalk defining `F^(0,∞')(V)`, obtained from the chart comparison with the specialization quotient,
the stalk shift and the degree shift, is an isomorphism. The term is the one of
`IsLocalFourierOriginPhase`. -/
def LocalFourierOriginPhaseIso (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K)))
    (h₀ : IsIso (traitSpecializationExtension Λ (localFourierOriginRestriction ℓ K) h))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (c : traitSpecializationGenericCone Λ (localFourierOriginRestriction ℓ K) h ≅
      (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧) : Prop :=
  let q : (localFourierOriginRestriction ℓ K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V) :=
    (traitSpecializationQuotient Λ (localFourierOriginRestriction ℓ K) h h₀ ≫
        D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map c.hom) ⟦(-1 : ℤ)⟧' ≫
      ((D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).hom.app _) ⟦(-1 : ℤ)⟧' ≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).hom.app _
  let Θ := localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ
  let m := (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k .zeroInfinity)).hom.app _ ≫
    L((localFourierStrictPoint k)^*⟦Λ⟧).map Θ
  let d := (DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ m) ≫
    (DerivedCategory.homologyFunctor _ (-1)).map
      (pointStalkShiftIso Λ (localFourierChart k)
        (localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V))
        (localFourierStrictPoint k) 2).hom ≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).hom.app _
  IsIso d

/-- The equivariance part of `IsLocalFourierOriginPhase`: the map `d` of
`LocalFourierOriginPhaseIso` intertwines the arithmetic action on the global stalk with the action
defining `F^(0,∞')(V)`. The term is the one of `IsLocalFourierOriginPhase`. -/
def LocalFourierOriginPhaseEquivariant
    (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
    (T : LocalFourierSystem k)
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K)))
    (h₀ : IsIso (traitSpecializationExtension Λ (localFourierOriginRestriction ℓ K) h))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (c : traitSpecializationGenericCone Λ (localFourierOriginRestriction ℓ K) h ≅
      (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧) : Prop :=
  let q : (localFourierOriginRestriction ℓ K) ⟦(-1 : ℤ)⟧ ⟶
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V) :=
    (traitSpecializationQuotient Λ (localFourierOriginRestriction ℓ K) h h₀ ≫
        D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map c.hom) ⟦(-1 : ℤ)⟧' ≫
      ((D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).commShiftIso (1 : ℤ)).hom.app _) ⟦(-1 : ℤ)⟧' ≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).hom.app _
  let Θ := localFourierChartComparison ℓ ψ .zeroInfinity T bc K q t θ
  let m := (leftDerivedUpperStarCompOfEq Λ (localFourierStrictPoint_comp k .zeroInfinity)).hom.app _ ≫
    L((localFourierStrictPoint k)^*⟦Λ⟧).map Θ
  let d := (DerivedCategory.homologyFunctor _ (-1)).map (pointComplexMap Λ m) ≫
    (DerivedCategory.homologyFunctor _ (-1)).map
      (pointStalkShiftIso Λ (localFourierChart k)
        (localFourierVanishingCycles ℓ ψ .zeroInfinity (localFourierInput ℓ V))
        (localFourierStrictPoint k) 2).hom ≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)).hom.app _
  ∀ σ : Gal(endGenericClosure k/endField k),
    (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ) ≫ d =
      d ≫ localFourierZeroInfinityAction ℓ ψ T V σ

end Statements

section Parts

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- `IsLocalFourierOriginPhase` from its parts: the specialization triangle, the chart exchange,
the shift comparison, the isomorphism part and the equivariance part. -/
theorem isLocalFourierOriginPhase_of_parts (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
    (T : LocalFourierSystem k) (U : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (endTrait k .zero)))
    (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (h : IsIso (traitSectionsRestriction Λ (localFourierOriginRestriction ℓ K)))
    (h₀ : IsIso (traitSpecializationExtension Λ (localFourierOriginRestriction ℓ K) h))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (c : traitSpecializationGenericCone Λ (localFourierOriginRestriction ℓ K) h ≅
      (localFourierInput ℓ V) ⟦(1 : ℤ)⟧)
    (t : LocalFourierChartExchange ℓ ψ .zeroInfinity K)
    (θ : chartVanishingCycles Λ (localFourierChart k)
        ((localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) ⟦(2 : ℤ)⟧) ⟶
      (chartVanishingCycles Λ (localFourierChart k)
        (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V)) ⟦(2 : ℤ)⟧)
    (htri : IsTraitSpecializationTriangle Λ U (localFourierOriginRestriction ℓ K) h h₀)
    (ht : IsLocalFourierChartExchange ℓ ψ .zeroInfinity K t)
    (hθ : IsChartVanishingShift Λ (localFourierChart k)
      (localFourierLocalStrictKernel ℓ ψ .zeroInfinity V) 2 θ)
    (hI : LocalFourierOriginPhaseIso ℓ ψ T bc K h h₀ V c t θ)
    (hE : LocalFourierOriginPhaseEquivariant ℓ ψ S T bc K h h₀ V c t θ) :
    IsLocalFourierOriginPhase ℓ ψ S T U bc K := by
  refine ⟨h, h₀, V, c, t, θ, htri, ht, hθ, ?_⟩
  opaque_cast [LocalFourierOriginPhaseIso, LocalFourierOriginPhaseEquivariant,
    pointStalkComplex, pointComplexMap, localFourierZeroInfinityAction, localFourierStalkAction,
    localFourierGlobalStalkAction, rationalPointStalkAction, pointStalkCohomology, localFourierStalk,
    localFourierZeroInfinity] (And.intro hI hE)

end Parts

end Langlands.Henniart.Laumon
