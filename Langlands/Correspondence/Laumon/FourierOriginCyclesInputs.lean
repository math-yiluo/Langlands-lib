import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseInputs
import Langlands.Correspondence.Laumon.LocalFourierExchangedDoubleTransformReduction

/-!
# Inputs of the vanishing cycles at the origin of the first transform

Laumon (1987), (2.3.2), printed pp. 159–160, compares the vanishing cycles `RΦ_{η̄}(K')` of the
Fourier transform `K' = 𝓕ψ(K)` of a perverse complex `K` on the line `A`, at a point `a'` of the
dual line `A'`, with the stalk at `(∞, ā')` of the vanishing cycles of the extended kernel
`B_K[1]` on the finite chart `(D × A') ×_{A'} S_{a'} → S_{a'}`, where `D = ℙ¹ ⊇ A`
(Proposition (2.3.2.1) (iii)). Lemme (2.4.2.1) (ii), printed p. 162, identifies that stalk at
`a' = 0'` with the local Fourier transform `F^(∞,0')` of the restriction of `K` to the punctured
trait at `∞`. Together they compute the vanishing cycles at the origin of the transform of
`j_!F[1]` (`FourierZeroExtendedShiftOriginCyclesStatement`).

This module states the first step at the origin, in the natural form needed there, through the
degree `-1` stalk `R⁻¹Φ(B_K[1])_{(∞, s̄)}` over the origin (`finiteFourierOriginStalk`):

* `FourierOriginVanishingCyclesStatement` ((2.3.2) and (2.3.2.1) (iii)): the restriction of
  `𝓕ψ(K)[-1]` to the henselian trait `T₀` at the origin is, up to a complex pulled back from
  `Spec k`, the extension by zero `j₀! V` of a lisse sheaf `V` on `η₀`, naturally in `K`, and the
  monodromy of `V` is the stalk `R⁻¹Φ(B_K[1])_{(∞, s̄)}`.

The second step, (2.4.2.1) (ii) at that stalk, is `LocalFourierInfinityZeroNaturalStalkStatement`.
`FourierZeroExtendedShiftOriginCyclesReduction` states that the two imply
`FourierZeroExtendedShiftOriginCyclesStatement`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

namespace Langlands.Henniart.Laumon

section FiniteChart

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

variable (k : Type u) [Field k]

/-- The finite chart `(D × A') ×_{A'} S_{0'} → S_{0'}` of Laumon (2.3.2.1) over the henselian
trait `S_{0'}` at the origin of the dual line (`finiteFourierTargetTrait k k 0`). -/
abbrev finiteFourierOriginChart :=
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))

variable {k} [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- `R⁻¹Φ(B_K[1])_{(∞, s̄)}` over the origin: the degree `-1` stalk at the geometric point
`(∞, s̄)` of the vanishing cycles of the shifted extended kernel on the finite chart over `S_{0'}`
(`finiteFourierChartVanishingCycles ℓ ψ 0 K`). -/
abbrev finiteFourierOriginStalk (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  pointStalkCohomology Λ (finiteFourierOriginChart k)
    (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K) (finiteFourierInfinityStrictPoint k (0 : k))
    (-1)

/-- The action of `σ` in the arithmetic Galois group of the trait on `R⁻¹Φ(B_K[1])_{(∞, s̄)}`,
induced by the action maps on vanishing cycles of a system `S` on the finite chart, at the
rational point `(∞, 0')`. -/
abbrev finiteFourierOriginStalkAction
    (S : VanishingCyclesMaps (endStrictRingHom k) (finiteFourierOriginChart k))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (σ : Gal(endGenericClosure k/endField k)) :
    finiteFourierOriginStalk ℓ ψ K ⟶ finiteFourierOriginStalk ℓ ψ K :=
  (DerivedCategory.homologyFunctor _ (-1)).map
    (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
      (S.act Λ (finiteFourierChartKernel ℓ ψ (0 : k) K))
      (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k)) σ)

/-- The map `R⁻¹Φ(B_K[1])_{(∞, s̄)} ⟶ R⁻¹Φ(B_{K'}[1])_{(∞, s̄)}` induced by a morphism of inputs
and the maps on vanishing cycles of a system `S` on the finite chart: degree `-1` of
`finiteFourierOriginChartStalkMap`. -/
abbrev finiteFourierOriginStalkMap
    (S : VanishingCyclesMaps (endStrictRingHom k) (finiteFourierOriginChart k))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    finiteFourierOriginStalk ℓ ψ K ⟶ finiteFourierOriginStalk ℓ ψ K' :=
  (DerivedCategory.homologyFunctor _ (-1)).map (finiteFourierOriginChartStalkMap ℓ ψ S g)

end FiniteChart

section Statements

/-- **The vanishing cycles of the transform at the origin as a finite-chart stalk** (Laumon
(1987), (2.3.2) and Proposition (2.3.2.1) (iii), printed pp. 159–160). For a nontrivial `ψ` there
is a compatible system `S` on the finite chart over the origin such that, for every functor `K`
to bounded constructible complexes on `A` with perverse values, there are a functor `V` to lisse
sheaves on the punctured trait `η₀` and a natural map `q : 𝓕ψ(K)|_{T₀}[-1] ⟶ j₀! V` with:

* for every `X`, a distinguished triangle `Lb^* P ⟶ 𝓕ψ(K X)|_{T₀}[-1] ⟶ j₀! V X ⟶ Lb^* P[1]`
  with second arrow `q X`, for a complex `P` on `Spec k` and `b : T₀ ⟶ Spec k`;
* linear isomorphisms `θ X` from the monodromy of `V X` to `R⁻¹Φ(B_{K X}[1])_{(∞, s̄)}`
  intertwining the arithmetic Galois action with the action of `S`;
* naturality: `θ` carries the stalk map of `V g` to the map induced by `g` through `S`. -/
def FourierOriginVanishingCyclesStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) (finiteFourierOriginChart k), S.IsSystem ∧
      ∀ (C : Type v) [Category.{w} C]
        (K : C ⥤ Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧),
        (∀ X : C, letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
          WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj (K.obj X))) →
        ∃ (V : C ⥤ LocalFourierEndLisse k ℓ .zero)
          (q : K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ originTraitShiftedRestriction k ℓ ⟶
            V ⋙ originZeroExtensionInput k ℓ)
          (θ : ∀ X : C,
            (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) ≃ₗ[PadicAlgCl ℓ]
              (localFourierStalkScalars ℓ).obj (finiteFourierOriginStalk ℓ ψ (K.obj X))),
          (∀ X : C, ∃ (P : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
              Ab.{u + 1}) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (.of k)))))
            (a : L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj P ⟶
              (originTraitShiftedRestriction k ℓ).obj
                ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (K.obj X)))
            (c : (originZeroExtensionInput k ℓ).obj (V.obj X) ⟶
              (L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj P) ⟦(1 : ℤ)⟧),
            Triangle.mk a (q.app X) c ∈ distTriang _) ∧
          (∀ X : C, IsLocalFourierStalkIdentification ℓ
            (finiteFourierOriginStalkAction ℓ ψ S (K.obj X))
            (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) (V.obj X)) (θ X)) ∧
          ∀ (X Y : C) (g : X ⟶ Y) x,
            θ Y (lisseStalkMap ℓ (endField k) (endGenericClosure k) (V.map g) x) =
              ((localFourierStalkScalars ℓ).map
                (finiteFourierOriginStalkMap ℓ ψ S (K.map g))).hom (θ X x)

/-- **Reduction of the vanishing cycles at the origin of `𝓕ψ(j_!F[1])`** (Laumon (1987), (2.3.2),
Proposition (2.3.2.1) (iii) and Lemme (2.4.2.1) (ii), as used in (2.5.6), printed p. 169).
`FourierOriginVanishingCyclesStatement`, for functors on lisse sheaves on `𝔾_m`, and
`LocalFourierInfinityZeroNaturalStalkStatement` imply
`FourierZeroExtendedShiftOriginCyclesStatement`. -/
def FourierZeroExtendedShiftOriginCyclesReduction : Prop :=
  FourierOriginVanishingCyclesStatement.{u, u + 2, u + 1} →
    LocalFourierInfinityZeroNaturalStalkStatement.{u} →
    FourierZeroExtendedShiftOriginCyclesStatement.{u}

end Statements

end Langlands.Henniart.Laumon
