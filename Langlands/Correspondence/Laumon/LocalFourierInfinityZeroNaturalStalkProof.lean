import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkNaturality
import Langlands.Correspondence.Laumon.LocalFourierChartFunctorialComparisonProof
import Langlands.Correspondence.Laumon.LocalFourierChartComparisonNaturality

/-!
# The natural stalk form of Laumon's Lemme (2.4.2.1) (ii)

`localFourierInfinityZeroNaturalStalk` proves `LocalFourierInfinityZeroNaturalStalkStatement`
(Laumon 1987, Lemme (2.4.2.1) (ii), read on stalks). The isomorphisms are
`localFourierInfinityZeroStalkIso` (module `LocalFourierInfinityZeroStalkNaturality`) for an
exchange, a shift comparison and an equivariant chart comparison chosen by
`localFourierChartFunctorialComparison`. Their naturality uses the chart naturality square
`localFourierChartComparison_naturality` (module `LocalFourierChartComparisonNaturality`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Assembly

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 800000 in
/-- The natural stalk identification at `(∞, s̄)` from chosen exchanges `t K`, invertible shift
comparisons `θ K V` with equivariant chart comparisons, and the naturality square of the chart
comparisons at the closed pair. -/
theorem localFourierInfinityZeroNaturalStalk_of_choice
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k))))
    (T : LocalFourierSystem k) (hS : S.IsSystem)
    (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero))
    (T₀ : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ .infinityZero)
    (hS₀ : S₀.IsSystem)
    (t : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, LocalFourierChartExchange ℓ ψ .infinityZero K)
    (ht : ∀ K, IsLocalFourierChartExchange ℓ ψ .infinityZero K (t K))
    (θ : ∀ (_ : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)),
      chartVanishingCycles Λ (localFourierChart k)
          ((strictChartPullback Λ (endStrictRingHom k) (localFourierChart k)
            ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) ⟶
        (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
          ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧)
    (hθ : ∀ K V, IsIso (θ K V))
    (heq : ∀ K V (e : LocalFourierRepresentative ℓ K V .infinityZero),
      IsLocalFourierChartEquivariant ℓ ψ .infinityZero S₀ T₀ K
        ((localFourierKernel ℓ ψ .infinityZero).obj (localFourierInput ℓ V))
        (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom (t K)
          (θ K V)))
    (hchart : ∀ (K K' : Dᵇc((fourierLine k).left)⟦Λ⟧)
      (V V' : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
      (e : LocalFourierRepresentative ℓ K V .infinityZero)
      (e' : LocalFourierRepresentative ℓ K' V' .infinityZero) (g : K ⟶ K') (h : V ⟶ V'),
      L((puncturedEndToLine k .infinity)^*⟦Λ⟧).map
          ((boundedConstructible _).ι.map g) ≫ (show _ ≅ _ from e').hom =
        (show _ ≅ _ from e).hom ≫
          (shiftFunctor _ (1 : ℤ)).map (localFourierLisseInputMap ℓ (e := .infinity) h) →
      L((localFourierStrictPoint k)^*⟦Λ⟧).map
          (L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k .infinityZero)
              (localFourierGlobalChartMap_comp k .infinityZero))^*⟦Λ⟧).map
            (S₀.map Λ (L((strictChartProjection (endStrictRingHom k)
              (LocalFourierPhase.globalChart k .infinityZero))^*⟦Λ⟧).map
                ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).map g))) ≫
            localFourierChartComparison ℓ ψ .infinityZero T₀ bc K' (e'.shiftedSourceIso ℓ).hom
              (t K') (θ K' V')) =
        L((localFourierStrictPoint k)^*⟦Λ⟧).map
          (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K (e.shiftedSourceIso ℓ).hom (t K)
              (θ K V) ≫
            (shiftFunctor _ (2 : ℤ)).map (T₀.1.map Λ
              (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
                ((localFourierTraitKernel ℓ ψ .infinityZero).map
                  (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).map
                    (localFourierLisseInputMap ℓ (e := .infinity) h))))))) :
    ∃ d : ∀ (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
        (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)),
        LocalFourierRepresentative ℓ K V .infinityZero →
        (pointStalkCohomology Λ
          (fourierTraitProjection (finiteFourierProjection k)
            (finiteFourierTargetTrait k k (0 : k)))
          (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
          (finiteFourierInfinityStrictPoint k (0 : k)) (-1) ≅ localFourierInfinityZero ℓ ψ V),
      (∀ K V (e : LocalFourierRepresentative ℓ K V .infinityZero) σ,
        (DerivedCategory.homologyFunctor _ (-1)).map
            (rationalPointStalkAction Λ
              (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
              (S.act Λ (finiteFourierChartKernel ℓ ψ (0 : k) K))
              (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k))
              σ) ≫ (d K V e).hom =
          (d K V e).hom ≫ localFourierInfinityZeroAction ℓ ψ T V σ) ∧
      ∀ (K K' : Dᵇc((fourierLine k).left)⟦Λ⟧)
        (V V' : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
        (e : LocalFourierRepresentative ℓ K V .infinityZero)
        (e' : LocalFourierRepresentative ℓ K' V' .infinityZero) (g : K ⟶ K') (h : V ⟶ V'),
        L((puncturedEndToLine k .infinity)^*⟦Λ⟧).map
            ((boundedConstructible _).ι.map g) ≫ (show _ ≅ _ from e').hom =
          (show _ ≅ _ from e).hom ≫
            (shiftFunctor _ (1 : ℤ)).map (localFourierLisseInputMap ℓ (e := .infinity) h) →
        (DerivedCategory.homologyFunctor _ (-1)).map
            (finiteFourierOriginChartStalkMap ℓ ψ S g) ≫ (d K' V' e').hom =
          (d K V e).hom ≫ localFourierStalkMap ℓ ψ .infinityZero T
            (localFourierLisseInputMap ℓ (e := .infinity) h) :=
  ⟨fun K V e => localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e (t K) (ht K) (θ K V) (hθ K V),
    fun K V e σ => localFourierInfinityZeroStalkIso_comm ℓ ψ S hS S₀ hS₀ T₀ T bc K V e (t K) (ht K)
      (θ K V) (hθ K V) (heq K V e) σ,
    fun K K' V V' e e' g h hgh => localFourierInfinityZeroStalkIso_naturality ℓ ψ S hS.1 S₀ hS₀.1
      T₀ T bc e e' (t K) (ht K) (t K') (ht K') (θ K V) (hθ K V) (θ K' V') (hθ K' V') g h
      (hchart K K' V V' e e' g h hgh)⟩

end Assembly

set_option maxHeartbeats 1600000 in
/-- `LocalFourierInfinityZeroNaturalStalkStatement` from the naturality square of the chart
comparisons at the closed pair of the `(∞,0')` chart, for every morphism `g : K ⟶ K'`, every
morphism `y : Y ⟶ Y'` of source complexes and morphisms `d`, `d'` compatible with `g` and `y`. -/
theorem localFourierInfinityZeroNaturalStalk_of_chartNaturality
    (hb : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ψ : AddChar k (PadicAlgCl ℓ))
      (S₀ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero)),
      S₀.IsFunctorial → ∀ (T₀ : LocalFourierSystem k)
      (bc : LocalFourierKernelIdentification ℓ ψ .infinityZero)
      {K K' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧} (g : K ⟶ K')
      {Y Y' : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (endTrait k .zero)))} (y : Y ⟶ Y')
      (d : ((localFourierSourceRestriction ℓ .infinityZero).obj K) ⟦(-1 : ℤ)⟧ ⟶ Y)
      (d' : ((localFourierSourceRestriction ℓ .infinityZero).obj K') ⟦(-1 : ℤ)⟧ ⟶ Y'),
      (shiftFunctor _ (-1 : ℤ)).map ((localFourierSourceRestriction ℓ .infinityZero).map g) ≫ d' =
        d ≫ y →
      ∀ (t : LocalFourierChartExchange ℓ ψ .infinityZero K)
        (t' : LocalFourierChartExchange ℓ ψ .infinityZero K'),
      IsLocalFourierChartExchange ℓ ψ .infinityZero K t →
      IsLocalFourierChartExchange ℓ ψ .infinityZero K' t' →
      ∀ θ θ', IsChartVanishingShift (Profinite.padicAlgClRingObj ℓ) (localFourierChart k)
          (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
            (localFourierChart k) ((localFourierTraitKernel ℓ ψ .infinityZero).obj Y)) 2 θ →
        IsChartVanishingShift (Profinite.padicAlgClRingObj ℓ) (localFourierChart k)
          (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
            (localFourierChart k) ((localFourierTraitKernel ℓ ψ .infinityZero).obj Y')) 2 θ' →
        L((localFourierStrictPoint k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
            (L((strictChartSpecialMap (endStrictRingHom k)
                (localFourierGlobalChartMap k .infinityZero)
                (localFourierGlobalChartMap_comp k .infinityZero))^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
              (S₀.map (Profinite.padicAlgClRingObj ℓ)
                (L((strictChartProjection (endStrictRingHom k)
                  (LocalFourierPhase.globalChart k .infinityZero))^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
                    ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).map g))) ≫
              localFourierChartComparison ℓ ψ .infinityZero T₀ bc K' d' t' θ') =
          L((localFourierStrictPoint k)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
            (localFourierChartComparison ℓ ψ .infinityZero T₀ bc K d t θ ≫
              (shiftFunctor _ (2 : ℤ)).map (T₀.1.map (Profinite.padicAlgClRingObj ℓ)
                (L((strictChartProjection (endStrictRingHom k)
                  (localFourierChart k))^*⟦Profinite.padicAlgClRingObj ℓ⟧).map
                  ((localFourierTraitKernel ℓ ψ .infinityZero).map y))))) :
    LocalFourierInfinityZeroNaturalStalkStatement.{u} := by
  intro k _ _ ℓ _ _ ψ S T hS
  refine (localFourierChartFunctorialComparison.{u} k ℓ ψ .infinityZero).elim fun S₀ h₁ => ?_
  refine h₁.elim fun T₀ h₂ => ?_
  refine h₂.elim fun bc h₃ => ?_
  have hS₀ := h₃.1
  have hK := h₃.2
  choose t ht hY using hK
  choose θ hθ heq using hY
  exact localFourierInfinityZeroNaturalStalk_of_choice ℓ ψ S T hS S₀ T₀ bc hS₀ t ht
    (fun K V => θ K (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (localFourierInput ℓ V)))
    (fun K V => (hθ K (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (localFourierInput ℓ V))).1)
    (fun K V e => heq K (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (localFourierInput ℓ V)) (e.shiftedSourceIso ℓ).hom)
    (fun K K' V V' e e' g h hgh => hb k ℓ ψ S₀ hS₀.1 T₀ bc g
      (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).map
        (localFourierLisseInputMap ℓ (e := .infinity) h)) (e.shiftedSourceIso ℓ).hom
      (e'.shiftedSourceIso ℓ).hom (shiftedSourceIso_naturality_infinityZero ℓ e e' g h hgh)
      (t K) (t K') (ht K) (ht K')
      (θ K (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierInput ℓ V)))
      (θ K' (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierInput ℓ V')))
      (hθ K (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierInput ℓ V)))
      (hθ K' (D((puncturedEndToTrait k .zero)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierInput ℓ V'))))

set_option maxHeartbeats 400000 in
/-- **Laumon, Lemme (2.4.2.1) (ii), natural stalk form.** For each representative
`e : L(q)^* K ≅ V[1]`, degree `-1` of the stalk at `(∞, s̄)` of the vanishing cycles of the shifted
extended Fourier kernel on the strict finite chart at `0'` is isomorphic to `F^(∞,0')(V)`. These
isomorphisms are arithmetic Galois-equivariant and natural in `(K, V, e)`. -/
theorem localFourierInfinityZeroNaturalStalk : LocalFourierInfinityZeroNaturalStalkStatement.{u} :=
  localFourierInfinityZeroNaturalStalk_of_chartNaturality (by
    intro k _ _ ℓ _ _ ψ S₀ hS₀ T₀ bc K K' g Y Y' y d d' hd t t' ht ht' θ θ' hθ hθ'
    exact localFourierChartComparison_naturality ℓ ψ .infinityZero S₀ hS₀ T₀ bc g y d d' hd t t'
      ht ht' θ θ' hθ hθ')

end Langlands.Henniart.Laumon
