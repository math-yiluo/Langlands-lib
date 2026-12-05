import Langlands.Correspondence.Laumon.PointStalkActionNaturality
import Langlands.Correspondence.Laumon.OriginPhaseParts

/-!
# The equivariance part of the finite-origin phase

`localFourierOriginPhaseEquivariant_of_inputs` proves `LocalFourierOriginPhaseEquivariant` from the
equivariance of the chart comparison of every morphism of shifted source complexes. The proof
applies it to the specialization quotient and combines it with
`pointStalkAction_comp_pointComplexMap_pullback` and `pointStalkAction_shiftedChartAction`.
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

/-- The last step of the equivariance of the finite-origin phase, in an arbitrary category with
a shift: a map of complexes `pc` intertwining actions and an identification `ps` with a shift
intertwining actions give, after the homology functors and the degree shift `sI`, an
intertwining map. -/
theorem homology_shift_intertwining_aux {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ]
    [HasShift 𝒜 ℤ] {Hm1 H1 : 𝒜 ⥤ ℬ} (sI : shiftFunctor 𝒜 (2 : ℤ) ⋙ Hm1 ≅ H1)
    {P₂ P₁ Q : 𝒜} (gA : P₂ ⟶ P₂) (pc : P₂ ⟶ P₁) (a₁ : P₁ ⟶ P₁) (ps : P₁ ⟶ Q⟦(2 : ℤ)⟧)
    (aQ : Q ⟶ Q) (e1 : gA ≫ pc = pc ≫ a₁) (e2 : a₁ ≫ ps = ps ≫ aQ⟦(2 : ℤ)⟧') :
    Hm1.map gA ≫ (Hm1.map pc ≫ Hm1.map ps ≫ sI.hom.app Q) =
      (Hm1.map pc ≫ Hm1.map ps ≫ sI.hom.app Q) ≫ H1.map aQ := by
  have hn := sI.hom.naturality aQ
  dsimp only [Functor.comp_map] at hn
  rw [← Hm1.map_comp_assoc, e1, Hm1.map_comp_assoc, ← Hm1.map_comp_assoc a₁, e2,
    Hm1.map_comp_assoc, hn]
  simp only [Category.assoc]

section Equivariance

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 400000 in
/-- The equivariance part of the finite-origin phase follows from the equivariance of the chart
comparison of every morphism `d` of shifted source complexes (applied to the specialization
quotient), the naturality of the stalk actions along maps of stalk complexes
(`pointStalkAction_comp_pointComplexMap_pullback`) and their compatibility with the shift
(`pointStalkAction_shiftedChartAction`). -/
theorem localFourierOriginPhaseEquivariant_of_inputs (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
    (T : LocalFourierSystem k) (bc : LocalFourierKernelIdentification ℓ ψ .zeroInfinity)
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
    (heq : ∀ d : ((localFourierSourceRestriction ℓ .zeroInfinity).obj K) ⟦(-1 : ℤ)⟧ ⟶
        D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V),
      IsLocalFourierChartEquivariant ℓ ψ .zeroInfinity S T K
        ((localFourierTraitKernel ℓ ψ .zeroInfinity).obj
          (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj (localFourierInput ℓ V)))
        (localFourierChartComparison ℓ ψ .zeroInfinity T bc K d t θ)) :
    LocalFourierOriginPhaseEquivariant ℓ ψ S T bc K h h₀ V c t θ := by
  unfold LocalFourierOriginPhaseEquivariant
  intro q Θ m d σ
  refine (heq q σ).elim fun sq hsq => ?_
  have E1 := opaque_app% [pointStalkComplex, shiftedChartAction]
    (pointStalkAction_comp_pointComplexMap_pullback Λ _ _ _
      (shiftedChartAction Λ (T.1.act Λ _) 2)
      (S.act Λ ((localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity).obj K))
      Θ (localFourierStrictPoint k) _ (localFourierStrictPoint_comp k .zeroInfinity) σ
      (strictRingGalois_comp_endStrictRingHom σ) sq
      (by opaque_cast [shiftedChartAction] hsq) (strictResidueGalois σ)
      (rationalStrictChartPoint_galois _ _ σ) (rationalStrictChartPoint_galois _ _ σ))
  have key := (homology_shift_intertwining_aux
      (Hm1 := DerivedCategory.homologyFunctor _ (-1)) (H1 := DerivedCategory.homologyFunctor _ 1)
      ((DerivedCategory.homologyFunctor _ 0).shiftIso (2 : ℤ) (-1) 1 (by norm_num)) _ _ _ _ _ E1
      (pointStalkAction_shiftedChartAction Λ _ _ (localFourierStrictPoint k) 2 σ
        (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois σ)
        (rationalStrictChartPoint_galois _ _ σ)))
  opaque_cast [localFourierZeroInfinityAction, localFourierStalkAction,
    localFourierGlobalStalkAction, rationalPointStalkAction, pointStalkComplex,
    pointStalkCohomology, localFourierStalk, localFourierZeroInfinity] key

end Equivariance

end Langlands.Henniart.Laumon
