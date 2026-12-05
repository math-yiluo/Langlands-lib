import Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentStatement
import Langlands.Shimura.Unitary.GeneralLinearDiscreteCuspidalSupportComparison
import Langlands.GroupScheme.AffinePointTotallyDisconnected

/-!
# Proof of the uniqueness of the local constituents of a closed irreducible summand of `L²`

`closedIrreducibleFiniteConstituentUniqueness` proves
`ClosedIrreducibleFiniteConstituentUniquenessStatement F G`. A closed irreducible
subrepresentation `T` of the canonical `L²([G])` is an irreducible subrepresentation in the
sense of `Langlands.Analysis.IsIrreducibleSubrepresentation`
(`IsClosedIrreducible.isIrreducibleSubrepresentation`). Two finite constituents `τ`, `τ'` of
`T` at a finite place `v` are irreducible admissible representations of `G(F_v)` with injective,
hence nonzero, equivariant linear maps into `T`. The isotypy theorem
`Langlands.TraceFormula.L2Factorization.finite_factor_isotypic` (the restriction of an
irreducible summand of `L²([G])` to `G(F_v)` is isotypic) then gives a `G(F_v)`-equivariant
linear isomorphism from `τ'` to `τ`, whose inverse is the required equivalence `τ ≅ τ'`. The
standing hypothesis of that theorem, that the groups `G(F_w)` at all finite places `w` are
totally disconnected, is `Langlands.Global.placeGroupPoints_totallyDisconnectedSpace`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.IsotypicTrace

/-- **Uniqueness of the finite constituents of a closed irreducible summand of `L²([G])`.** For
a number field `F` and an affine group scheme `G` over `F`, locally of finite type, for every
proof of `CentralSplitTorusCharacterStatement` and of `IsConnectedReductive G`, any two finite
constituents at a finite place of a closed irreducible subrepresentation of the canonical
`L²([G])` (under right translation by `G(𝔸_F)`) are isomorphic representations. -/
theorem closedIrreducibleFiniteConstituentUniqueness (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : ClosedIrreducibleFiniteConstituentUniquenessStatement F G := by
  intro hCST hG T hT v X X' τ τ' hτ hτ'
  obtain ⟨hτirr, hτadm, f, hf⟩ := hτ
  obtain ⟨hτ'irr, hτ'adm, f', hf'⟩ := hτ'
  have : ∀ w : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr w)) :=
    placeGroupPoints_totallyDisconnectedSpace F G
  let P : Submodule ℂ (MeasureTheory.Lp ℂ 2 (canonicalMeasure F G)) := T.toSubmodule
  have hP : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F G centralSplitTorusCharacter hG) P :=
    hT.isIrreducibleSubrepresentation
  have : CompleteSpace P := hT.2.1.completeSpace_coe
  have : Nontrivial X :=
    have := (τ.irreducible_iff_isSimpleModule_asModule).mp hτirr
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (PlaceGroupPoints F G (.inr v))) τ.asModule
  have : Nontrivial X' :=
    have := (τ'.irreducible_iff_isSimpleModule_asModule).mp hτ'irr
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (PlaceGroupPoints F G (.inr v))) τ'.asModule
  let j : X →ₗ[ℂ] P := f.toLinearMap
  let j' : X' →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (canonicalMeasure F G) :=
    P.subtype ∘ₗ f'.toLinearMap
  have hj : ∀ y x, j (τ y x) =
      restrictAction (L2Factorization.Rb F G hG) P
        (L2Factorization.summand_invariant F G hG P hP) (AdelicGroupPoints.ofPlace F G (.inr v) y)
        (j x) := by
    intro y x
    apply Subtype.ext
    exact congrArg Subtype.val (LinearMap.congr_fun (f.isIntertwining' y) x)
  have hj' : ∀ y x, j' (τ' y x) = L2Factorization.αq F G hG v y (j' x) := by
    intro y x
    exact congrArg Subtype.val (LinearMap.congr_fun (f'.isIntertwining' y) x)
  have hj'P : LinearMap.range j' ≤ P := by
    rintro _ ⟨x, rfl⟩
    exact (f' x).2
  have hj'inj : Function.Injective j' :=
    Subtype.val_injective.comp hf'
  obtain ⟨e, he⟩ := L2Factorization.finite_factor_isotypic F G hG P hP v τ hτadm hτirr j
    (LinearMap.ne_zero_of_injective hf) hj X' τ' hτ'adm.1 hτ'irr j'
    (LinearMap.ne_zero_of_injective hj'inj) hj'P hj'
  refine ⟨Representation.Equiv.mk e.symm fun y => ?_⟩
  ext x
  apply e.injective
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, he]

end Langlands.Shimura.HarrisClozel
