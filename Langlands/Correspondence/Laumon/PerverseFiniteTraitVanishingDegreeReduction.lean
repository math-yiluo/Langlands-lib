import Langlands.Correspondence.Laumon.PerverseFiniteTraitSpecializationStatement
import Langlands.Correspondence.Laumon.FourierFiniteSpecialStalk
import Langlands.Correspondence.Laumon.FourierFiniteNearbyStalk
import Langlands.Correspondence.Laumon.ClosedStalkVanishingProof
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.FourierLissityReduction
import Langlands.Correspondence.Laumon.DistinguishedTriangleHomologyVanishing

/-!
# Concentration of the finite-trait vanishing cycles from injectivity of specialization

The long exact cohomology sequence of the stalk at the geometric special point of the
vanishing-cycles triangle `Li^* F ⟶ Ψ(F) ⟶ Φ(F) ⟶` reduces the concentration of `Φ(F)` in
degree `-1` for a perverse complex `F` to the injectivity of specialization in degree `-1`.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 400000 in
/-- **Concentration of the finite-trait vanishing cycles in degree `-1`, from injectivity of
specialization.** The stalk at `s̄` of the vanishing-cycles triangle is distinguished. Its first
vertex has the cohomology of the stalk of `F` at a point over the closed point under `a`, zero
outside degrees `-1` and `0` by perversity; its second vertex has the cohomology of the generic
stalk of `F`, zero outside degree `-1` because the cohomology sheaves `𝓗ⁿF` with `n ≠ -1` vanish on
a nonempty open. The long exact sequence gives the vanishing in every degree `n ∉ {-2, -1}`; in
degree `-2` it uses the injectivity of specialization in degree `-1`. -/
theorem perverseFiniteTraitVanishingDegreeReduction :
    PerverseFiniteTraitVanishingDegreeReductionStatement.{u} := by
  intro hInj k _ _ ℓ _ _ κ _ _ _ a F hP n hn
  let : Fintype κ := Fintype.ofFinite κ
  have hSmooth' : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  have hSmooth : SmoothOfRelativeDimension 1 (fourierLine k).hom := hSmooth'
  let R := MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)
  let : Nontrivial R := by
    refine ⟨0, 1, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ ?_⟩
    have h' := congrArg (Mod.regularEndRingHom (R := Profinite.padicAlgClRingObj.{u} ℓ)) h
    simpa only [map_zero, map_one] using h'.symm
  let : Field R := by
    let e : PadicAlgCl ℓ ≃+* R :=
      RingEquiv.ofBijective (Profinite.PadicAlgCl.constRingHom ℓ)
        ⟨(Profinite.PadicAlgCl.constRingHom ℓ).injective,
          Profinite.PadicAlgCl.constRingHom_surjective ℓ⟩
    exact (e.symm.isField (Field.toIsField _)).toField
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let z : (fourierLine k).left.finitePoints :=
    ⟨fourierBaseChangePoint k κ a, fourierBaseChangePoint_mem_finitePoints k κ a⟩
  let f := 𝟙 (Spec (.of (endRing κ)))
  let B := strictChartPullback Λ (endStrictRingHom κ) f (finiteTargetTraitComplex ℓ a F)
  let S := chartVanishingTriangle Λ f B
  let T := pointStalkCoefficientTriangle Λ (finiteFourierTargetPoint κ) S
  have hT : T ∈ distTriang _ :=
    pointStalkCoefficientTriangle_distinguished Λ (finiteFourierTargetPoint κ) S
      (chosenCoconeTriangle_distinguished (chartSpecialization Λ f B))
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u + 1} R)
  have isZero_of_finrank {M : ModuleCat.{u + 1} R} (hfin : Module.Finite R M)
      (hrank : Module.finrank R M = 0) : IsZero M := by
    have : Subsingleton M := Module.finrank_zero_iff.1 hrank
    exact ModuleCat.isZero_of_subsingleton M
  have h₁ (m : ℤ) (hm₁ : m ≠ -1) (hm₀ : m ≠ 0) : IsZero ((H m).obj T.obj₁) := by
    obtain ⟨hfin, hrank⟩ := finiteTargetSpecialStalk k ℓ F κ a z rfl m
    exact isZero_of_finrank hfin
      (hrank.trans (stalkDimension_eq_zero_of_isCurvePerverse hP hm₁ hm₀ z))
  have h₂ (m : ℤ) (hm : m ≠ -1) : IsZero ((H m).obj T.obj₂) := by
    obtain ⟨hfin, hrank⟩ := finiteTargetNearbyStalk k ℓ F κ a m
    obtain ⟨V, hVne, -, hV⟩ := exists_open_isZero_of_isCurvePerverse closedStalkVanishing hP
    have : Nonempty V := hVne.to_subtype
    have := ModuleCat.subsingleton_of_isZero
      (isZero_genericStalk_of_isZero_restrict V (hV m hm))
    exact isZero_of_finrank hfin (hrank.trans Module.finrank_zero_of_subsingleton)
  change IsZero ((H n).obj T.obj₃)
  by_cases hn2 : n = -2
  · subst hn2
    have hm : Mono ((H (-1)).map T.mor₁) :=
      (ModuleCat.mono_iff_injective _).2 (hInj k ℓ κ a F hP)
    exact isZero_homology_obj₃_of_mono T hT (-2) (h₂ (-2) (by norm_num)) hm
  · exact isZero_homology_obj₃_of_isZero T hT n (h₂ n hn)
      (h₁ (n + 1) (by omega) (by omega))

end Langlands.Henniart.Laumon
