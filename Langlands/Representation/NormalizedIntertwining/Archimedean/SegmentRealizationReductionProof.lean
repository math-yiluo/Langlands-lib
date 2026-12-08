import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReduction

/-!
# The archimedean segment realization over `ℂ`, and over `ℝ` from parameter uniqueness

Over `ℂ` the Langlands parameters of irreducible admissible blocks are unique up to order, so
the segment realization holds. Over `ℝ` it holds for generic and for tempered blocks, and in
general it follows from `RealLanglandsQuotientUniqueStatement`. See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Uniqueness of real Langlands parameters -/

/-- Real Langlands parameters of an irreducible admissible block are unique up to order, if
`RealLanglandsQuotientUniqueStatement` holds. -/
theorem realLanglandsParameter_perm_of_unique (hU : RealLanglandsQuotientUniqueStatement.{0})
    {n : ℕ} {b : Block ℝ n} (hb : b.IsIrreducibleAdmissible) {ds es : List RealBlock}
    (hd : IsRealLanglandsParameter b ds) (he : IsRealLanglandsParameter b es) : ds.Perm es := by
  obtain ⟨hdn, hdo, hdpos, A, hA0, hA⟩ := hd
  obtain ⟨hen, heo, hepos, E, hE0, hE⟩ := he
  exact hU n b.KFinite b.gkRep b.gkLie ds es A E
    (isRealGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hdn hen hdo heo hdpos hepos hA0 hA hE0 hE

/-- The standard module of a real Langlands parameter of a generic irreducible admissible
block maps bijectively onto the block, and it is irreducible. -/
theorem realStandard_bijective_of_generic {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) (hgen : IsRealGenericGKModule n b.gkLie)
    {ds : List RealBlock} {A : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ]
      b.KFinite}
    (hdn : realRank ds = n) (hdo : IsRealLanglandsOrdered ds) (hA0 : A ≠ 0)
    (hA : IsRealStandardIntertwiner n b.gkRep b.gkLie ds A) :
    Function.Bijective A ∧
      IsIrreducibleGKModule (realStandardRep n ds) (realStandardLie n ds) := by
  have hAi := realGenericLanglandsQuotientInjective n b.KFinite b.gkRep b.gkLie ds A
    (isRealGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hgen hdn hdo hA0 hA
  have hAs := hA.surjective hb.1 hA0
  refine ⟨⟨hAi, hAs⟩, realStandardNontrivial n ds hdn, fun W hWK hWL => ?_⟩
  have hmap := hA.isGKSubmodule_map ⟨hWK, hWL⟩
  rcases hb.1.2 _ hmap.1 hmap.2 with hbot | htop
  · exact Or.inl (Submodule.map_injective_of_injective hAi
      (by simpa only [Submodule.map_bot] using hbot))
  · exact Or.inr (Submodule.map_injective_of_injective hAi
      (by simpa only [Submodule.map_top, LinearMap.range_eq_top.2 hAs] using htop))

/-- Real Langlands parameters of a generic irreducible admissible block are unique up to order:
both standard modules map bijectively onto the block, and isomorphic irreducible standard
modules have permuted parameters. -/
theorem realLanglandsParameter_perm_of_generic {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) (hgen : IsRealGenericGKModule n b.gkLie)
    {ds es : List RealBlock} (hd : IsRealLanglandsParameter b ds)
    (he : IsRealLanglandsParameter b es) : ds.Perm es := by
  obtain ⟨hdn, hdo, hdpos, A, hA0, hA⟩ := hd
  obtain ⟨hen, heo, hepos, E, hE0, hE⟩ := he
  obtain ⟨hAb, hdirr⟩ := realStandard_bijective_of_generic hb hgen hdn hdo hA0 hA
  obtain ⟨hEb, heirr⟩ := realStandard_bijective_of_generic hb hgen hen heo hE0 hE
  let d := LinearEquiv.ofBijective A hAb
  let e := LinearEquiv.ofBijective E hEb
  let T := d.trans e.symm
  have hT : IsRealStandardIntertwiner n (realStandardRep n es) (realStandardLie n es) ds
      T.toLinearMap := by
    constructor
    · intro k f
      obtain ⟨hf, hk⟩ := hA.1 k f
      refine ⟨hf, e.injective ?_⟩
      change e (e.symm (A ⟨_, hf⟩)) =
        E (realStandardRep n es ⟨((k : Langlands.GeneralLinear n ℝ) :
          Matrix (Fin n) (Fin n) ℝ), k.2⟩ (T f))
      rw [e.apply_symm_apply, hE.map_realStandardRep, hk]
      change _ = b.gkRep ⟨((k : Langlands.GeneralLinear n ℝ) :
        Matrix (Fin n) (Fin n) ℝ), k.2⟩ (e (e.symm (A f)))
      rw [e.apply_symm_apply]
    · intro X f
      obtain ⟨hf, hX⟩ := hA.2 X f
      refine ⟨hf, e.injective ?_⟩
      change e (e.symm (A ⟨_, hf⟩)) = E (realStandardLie n es (1 ⊗ₜ X) (T f))
      rw [e.apply_symm_apply, hE.map_realStandardLie, hX]
      change _ = b.gkLie (1 ⊗ₜ X) (e (e.symm (A f)))
      rw [e.apply_symm_apply]
  exact realStandardEllipticCartanReduction
    RealStandardEllipticCartan.realStandardEllipticCartanComparison n ds es hdn hen hdpos hepos
    hdirr heirr T.toLinearMap hT T.bijective

/-- Real Langlands parameters of an irreducible admissible block with a parameter of zero real
exponents are unique up to order. -/
theorem realLanglandsParameter_perm_of_temperedBlock {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) (ht : IsTemperedBlock realParameterSystem b)
    {ds es : List RealBlock} (hd : IsRealLanglandsParameter b ds)
    (he : IsRealLanglandsParameter b es) : ds.Perm es := by
  obtain ⟨fs, hf, hzero⟩ := ht
  exact (realLanglandsParameter_perm_of_tempered hb hf hd hzero).symm.trans
    (realLanglandsParameter_perm_of_tempered hb hf he hzero)

/-! ### The realization -/

/-- The pair factors of the real system do not depend on the order of the blocks. -/
theorem realPairFactors_perm :
    (∀ xs xs' ys ys' : List realParameterSystem.Param, xs.Perm xs' → ys.Perm ys' →
      realParameterSystem.pairL xs ys = realParameterSystem.pairL xs' ys') ∧
    ∀ (c : ℝˣ) (xs xs' ys ys' : List realParameterSystem.Param), xs.Perm xs' → ys.Perm ys' →
      ∀ z, realParameterSystem.pairEpsilon xs ys c z =
        realParameterSystem.pairEpsilon xs' ys' c z :=
  ⟨fun _ _ _ _ hx hy => realPairLFactor_perm hx hy,
    fun c _ _ _ _ hx hy z => realPairEpsilon_perm hx hy c _ _ z⟩

/-- The pair factors of the complex system do not depend on the order of the blocks. -/
theorem complexPairFactors_perm :
    (∀ xs xs' ys ys' : List complexParameterSystem.Param, xs.Perm xs' → ys.Perm ys' →
      complexParameterSystem.pairL xs ys = complexParameterSystem.pairL xs' ys') ∧
    ∀ (c : ℂˣ) (xs xs' ys ys' : List complexParameterSystem.Param), xs.Perm xs' →
      ys.Perm ys' → ∀ z, complexParameterSystem.pairEpsilon xs ys c z =
        complexParameterSystem.pairEpsilon xs' ys' c z :=
  ⟨fun _ _ _ _ hx hy => complexPairLFactor_perm hx hy,
    fun c _ _ _ _ hx hy z => complexPairEpsilon_perm hx hy c _ _ z⟩

/-- **The segment realization over `ℂ`.** -/
theorem segmentRealizationFor_complex : SegmentRealizationFor ℂ complexParameterSystem :=
  segmentRealizationFor_of_perm complexParameterSystem
    (fun c xs ys => complexPairEpsilon_differentiable c xs ys) complexPairFactors_perm.1
    complexPairFactors_perm.2 fun _ hb _ _ hd he => complexLanglandsParameter_perm hb hd he

/-- **The segment realization over `ℝ` for generic blocks.** -/
theorem segmentRealizationWith_real_generic :
    SegmentRealizationWith ℝ realParameterSystem
      (fun {n} b => realParameterSystem.IsGeneric (n := n) b) :=
  segmentRealizationWith_of_perm realParameterSystem _
    (fun c xs ys => realPairEpsilon_differentiable c xs ys) realPairFactors_perm.1
    realPairFactors_perm.2 fun _ hb hgen _ _ hd he =>
      realLanglandsParameter_perm_of_generic hb hgen hd he

/-- **The segment realization over `ℝ` for tempered blocks.** -/
theorem segmentRealizationWith_real_tempered :
    SegmentRealizationWith ℝ realParameterSystem
      (fun {n} b => IsTemperedBlock (n := n) realParameterSystem b) :=
  segmentRealizationWith_of_perm realParameterSystem _
    (fun c xs ys => realPairEpsilon_differentiable c xs ys) realPairFactors_perm.1
    realPairFactors_perm.2 fun _ hb ht _ _ hd he =>
      realLanglandsParameter_perm_of_temperedBlock hb ht hd he

/-- **The segment realization over `ℝ`**, from the uniqueness of real Langlands parameters. -/
theorem segmentRealizationFor_real_of_unique (hU : RealLanglandsQuotientUniqueStatement.{0}) :
    SegmentRealizationFor ℝ realParameterSystem :=
  segmentRealizationFor_of_perm realParameterSystem
    (fun c xs ys => realPairEpsilon_differentiable c xs ys) realPairFactors_perm.1
    realPairFactors_perm.2 fun _ hb _ _ hd he => realLanglandsParameter_perm_of_unique hU hb hd he

/-- **Reduction of the segment realization** to the uniqueness of real Langlands
parameters. -/
theorem segmentRealization_of_realLanglandsQuotientUnique
    (hU : RealLanglandsQuotientUniqueStatement.{0}) : SegmentRealizationStatement :=
  ⟨segmentRealizationFor_real_of_unique hU, segmentRealizationFor_complex⟩

/-- **`SegmentRealizationReductionStatement`**: the segment realization over `ℝ` and `ℂ` follows
from the uniqueness of real Langlands parameters. -/
theorem segmentRealizationReduction : SegmentRealizationReductionStatement :=
  segmentRealization_of_realLanglandsQuotientUnique

end Langlands.NormalizedIntertwining.Archimedean
