import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientUniqueProof
import Langlands.Representation.Archimedean.RealGenericLanglandsQuotientInjective
import Langlands.Representation.Archimedean.RealStandardEllipticCartanComparisonProof
import Langlands.Representation.Archimedean.RealStandardGenericProof
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof

/-! # Independence of the normalizing factors for tempered archimedean blocks -/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Two complex Langlands parameters of one irreducible admissible block are
permutations of each other. -/
theorem complexLanglandsParameter_perm {n : ℕ} {b : Block ℂ n}
    (hb : b.IsIrreducibleAdmissible) {ds es : List ComplexCharacterData}
    (hd : IsComplexLanglandsParameter b ds) (he : IsComplexLanglandsParameter b es) :
    ds.Perm es := by
  obtain ⟨hdn, hdo, A, hA0, hA⟩ := hd
  obtain ⟨hen, heo, E, hE0, hE⟩ := he
  exact complexLanglandsQuotientUnique n b.KFinite b.gkRep b.gkLie ds es A E
    (isComplexGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hdn hen hdo heo hA0 hA hE0 hE

/-- For an irreducible admissible real block with a zero-real-exponent parameter,
every other Langlands parameter is a permutation of that parameter. -/
theorem realLanglandsParameter_perm_of_tempered {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) {ds es : List RealBlock}
    (hd : IsRealLanglandsParameter b ds) (he : IsRealLanglandsParameter b es)
    (ht : ∀ x ∈ ds, realBlockExponent x = 0) : ds.Perm es := by
  obtain ⟨hdn, _, hdpos, A, hA0, hA⟩ := hd
  obtain ⟨hen, heo, hepos, E, hE0, hE⟩ := he
  have hdirr := realTemperedStandardIrreducible n ds hdn
    (fun x hx y hy => (ht x hx).trans (ht y hy).symm)
  have hAi : Function.Injective A := by
    have hker := hA.isGKSubmodule_ker
    rcases hdirr.2 _ hker.1 hker.2 with hbot | htop
    · exact LinearMap.ker_eq_bot.1 hbot
    · exact (hA0 (LinearMap.ker_eq_top.1 htop)).elim
  let d := LinearEquiv.ofBijective A ⟨hAi, hA.surjective hb.1 hA0⟩
  have hgen : IsRealGenericGKModule n b.gkLie := by
    obtain ⟨l, hl, a, ha, hW⟩ := isRealGeneric_realStandardLie n ds hdn
    refine ⟨l.comp d.symm.toLinearMap, ?_, a, ha, ?_⟩
    · intro h0
      apply hl
      ext f
      simpa using LinearMap.congr_fun h0 (d f)
    · intro X hX v
      obtain ⟨f, rfl⟩ := d.surjective v
      change l (d.symm (b.gkLie (1 ⊗ₜ X) (A f))) = _ * l (d.symm (d f))
      rw [← hA.map_realStandardLie]
      change l (d.symm (d (realStandardLie n ds (1 ⊗ₜ X) f))) = _ * l (d.symm (d f))
      simpa only [LinearEquiv.symm_apply_apply] using hW X hX f
  have hEi := realGenericLanglandsQuotientInjective n b.KFinite b.gkRep b.gkLie es E
    (isRealGKModule_kFinite b.space b.smooth (fun k _ => b.translate k) b.derivative)
    hb.1 hb.2 hgen hen heo hE0 hE
  have hEs := hE.surjective hb.1 hE0
  have heirr : IsIrreducibleGKModule (realStandardRep n es) (realStandardLie n es) := by
    refine ⟨realStandardNontrivial n es hen, fun W hWK hWL => ?_⟩
    have hmap := hE.isGKSubmodule_map ⟨hWK, hWL⟩
    rcases hb.1.2 _ hmap.1 hmap.2 with hbot | htop
    · exact Or.inl (Submodule.map_injective_of_injective hEi
        (by simpa only [Submodule.map_bot] using hbot))
    · exact Or.inr (Submodule.map_injective_of_injective hEi
        (by simpa only [Submodule.map_top, LinearMap.range_eq_top.2 hEs] using htop))
  let e := LinearEquiv.ofBijective E ⟨hEi, hEs⟩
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

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} {B : BlockShape N}

/-- A family of block parameters whose entries all have zero real exponent. -/
def IsTemperedBlockParameters (S : ParameterSystem F) (π : Blocks F B)
    (ds : Fin B.length → List S.Param) : Prop :=
  IsBlockParameters S π ds ∧ ∀ i x, x ∈ ds i → S.exponentRe x = 0

/-- The tempered parameter witnesses of the individual blocks assemble into a family. -/
theorem exists_temperedBlockParameters (S : ParameterSystem F) {π : Blocks F B}
    (ht : ∀ i, IsTemperedBlock S (π i)) : ∃ ds, IsTemperedBlockParameters S π ds := by
  choose ds hds hzero using ht
  exact ⟨ds, hds, hzero⟩

/-- Every real parameter family of irreducible admissible tempered blocks has zero
real exponents. -/
theorem realBlockParameters_tempered {π : Blocks ℝ B} {ds : Fin B.length → List RealBlock}
    (hi : ∀ i, (π i).IsIrreducibleAdmissible) (ht : ∀ i, IsTemperedBlock realParameterSystem (π i))
    (hds : IsBlockParameters realParameterSystem π ds) :
    IsTemperedBlockParameters realParameterSystem π ds := by
  refine ⟨hds, fun i x hx => ?_⟩
  obtain ⟨es, he, hzero⟩ := ht i
  have hp := realLanglandsParameter_perm_of_tempered (hi i) he (hds i) hzero
  exact hzero x (hp.mem_iff.mpr hx)

/-- Every complex parameter family of irreducible admissible tempered blocks has zero
real exponents. -/
theorem complexBlockParameters_tempered {π : Blocks ℂ B}
    {ds : Fin B.length → List ComplexCharacterData}
    (hi : ∀ i, (π i).IsIrreducibleAdmissible)
    (ht : ∀ i, IsTemperedBlock complexParameterSystem (π i))
    (hds : IsBlockParameters complexParameterSystem π ds) :
    IsTemperedBlockParameters complexParameterSystem π ds := by
  refine ⟨hds, fun i x hx => ?_⟩
  obtain ⟨es, he, hzero⟩ := ht i
  have hp := complexLanglandsParameter_perm (hi i) he (hds i)
  exact hzero x (hp.mem_iff.mpr hx)

end Langlands.NormalizedIntertwining.Archimedean
