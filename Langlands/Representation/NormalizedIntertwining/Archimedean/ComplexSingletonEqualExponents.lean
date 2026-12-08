import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonBoundary
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard

/-! # Injectivity at equal real exponents for complex singleton induction -/

noncomputable section

open scoped Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open LeviTensor

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

/-- For irreducible admissible tempered `GL₁(ℂ)` blocks and any `a : ℂˣ`, every regular
normalized value for `ψ_a` at the adjacent swap of `i` and `j = i + 1` is injective
when all real spectral exponents are equal. -/
def ComplexSingletonAdjacentInjectivityAtEqualExponents : Prop :=
  ∀ (a : ℂˣ) (n : ℕ) (π : Blocks ℂ (singletons n)),
    (∀ k, (π k).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π k)) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      ∀ (s : Fin n → ℂ), (∀ l m, (s l).re = (s m).re) →
        ∀ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s),
          IsNormalizedValue complexParameterSystem a (adjacentPerm i j) π s A → Function.Injective A.val

/-- At equal real exponents the source is an irreducible standard module, so a nonzero
normalized value has zero kernel. -/
theorem complexSingletonAdjacentInjectivityAtEqualExponents :
    ComplexSingletonAdjacentInjectivityAtEqualExponents := by
  intro a n π hπ i j hij s hs A hA
  have hij₀ : (s i - s j).re = 0 := by rw [Complex.sub_re, hs i j, sub_self]
  have hne := complexSingletonAdjacentNonvanishing a n π hπ i j hij s hij₀.ge A hA
  choose d hmem _ using fun k => exists_complexCharacterData_of_block (π k) (hπ k).1
  have hds : IsBlockParameters complexParameterSystem π (fun k => [d k]) := fun k =>
    isComplexLanglandsParameter_singleton_of_mem (π k) (d k) (hmem k)
  have htemp := (complexBlockParameters_tempered (fun k => (hπ k).1) (fun k => (hπ k).2) hds).2
  have hd (k : Fin n) : (d k).exponent.re = 0 := htemp k (d k) (by simp)
  let ds := complexTwistedList d s
  have hlen : ds.length = n := by simp [ds, complexTwistedList]
  have hre (x : ComplexCharacterData) (hx : x ∈ ds) : ∃ k : Fin n, x.exponent.re = (s k).re := by
    change x ∈ List.ofFn _ at hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨k, by simp only [characterOfParams_exponent, Complex.add_re, hd, zero_add]⟩
  have hirr := complexTemperedStandardIrreducible n ds hlen (fun x hx y hy => by
    obtain ⟨l, hl⟩ := hre x hx
    obtain ⟨m, hm⟩ := hre y hy
    rw [hl, hm, hs l m])
  obtain ⟨e, he⟩ := exists_complexInducedEquiv π s d (fun k => (hπ k).1) hds ds rfl
  let T := HarishChandraPair.coefficientIntertwinersComp ⟨e.toLinearMap, he⟩ A
  have hT (w : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)) :
      T.val w = A.val (e w) := rfl
  have hTne : T.val ≠ 0 := by
    intro hzero
    apply hne
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [← hT, hzero]
    rfl
  have hTinj := injective_of_isIrreducibleGKModule T.property hirr hTne
  intro u v huv
  apply e.symm.injective
  apply hTinj
  simpa only [hT, e.apply_symm_apply] using huv

end Langlands.NormalizedIntertwining.Archimedean
