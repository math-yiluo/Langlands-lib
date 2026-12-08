import Langlands.Covering.KazhdanPatterson.KPComplexPlaceKernelCharacterStatement
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceLocalCover
import Langlands.Covering.KazhdanPatterson.SteinbergKernelCharacter

/-! # Proof that the Steinberg kernel homomorphism at a complex place is trivial -/

namespace Langlands.KazhdanPatterson

open KTheory NumberField

universe u

/-- At a complex place of a number field containing a primitive `n`-th root of unity, a
homomorphism from the central type A Steinberg kernel to the `n`-th roots of unity that sends
each torus defect to the inverse of the place pairing, in either convention, is trivial: the
pairing is trivial at a complex place, and a finite-exponent kernel character that kills the
torus defects is trivial. -/
theorem kpComplexPlaceKernelCharacter : KPComplexPlaceKernelCharacterStatement.{u} := by
  intro K _ _ n _ hζ w r hw hc ρ H hH hρ
  have hH1 : H = 1 := by
    rcases hH with rfl | rfl
    · exact kpNumberFieldPlacePairing_of_isComplex hζ hw
    · exact WeilHilbertSymbol.kpNumberFieldPlacePairing_of_isComplex hζ hw
  have : CharZero (placeCompletion K (.inr w)) :=
    charZero_of_injective_algebraMap (algebraMap K (placeCompletion K (.inr w))).injective
  have hn : (n : placeCompletion K (.inr w)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => by
    apply Subtype.ext
    simpa using (mem_rootsOfUnity n (a : Kˣ)).mp a.property
  refine MonoidHom.ext fun z => ?_
  rw [MonoidHom.one_apply]
  refine steinbergKernelCharacter_eq_one_of_defects hc ρ n hn hA (fun α x y => ?_) z
  rw [hρ, hH1, MonoidHom.one_apply, MonoidHom.one_apply, inv_one]

end Langlands.KazhdanPatterson
