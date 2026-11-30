import Langlands.MathlibBase

/-!
# Integrality along a composite with an integral map

Let `f : R →+* A` be integral and `i : A →+* B`. An element of `B` is integral over `A` (via `i`)
if and only if it is integral over `R` (via `i ∘ f`). In particular, if a subring `C` of `B`
consists exactly of the elements integral over `R`, it consists exactly of the elements
integral over `A`.
-/

namespace Langlands.CommutativeAlgebra.IntegralElemTower

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- **Transitivity.** If `f` is integral, an element of `B` integral over `A` via `i` is
integral over `R` via `i ∘ f`. -/
theorem isIntegralElem_comp {f : R →+* A} (hf : f.IsIntegral) {i : A →+* B} {x : B}
    (hx : i.IsIntegralElem x) : (i.comp f).IsIntegralElem x :=
  letI := f.toAlgebra
  letI := i.toAlgebra
  letI := (i.comp f).toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral R A := ⟨hf⟩
  isIntegral_trans (R := R) (A := A) x hx

/-- If `f` is integral and `h = i ∘ f` pointwise, then integrality over `A` via `i` is
integrality over `R` via `h`. -/
theorem isIntegralElem_iff {f : R →+* A} (hf : f.IsIntegral) (i : A →+* B) (h : R →+* B)
    (hh : ∀ r : R, h r = i (f r)) (x : B) : i.IsIntegralElem x ↔ h.IsIntegralElem x := by
  obtain rfl : h = i.comp f := RingHom.ext hh
  exact ⟨isIntegralElem_comp hf, RingHom.IsIntegralElem.of_comp⟩

/-- **Integral closures.** If `f` is integral and the subring `C` of `B` consists exactly of
the elements integral over `R` via `h = i ∘ f`, then it consists exactly of the elements
integral over `A` via `i`. -/
theorem mem_iff_isIntegralElem {f : R →+* A} (hf : f.IsIntegral) (i : A →+* B) (h : R →+* B)
    (hh : ∀ r : R, h r = i (f r)) (C : Subring B) (hC : ∀ x : B, x ∈ C ↔ h.IsIntegralElem x)
    (x : B) : x ∈ C ↔ i.IsIntegralElem x :=
  (hC x).trans (isIntegralElem_iff hf i h hh x).symm

end Langlands.CommutativeAlgebra.IntegralElemTower
