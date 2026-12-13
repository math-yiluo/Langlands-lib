import Langlands.BaseChange.Norm
import Langlands.BaseChange.Unitary.SimilitudeTorusCohomology
import Langlands.Global.Adelic
import Langlands.GroupScheme.TensorGaloisPoint

/-! # Cyclic extension of the norm resolution for a similitude torus -/

noncomputable section

open Langlands.Global Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {A B : Type} [CommGroup A] [CommGroup B]

/-- The product along an orbit of the generator, taken in the upper group. -/
def cyclicOrbitProduct (s : B →* B) (l : ℕ) (x : B) : B :=
  ∏ m ∈ Finset.range l, s^[m] x

/-- Fixed unit descent and Hilbert 90, expressed using a cyclic product. -/
structure CyclicUnitDescent (i : A →* B) (s : B →* B) (l : ℕ) : Prop where
  injective : Function.Injective i
  fixed : ∀ x, s (i x) = i x
  descend : ∀ y, s y = y → ∃ x, i x = y
  hilbert : ∀ y, cyclicOrbitProduct s l y = 1 → ∃ x, x / s x = y

namespace SimilitudeTorus

variable {k R S : Type} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Extend a test algebra by the cyclic field on the left. -/
abbrev cyclicInclusion (k L R : Type) [Field k] [Field L] [Algebra k L]
    [CommRing R] [Algebra k R] : R →ₐ[k] L ⊗[k] R := Algebra.TensorProduct.includeRight

/-- Change of coefficients on the group of fixed-algebra units. -/
abbrev fixedUnitMap (K : Type) [Field K] [Algebra k K] (f : R →ₐ[k] S) :
    (FixedAlgebra k K R)ˣ →* (FixedAlgebra k K S)ˣ := Units.map (fixedMap K f).toMonoidHom

/-- Fixed unit descent and Hilbert 90 on both terms of the resolution. -/
def ResolutionDescent (k K P L R : Type) [Field k] [Field K] [Field P] [Field L]
    [CommRing R] [Algebra k K] [Algebra K P] [Algebra k L] [Algebra k R]
    (σ : L ≃ₐ[k] L) (l : ℕ) : Prop :=
  CyclicUnitDescent (A := Ambient k K P R) (B := Ambient k K P (L ⊗[k] R))
    (ambientMap (cyclicInclusion k L R)) (ambientMap (coefficientConjugate k L R σ)) l ∧
  CyclicUnitDescent (fixedUnitMap K (cyclicInclusion k L R))
    (fixedUnitMap K (coefficientConjugate k L R σ)) l

/-- The ambient norm equation with prescribed value downstairs. -/
def IsAmbientCyclicNorm {k K P L R : Type} [Field k] [Field K] [Field P] [Field L]
    [CommRing R] [Algebra k K] [Algebra K P] [Algebra k L] [Algebra k R]
    (σ : L ≃ₐ[k] L) (l : ℕ) (g : Ambient k K P R) (x : Ambient k K P (L ⊗[k] R)) : Prop :=
  cyclicOrbitProduct (B := Ambient k K P (L ⊗[k] R))
    (ambientMap (coefficientConjugate k L R σ)) l x = ambientMap (cyclicInclusion k L R) g

/-- Descent on the norm resolution and existence of a rational norm lift
with a compatible Gram parameter whenever there is an adelic ambient lift. -/
def CyclicNormResolution : Prop :=
  ∀ (k K P L : Type) [Field k] [Field K] [Field P] [Field L]
    [NumberField k] [NumberField K] [NumberField P] [Algebra k K] [Algebra K P]
    [Algebra k P] [IsScalarTower k K P] [FiniteDimensional K P]
    [Algebra k L] [FiniteDimensional k L] (σ : L ≃ₐ[k] L) (l : ℕ),
    IsCyclicAlgebra σ l → IsField (P ⊗[k] L) →
    ResolutionDescent k K P L k σ l ∧ ResolutionDescent k K P L (Adeles k) σ l ∧
    ∀ g : Ambient k K P k, resolution k K P k g = 1 →
      (∃ x, IsAmbientCyclicNorm σ l (ambientMap (Algebra.ofId k (Adeles k)) g) x) →
      ∃ (x₀ : Ambient k K P (L ⊗[k] k)) (d₀ : (FixedAlgebra k K (L ⊗[k] k))ˣ),
        IsAmbientCyclicNorm σ l g x₀ ∧ resolution k K P (L ⊗[k] k) x₀ =
          d₀ / fixedUnitMap K (coefficientConjugate k L k σ) d₀

end SimilitudeTorus

end Langlands.BaseChange.Unitary
