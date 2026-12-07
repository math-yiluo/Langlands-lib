import Langlands.Global.AdelicBlockScalarSections
import Langlands.Global.Factors.CuspidalPairEisensteinPartialOpenCell
import Langlands.Global.Factors.CuspidalBlockInductionReferences

/-! # Sections induced from cuspidal data of several blocks

For cuspidal realizations `T i` of `GL_{m i + 1}` and the standard block shape with block sizes
`m i + 1`, the smooth, right `K`-finite sections of the cuspidal tensor induced to `GL_{n+1}(𝔸)`,
and those built from cusp forms spherical outside a finite set of places. The conditions extend
`IsSection` and `IsSphericalSectionOutside` for cuspidal-pair Eisenstein series to one
realization per block. See the paired Markdown.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearBlockSection

open Automorphic AdelicBlockParabolic AdelicBlockDeterminantCharacter
  PrimitiveAdelicHeight NumberField
open CuspidalBlockInduction (blockShape)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)

/-- Smooth, right `K`-finite normalized sections of the tensor product of the cuspidal
realizations `T i`, induced from the standard parabolic with block sizes `m i + 1`: `φ` is
smooth in the archimedean variable, right invariant under an open subgroup of `GL_{n+1}(𝔸_f)`,
right `K`-finite for the standard maximal compact subgroup, left invariant under the adelic
points of the unipotent radical, and for every `κ` in the standard maximal compact subgroup its
normalized Levi slice `z ↦ δ_P(z)^(-1/2) φ(z κ)` is a finite linear combination of products
`∏ i x_i(z_i)` of cusp forms `x_i` of `T i`. -/
def IsBlockSection (T : ∀ i, CuspidalOperatorRealization F (m i))
    (φ : AdelicGL F (n + 1) → ℂ) : Prop :=
  (∀ b : FiniteAdelicGL F (n + 1),
    (fun a => φ (AdelicGL.pair F (n + 1) a b)) ∈ ArchimedeanGL.smoothFunctions F (n + 1)) ∧
  (∃ J : OpenSubgroup (FiniteAdelicGL F (n + 1)),
    ∀ (j : J) (g : AdelicGL F (n + 1)), φ (g * AdelicGL.ofFinite F (n + 1) j.val) = φ g) ∧
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range
    (fun κ : standardCompact F (n + 1) => fun g => φ (g * κ.val)))) ∧
  (∀ (u : (blockShape hm).unipotentSubgroup (Adeles F)) (g : AdelicGL F (n + 1)),
    φ (u.val * g) = φ g) ∧
  ∀ κ : standardCompact F (n + 1),
    AdelicBlockScalarSections.normalizedSlice F (blockShape hm) φ κ ∈
      AdelicBlockScalarSections.coefficientValues F (blockShape hm) (fun i => (T i).realization)

/-- Sections built from cusp forms spherical outside `S`: `φ` is right invariant under
`GL_{n+1}(𝒪_v)` at every finite place `v ∉ S`, and for every `κ` in the standard maximal
compact subgroup its normalized Levi slice is a finite linear combination of products
`∏ i x_i(z_i)` of cusp forms `x_i` of `T i` fixed by `GL(𝒪_v)` at every finite place
`v ∉ S`. -/
def IsBlockSphericalSectionOutside (T : ∀ i, CuspidalOperatorRealization F (m i))
    (S : Finset (FinitePlace F)) (φ : AdelicGL F (n + 1) → ℂ) : Prop :=
  (∀ v ∉ S, ∀ c ∈ FiniteAdelicGL.localIntegral F (n + 1) v, ∀ g : AdelicGL F (n + 1),
    φ (g * AdelicGL.ofFinite F (n + 1) (FiniteAdelicGL.localInclusion F (n + 1) v c)) =
      φ g) ∧
  ∀ κ : standardCompact F (n + 1),
    AdelicBlockScalarSections.normalizedSlice F (blockShape hm) φ κ ∈
      Submodule.span ℂ (Set.range fun v :
          (∀ i, {x : (T i).Space // RankinSelbergGlobal.IsSphericalOutside F (T i) S x}) =>
        fun z : FullLevi F (blockShape hm) =>
          ∏ i, ContinuousRationalFunctions.evaluate F (m i + 1)
            ((T i).realization.toContinuous (v i).1) (z i))

end Langlands.Global.GeneralLinearBlockSection
