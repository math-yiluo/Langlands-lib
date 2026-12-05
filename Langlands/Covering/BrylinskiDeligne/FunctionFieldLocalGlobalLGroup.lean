import Langlands.Covering.BrylinskiDeligne.LocalGlobalLGroup
import Langlands.Covering.BrylinskiDeligne.FunctionFieldGlobalLGroup

/-! # From the L-group at a place of a function field to the global L-group

Let `F` be a function field over a finite field `k`, `n > 0` with a primitive `n`-th root of
unity in `F`, `ε : μₙ(F) → ℂˣ`, and `v` a place of `F` with completion `F_v`. For a lattice datum
over `F` and a base change `pK` of its pinning to `F_v`, this module instantiates the
local–global homomorphisms of `LocalGlobalLGroup` with the local `n`-th Hilbert pairing of `F_v`
through `ε`, the inclusion `F_vˣ/F_vˣⁿ → 𝔸ˣ/𝔸ˣⁿ` at `v`, the image of `Fˣ` and the principal
map. The two compatibilities they need are the restriction of the idelic Hilbert pairing of the
function field to one place. This gives a homomorphism from the fundamental extension of the
base-changed lattice datum to the global fundamental extension of `FunctionFieldGlobalLGroup`,
and, for the data `θ`, `ρ_v`, `τ` of the generic construction, a homomorphism from the L-group
extension of the base-changed lattice datum over `W_v` to the global L-group extension. -/

noncomputable section

universe u v y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology Langlands.KTheory Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

attribute [local instance high] curveIdelesModPowCommGroup

section Pairing

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F] (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (ε : rootsOfUnity n F →* ℂˣ)
  (v : AlgebraicCurve.Place k F)

omit [NeZero n] in
/-- The map `Fˣ/Fˣⁿ → F_vˣ/F_vˣⁿ` through the idèles is the map induced by `F → F_v`. -/
theorem curvePrincipalPlaceModPow_eq_unitsModPowMap :
    curvePrincipalPlaceModPow (n := n) v = unitsModPowMap F (curvePlaceCompletion v) n :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun a =>
    (curvePrincipalPlaceModPow_mk v a).trans
      (unitsModPowMap_mk F (curvePlaceCompletion v) n a).symm)

/-- The idelic Hilbert pairing of the function field, composed with `ε`, of two classes supported
at `v` is the local Hilbert pairing at `v` composed with `ε`. -/
theorem curveIdeleComplexHilbertPairing_singlePlace
    (a b : UnitsModPow (curvePlaceCompletion v) n) :
    curveIdeleComplexHilbertPairing k F n hζ ε (curveSinglePlaceIdeleModPow v a)
        (curveSinglePlaceIdeleModPow v b) =
      curvePlaceComplexHilbertPairing k F n hζ ε v a b :=
  DFunLike.congr_fun
    (DFunLike.congr_fun (curveIdeleComplexHilbertPairing_comp_singlePlace k F n hζ ε v) a) b

/-- The idelic Hilbert pairing of the function field, composed with `ε`, of a principal class
and a class supported at `v` is the local Hilbert pairing at `v` of the image of the principal
class in `F_vˣ/F_vˣⁿ` and the local class. -/
theorem curveIdeleComplexHilbertPairing_principal_singlePlace (b : UnitsModPow F n)
    (a : UnitsModPow (curvePlaceCompletion v) n) :
    curveIdeleComplexHilbertPairing k F n hζ ε (curvePrincipalIdeleModPow k F n b)
        (curveSinglePlaceIdeleModPow v a) =
      curvePlaceComplexHilbertPairing k F n hζ ε v
        (unitsModPowMap F (curvePlaceCompletion v) n b) a := by
  rw [← curvePrincipalPlaceModPow_eq_unitsModPowMap]
  change ε (curveIdeleHilbertPairingModPow hζ (curvePrincipalIdeleModPow k F n b)
      (curveSinglePlaceIdeleModPow v a)) =
    ε (curvePlaceHilbertPairingModPow hζ v (curvePrincipalPlaceModPow v b) a)
  rw [curveIdeleHilbertPairingModPow_principal_singlePlace]

end Pairing

section FunctionField

variable {k F : Type} [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F] (n : ℕ) [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (ε : rootsOfUnity n F →* ℂˣ)
  (v : AlgebraicCurve.Place k F)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)
  (pK : p.BaseChange (curvePlaceCompletion v))

/-- The homomorphism from the fundamental extension of the base change of the lattice datum to
the completion `F_v`, formed with the local Hilbert pairing at `v`, to the global fundamental
extension of the lattice datum over the function field `F`. -/
def functionFieldFundamentalLocalGlobal :
    Fundamental (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v) →*
      FunctionFieldGlobalFundamental k 𝔈 n hζ ε :=
  (𝔈.fundamentalLocalGlobal pK n (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (curvePlaceComplexHilbertPairing k F n hζ ε v) (curveSinglePlaceIdeleModPow v)
    (curveIdeleComplexHilbertPairing_singlePlace n hζ ε v)
    (curveIdeleComplexHilbertPairing_principal_singlePlace n hζ ε v) :)

/-- On the character groups the homomorphism is restriction along the identification of the
lattice quotients. -/
theorem functionFieldFundamentalLocalGlobal_inl
    (ψ : LatticeQuotientCharacter (Q.baseChange pK) n) :
    functionFieldFundamentalLocalGlobal n hζ ε v 𝔈 pK
        ((fundamentalExtension (𝔈.baseChange pK) n
          (curvePlaceComplexHilbertPairing k F n hζ ε v)).inl ψ) =
      (functionFieldGlobalFundamentalExtension k 𝔈 n hζ ε).inl
        (latticeQuotientCharacterBaseChange pK Q n ψ) :=
  (𝔈.fundamentalLocalGlobal_inl pK n (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (curvePlaceComplexHilbertPairing k F n hζ ε v) (curveSinglePlaceIdeleModPow v)
    (curveIdeleComplexHilbertPairing_singlePlace n hζ ε v)
    (curveIdeleComplexHilbertPairing_principal_singlePlace n hζ ε v) ψ :)

/-- The homomorphism covers the map `F_vˣ/F_vˣⁿ → 𝔸ˣ/Fˣ𝔸ˣⁿ` given by the inclusion at `v`. -/
theorem functionFieldFundamentalLocalGlobal_rightHom
    (z : Fundamental (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v)) :
    (functionFieldGlobalFundamentalExtension k 𝔈 n hζ ε).rightHom
        (functionFieldFundamentalLocalGlobal n hζ ε v 𝔈 pK z) =
      QuotientGroup.mk' (curvePrincipalIdeleModPow k F n).range
        (curveSinglePlaceIdeleModPow v
          ((fundamentalExtension (𝔈.baseChange pK) n
            (curvePlaceComplexHilbertPairing k F n hζ ε v)).rightHom z)) :=
  (𝔈.fundamentalLocalGlobal_rightHom pK n (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (curvePlaceComplexHilbertPairing k F n hζ ε v) (curveSinglePlaceIdeleModPow v)
    (curveIdeleComplexHilbertPairing_singlePlace n hζ ε v)
    (curveIdeleComplexHilbertPairing_principal_singlePlace n hζ ε v) z :)

section LGroup

variable {Hv : Type*} [Group Hv] {W : Type y} [Group W] {Wv : Type*} [Group Wv]
  (ζv : LatticeQuotientCharacter (Q.baseChange pK) n →* Subgroup.center Hv)
  (θ : Hv →* DualGroupPoints Q n)
  (hθ : ∀ ψ, θ (ζv ψ : Hv) =
    (dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ) : DualGroupPoints Q n))
  (ρ : W →* CurveIdelesModPrincipalPow k F n)
  (ρv : Wv →* UnitsModPow (curvePlaceCompletion v) n) (τ : Wv →* W)
  (hρ : ∀ w, ρ (τ w) =
    QuotientGroup.mk' (curvePrincipalIdeleModPow k F n).range
      (curveSinglePlaceIdeleModPow v (ρv w)))

/-- The homomorphism from the L-group extension over `W_v` of the base change of the lattice
datum to `F_v`, formed with the local Hilbert pairing at `v`, a homomorphism `ζ_v` from the
character group into the centre of a group `H_v` and `ρ_v : W_v → F_vˣ/F_vˣⁿ`, to the global
L-group extension of the function field over `W`, for a homomorphism `θ : H_v → G∨(ℂ)`
compatible with the pushouts and a homomorphism `τ : W_v → W` with `ρ ∘ τ` equal to `ρ_v`
followed by the inclusion at `v`. -/
def functionFieldLGroupLocalGlobal :
    LGroup (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v) ζv ρv →*
      FunctionFieldGlobalLGroup 𝔈 n hζ ε ρ :=
  (𝔈.lGroupLocalGlobal pK n (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (curvePlaceComplexHilbertPairing k F n hζ ε v) (curveSinglePlaceIdeleModPow v)
    (curveIdeleComplexHilbertPairing_singlePlace n hζ ε v)
    (curveIdeleComplexHilbertPairing_principal_singlePlace n hζ ε v)
    (dualCentreCharacter Q n) ζv θ hθ ρ ρv τ hρ :)

/-- On the kernels the homomorphism is `θ`. -/
theorem functionFieldLGroupLocalGlobal_inl (c : Hv) :
    functionFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ
        ((lGroupExtension (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v) ζv
          ρv).inl c) =
      (functionFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).inl (θ c) :=
  (𝔈.lGroupLocalGlobal_inl pK n (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (curvePlaceComplexHilbertPairing k F n hζ ε v) (curveSinglePlaceIdeleModPow v)
    (curveIdeleComplexHilbertPairing_singlePlace n hζ ε v)
    (curveIdeleComplexHilbertPairing_principal_singlePlace n hζ ε v)
    (dualCentreCharacter Q n) ζv θ hθ ρ ρv τ hρ c :)

/-- The homomorphism covers `τ : W_v → W`. -/
theorem functionFieldLGroupLocalGlobal_rightHom
    (z : LGroup (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v) ζv ρv) :
    (functionFieldGlobalLGroupExtension 𝔈 n hζ ε ρ).rightHom
        (functionFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ z) =
      τ ((lGroupExtension (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v) ζv
        ρv).rightHom z) :=
  rfl

/-- The homomorphism carries the canonical splitting of the local L-group extension over the
kernel of `ρ_v` to the canonical splitting of the global L-group extension over the kernel of
`ρ`. -/
theorem functionFieldLGroupLocalGlobal_kerSplitting (w : ρv.ker) :
    functionFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ
        (lGroupKerSplitting (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v)
          ζv ρv w) =
      functionFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ
        ⟨τ w, pullbackMap_mem_ker ρv ρ τ
          ((QuotientGroup.mk' (curvePrincipalIdeleModPow k F n).range).comp
            (curveSinglePlaceIdeleModPow v)) hρ w⟩ :=
  (𝔈.lGroupLocalGlobal_kerSplitting pK n (curveIdeleComplexHilbertPairing k F n hζ ε)
    (curveIdeleComplexHilbertPairing_pow k F n hζ ε) (curvePrincipalIdeleModPow k F n).range
    (curveIdeleComplexHilbertPairing_principal k F n hζ ε)
    (curveIdeleComplexHilbertPairing_swap k F n hζ ε)
    (curvePrincipalIdeleModPow k F n) (curvePrincipalIdeleModPow_mem_range k F n)
    (curvePlaceComplexHilbertPairing k F n hζ ε v) (curveSinglePlaceIdeleModPow v)
    (curveIdeleComplexHilbertPairing_singlePlace n hζ ε v)
    (curveIdeleComplexHilbertPairing_principal_singlePlace n hζ ε v)
    (dualCentreCharacter Q n) ζv θ hθ ρ ρv τ hρ w :)

end LGroup

end FunctionField

end Langlands.Covering.BrylinskiDeligne
