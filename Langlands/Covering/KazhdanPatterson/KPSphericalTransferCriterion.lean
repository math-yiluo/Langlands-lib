import Langlands.Covering.KazhdanPatterson.KPSphericalCartanTransfer
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalInjectivity

/-! # A criterion for multiplicativity of spherical Cartan transfer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Multiplicative GeneralLinear GeneralLinear.PositiveSpherical

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C E' C' : Type*} [Group E] [Group C] [Group E'] [Group C']
variable (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (N : CoverSphericalModel (ValuativeRel.valuation F) m E' C')

local notation "S" => sphericalHeckeSubmodule M.κ.range M.ζ M.χ
local notation "R" => sphericalHeckeSubmodule N.κ.range N.ζ N.χ
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ

/-- Every compatible parameter for the first model admits a compatible parameter for
the second with matching eigenvalues on all normalized dominant cells. -/
def IsCartanEigenvalueComparison : Prop :=
  ∀ ω : X, ω (ofAdd 1) = M.χ M.tC → ∃ η : X, η (ofAdd 1) = N.χ N.tC ∧
    ∀ b, N.sphericalEigenvalue η (N.normalizedCartanFunction b) =
      M.sphericalEigenvalue ω (M.normalizedCartanFunction b)

variable [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace E'] [IsTopologicalGroup E']
  (hc : IsCompact (M.κ.range : Set E)) (ho : IsOpen (M.κ.range : Set E))
  (hc' : IsCompact (N.κ.range : Set E')) (ho' : IsOpen (N.κ.range : Set E'))

/-- Spherical eigenvalues as linear forms on the spherical subspace. -/
def CoverSphericalModel.sphericalEigenform (hc : IsCompact (M.κ.range : Set E))
    (ho : IsOpen (M.κ.range : Set E)) (ω : X) : S →ₗ[ℂ] ℂ where
  toFun φ := M.sphericalEigenvalue ω φ.val
  map_add' φ ψ := M.sphericalEigenvalue_add ω hc ho φ.property ψ.property
  map_smul' c φ := M.sphericalEigenvalue_smul ω c φ.val

variable (T : (E → ℂ) →ₗ[ℂ] (E' → ℂ))
  (hbij : Set.BijOn T (sphericalHeckeSubmodule M.κ.range M.ζ M.χ : Set (E → ℂ)) (sphericalHeckeSubmodule N.κ.range N.ζ N.χ : Set (E' → ℂ)))
  (hT : ∀ b, T (M.normalizedCartanFunction b) = N.normalizedCartanFunction b)
  (hcomp : IsCartanEigenvalueComparison M N)

include hc ho hc' ho' hbij hT hcomp in
theorem IsCartanEigenvalueComparison.on_subspace (ω : X) (hω : ω (ofAdd 1) = M.χ M.tC) :
    ∃ η : X, η (ofAdd 1) = N.χ N.tC ∧ ∀ φ ∈ S,
      N.sphericalEigenvalue η (T φ) = M.sphericalEigenvalue ω φ := by
  obtain ⟨η, hη, he⟩ := hcomp ω hω
  let U : S →ₗ[ℂ] R := (T.comp (S).subtype).codRestrict R (fun x => hbij.1 x.property)
  have heq : (N.sphericalEigenform hc' ho' η).comp U = M.sphericalEigenform hc ho ω := by
    apply M.normalizedCartanBasis.ext
    intro b
    change N.sphericalEigenvalue η (T (M.normalizedCartanBasis b).val) =
      M.sphericalEigenvalue ω (M.normalizedCartanBasis b).val
    rw [M.normalizedCartanBasis_apply, hT, he]
  exact ⟨η, hη, fun φ hφ => DFunLike.congr_fun heq ⟨φ, hφ⟩⟩

include hc ho hc' ho' hbij hT hcomp in
/-- Comparison on the two bases plus separation in the source imply that the transfer
respects convolution and that the target spherical algebra is commutative. -/
theorem IsCartanEigenvalueComparison.transfer
    (hsep : ∀ φ ∈ S, ∀ ψ ∈ S, (∀ ω : X, ω (ofAdd 1) = M.χ M.tC →
      M.sphericalEigenvalue ω φ = M.sphericalEigenvalue ω ψ) → φ = ψ) :
    (∀ φ ∈ S, ∀ ψ ∈ S, T (sphericalConvolution M.κ.range M.ζ φ ψ) =
      sphericalConvolution N.κ.range N.ζ (T φ) (T ψ)) ∧
    (∀ φ ∈ R, ∀ ψ ∈ R, sphericalConvolution N.κ.range N.ζ φ ψ =
      sphericalConvolution N.κ.range N.ζ ψ φ) := by
  have hmul (φ) (hφ : φ ∈ S) (ψ) (hψ : ψ ∈ S) : T (sphericalConvolution M.κ.range M.ζ φ ψ) =
      sphericalConvolution N.κ.range N.ζ (T φ) (T ψ) := by
    have h₁ := sphericalConvolution_mem M.κ.range M.ζ_comm hc ho hφ hψ
    have h₂ := sphericalConvolution_mem N.κ.range N.ζ_comm hc' ho' (hbij.1 hφ) (hbij.1 hψ)
    obtain ⟨f, hf, he⟩ := hbij.2.2 h₂
    rw [← he]
    apply congrArg T
    apply hsep _ h₁ f hf
    intro ω hω
    obtain ⟨η, hη, hmatch⟩ := IsCartanEigenvalueComparison.on_subspace M N hc ho hc' ho'
      T hbij hT hcomp ω hω
    rw [M.sphericalEigenvalue_convolution ω hω hc ho hφ hψ, ← hmatch f hf, he,
      N.sphericalEigenvalue_convolution η hη hc' ho' (hbij.1 hφ) (hbij.1 hψ),
      hmatch φ hφ, hmatch ψ hψ]
  refine ⟨hmul, ?_⟩
  intro x hx y hy
  obtain ⟨φ, hφ, rfl⟩ := hbij.2.2 hx
  obtain ⟨ψ, hψ, rfl⟩ := hbij.2.2 hy
  rw [← hmul φ hφ ψ hψ, ← hmul ψ hψ φ hφ]
  apply congrArg T
  apply hsep _ (sphericalConvolution_mem M.κ.range M.ζ_comm hc ho hφ hψ) _
    (sphericalConvolution_mem M.κ.range M.ζ_comm hc ho hψ hφ)
  intro ω hω
  rw [M.sphericalEigenvalue_convolution ω hω hc ho hφ hψ,
    M.sphericalEigenvalue_convolution ω hω hc ho hψ hφ, mul_comm]

section Linear

variable {π : Fˣ} (hπ : FML.ord F (π : F) = 1) (χ : Fˣ →* ℂˣ)
  (hχ : ∀ a : Fˣ, GeneralLinear.scalar a ∈ maximalCompact F m → χ a = 1)

local notation "A" => linearSphericalModel (isUniformizingElement_of_ord_eq_one hπ) χ hχ
local notation "H" => sphericalHeckeSubmodule (MonoidHom.range (CoverSphericalModel.κ A))
  (CoverSphericalModel.ζ A) χ
local notation "G" => GeneralLinear (m + 1) F

include hc' ho' in
/-- Application of the criterion with the ordinary linear group as the source. -/
theorem IsCartanEigenvalueComparison.of_linear
    (hK : IsCompact (maximalCompact F m : Set (G))) (h : IsCartanEigenvalueComparison A N) :
    ∃ U : (G → ℂ) →ₗ[ℂ] (E' → ℂ), Set.BijOn U (H : Set (G → ℂ)) (R : Set (E' → ℂ)) ∧
      (∀ b, U ((A).normalizedCartanFunction b) = N.normalizedCartanFunction b) ∧
      (∀ φ ∈ H, ∀ ψ ∈ H, U (sphericalConvolution (A).κ.range (A).ζ φ ψ) =
        sphericalConvolution N.κ.range N.ζ (U φ) (U ψ)) ∧
      (∀ φ ∈ R, ∀ ψ ∈ R, sphericalConvolution N.κ.range N.ζ φ ψ =
        sphericalConvolution N.κ.range N.ζ ψ φ) := by
  obtain ⟨U, hU, hb⟩ := exists_normalizedCartanTransfer A N
  have hk : (A).κ.range = maximalCompact F m := Subgroup.range_subtype _
  refine ⟨U, hU, hb, IsCartanEigenvalueComparison.transfer A N (hk.symm ▸ hK)
    (hk.symm ▸ isOpen_maximalCompact m) hc' ho' U hU hb h ?_⟩
  intro φ hφ ψ hψ he
  exact linearSphericalTransform_injOn hπ χ hχ hK hφ hψ (funext fun ω => he ω.val ω.property)

end Linear

end Langlands.KazhdanPatterson
