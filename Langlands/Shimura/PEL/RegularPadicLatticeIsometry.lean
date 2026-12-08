import Langlands.Shimura.PEL.RegularSelfDualLattice
import Langlands.Shimura.Unitary.PadicMatrixProductLattice
import Langlands.Shimura.Unitary.PadicMatrixUnitNormalization

/-!
# Isometries of self-dual regular PEL lattices at an unramified prime
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts

namespace Langlands.Shimura.PEL

open Langlands.Global.AdelicFunctoriality KottwitzUnramified KottwitzUnramified.PadicCharts
  FiniteUnitary

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (charts : PlaceCharts K A (rationalPrimePlace p) n)

local notation "v" => rationalPrimePlace p
local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "M" => MatrixProduct K v n
local notation "S" => integralMatrixOrder p K n
local notation "ε" => padicMatrixChart charts

private def stableLatticeGenerator (Λ : Submodule ℤ_[p] B) [hΛ : Submodule.IsLattice ℚ_[p] Λ]
    (hstable : ∀ a : B, ε a ∈ S → ∀ x ∈ Λ, a * x ∈ Λ) :
    {Q : Mˣ // ∀ x : B, x ∈ Λ ↔ ε x * (↑Q⁻¹ : M) ∈ S} := by
  let e := (ε).restrictScalars ℤ_[p]
  let N := Λ.map e.toLinearMap
  have hN (x : B) : ε x ∈ N ↔ x ∈ Λ := by
    change e.toLinearMap x ∈ Λ.map e.toLinearMap ↔ _
    exact ⟨fun ⟨y, hy, hxy⟩ => e.injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  letI : Submodule.IsLattice ℚ_[p] N := ⟨hΛ.fg.map _, by
    have hset : (N : Set M) = (ε).toLinearMap '' (Λ : Set B) := rfl
    rw [hset, ← Submodule.map_span, hΛ.span_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr (ε).surjective]⟩
  have hmul (a : M) (ha : a ∈ S) (x : M) (hx : x ∈ N) : a * x ∈ N := by
    obtain ⟨a, rfl⟩ := (ε).surjective a
    obtain ⟨x, rfl⟩ := (ε).surjective x
    rw [← map_mul]
    exact (hN _).mpr (hstable a ha x ((hN _).mp hx))
  let Q := productRightGenerator N hmul
  exact ⟨Q.unit, fun x => (hN x).symm.trans (Q.mem_iff (ε x))⟩

variable (σ : SecondKindInvolution E K A)

local notation "τr" => σ.rationalInvolution.baseChange ℚ_[p]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 2000 in
/-- Two full order-stable lattices in the unramified split matrix charts are
isometric by right multiplication when their forms are self-dual with the
same left adjoint and the reference right adjoint is the scalar extension
of the specified second-kind involution. -/
def regularPadicLatticeIsometry [FiniteDimensional ℚ A]
    (hn : 0 < n) (hunram : IsUnramifiedAt v K)
    (τ : AlgebraInvolution ℚ_[p] B) (Λ Λ' : Submodule ℤ_[p] B)
    [Submodule.IsLattice ℚ_[p] Λ] [Submodule.IsLattice ℚ_[p] Λ']
    (hstable : ∀ a : B, ε a ∈ S → ∀ x ∈ Λ, a * x ∈ Λ)
    (hstable' : ∀ a : B, ε a ∈ S → ∀ x ∈ Λ', a * x ∈ Λ')
    (ψ ψ' : LinearMap.BilinForm ℚ_[p] B)
    (hψ : ψ.Nondegenerate) (hψ' : ψ'.Nondegenerate) (halt : ψ.IsAlt) (halt' : ψ'.IsAlt)
    (hleft : FormRespectsInvolution τ ψ) (hleft' : FormRespectsInvolution τ ψ')
    (hright : ∀ b x y : B, ψ (x * b) y = ψ x (y * τr b))
    (hΛ : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap ℤ_[p] ℚ_[p]).range)
    (hΛ' : ∀ x, x ∈ Λ' ↔ ∀ y ∈ Λ', ψ' x y ∈ (algebraMap ℤ_[p] ℚ_[p]).range) :
    RightLatticeIsometry Λ Λ' ψ ψ' := by
  let P := stableLatticeGenerator charts Λ hstable
  let Q := stableLatticeGenerator charts Λ' hstable'
  let a := Units.map (ε).symm.toMonoidHom (P.val⁻¹ * Q.val)
  have hae : ε (a : B) = (↑P.val⁻¹ : M) * (Q.val : M) :=
    (ε).apply_symm_apply _
  have ha (x : B) : x * (a : B) ∈ Λ' ↔ x ∈ Λ := by
    rw [Q.property, P.property, map_mul, hae]
    simp only [← mul_assoc, mul_assoc (ε x * (↑P.val⁻¹ : M)), Units.mul_inv, mul_one]
  let chartsR : PlaceCharts K A v n := fun w =>
    (charts w).trans (matrixBasisChange ((MulEquiv.piUnits P.val w)⁻¹))
  let er := padicMatrixChart chartsR
  have her (x : B) : er x = (P.val : M) * ε x * (↑P.val⁻¹ : M) := funext fun _ => rfl
  have horder (b : B) : (∀ x ∈ Λ, x * b ∈ Λ) ↔ er b ∈ S := by
    constructor
    · intro h
      let x : B := (ε).symm (P.val : M)
      have hx : ε x = (P.val : M) := (ε).apply_symm_apply _
      have hxm : x ∈ Λ := (P.property _).mpr (by rw [hx, Units.mul_inv]; exact (S).one_mem)
      have hxb := (P.property _).mp (h x hxm)
      rwa [map_mul, hx, ← her] at hxb
    · intro h x hx
      apply (P.property _).mpr
      have hmul := (S).mul_mem ((P.property _).mp hx) h
      rw [her, mul_assoc (P.val : M), ← mul_assoc (ε x * (↑P.val⁻¹ : M)),
        mul_assoc (ε x), Units.inv_mul, mul_one, ← mul_assoc, ← map_mul] at hmul
      exact hmul
  let ρ := padicMatrixInvolution σ chartsR
  have hρ (b : B) : ρ (er b) = er (τr b) := by
    change er (τr (er.symm (er b))) = er (τr b)
    exact congrArg (fun z : B => er (τr z)) (er.symm_apply_apply b)
  have hρS (u : M) (hu : u ∈ S) : ρ u ∈ S := by
    obtain ⟨b, rfl⟩ := er.surjective u
    rw [hρ]
    apply (horder (τr b)).mp
    intro x hx
    apply (hΛ (x * τr b)).mpr
    intro y hy
    have hform : ψ (x * τr b) y = ψ x (y * b) :=
      (hright (τr b) x y).trans
        (congrArg (fun z : B => ψ x (y * z)) ((τr).apply_apply b))
    exact hform.symm ▸ (hΛ x).mp hx _ ((horder b).mpr hu y hy)
  refine rightLatticeIsometryOfNormalization τ τr Λ Λ' ψ ψ' hψ hψ' halt halt'
    hleft hleft' hright hΛ hΛ' a ha (fun s hs hsΛ => ?_)
  let u := Units.map er.toMonoidHom s
  have hu : (u : M) ∈ S := (horder _).mp fun x hx => (hsΛ x).mpr hx
  have hui : (↑u⁻¹ : M) ∈ S := by
    change er (↑s⁻¹ : B) ∈ S
    refine (horder _).mp fun x hx => (hsΛ (x * (↑s⁻¹ : B))).mp ?_
    rwa [mul_assoc, Units.inv_mul, mul_one]
  have hus : ρ (u : M) = (u : M) := by
    change ρ (er (s : B)) = er (s : B)
    rw [hρ, hs]
  obtain ⟨c, hc, hci, hcongr⟩ :=
    exists_integralMatrixUnitNormalizer σ chartsR hn hunram hρS u hu hui hus
  let g := Units.map er.symm.toMonoidHom c
  have hg : er (g : B) = (c : M) := er.apply_symm_apply _
  have hgi : er (↑g⁻¹ : B) = (↑c⁻¹ : M) := er.apply_symm_apply _
  have hgm := (horder (g : B)).mpr (hg.symm ▸ hc)
  have hgim := (horder (↑g⁻¹ : B)).mpr (hgi.symm ▸ hci)
  refine ⟨g, fun x => ⟨fun hx => ?_, hgm x⟩, ?_⟩
  · have hh := hgim (x * (g : B)) hx
    rwa [mul_assoc, Units.mul_inv, mul_one] at hh
  · apply er.injective
    rw [map_mul, map_mul, map_one, ← hρ, hg]
    exact hcongr

end Langlands.Shimura.PEL
