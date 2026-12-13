import Langlands.Covering.KazhdanPatterson.KPSphericalPositiveTransfer

/-! # The Kazhdan–Patterson spherical Hecke transfer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

section Central

variable {G C : Type*} [Group G] [Group C] {K : Subgroup G} {ζ : C →* G} {χ : C →* ℂˣ}
  (hs : Function.Surjective ζ) {φ ψ : G → ℂ}

include hs in
private theorem central_spherical_eq (hφ : IsSphericalHeckeFunction K ζ χ φ)
    (hψ : IsSphericalHeckeFunction K ζ χ ψ) (h1 : ψ 1 = 1) : φ = φ 1 • ψ := by
  funext x
  obtain ⟨c, rfl⟩ := hs x
  rw [Pi.smul_apply, smul_eq_mul, ← mul_one (ζ c), hφ.2.1, hψ.2.1, h1, mul_one, mul_comm]

include hs in
private theorem central_convolution (hφ : IsSphericalHeckeFunction K ζ χ φ)
    (hψ : IsSphericalHeckeFunction K ζ χ ψ) : sphericalConvolution K ζ φ ψ = φ 1 • ψ := by
  funext g
  let Q := G ⧸ (K ⊔ ζ.range)
  have he (x : Q) : x = (QuotientGroup.mk (1 : G) : Q) := by
    induction x using Quotient.inductionOn with
    | _ y =>
      apply QuotientGroup.eq.mpr
      exact (le_sup_right : ζ.range ≤ K ⊔ ζ.range) (hs _)
  rw [sphericalConvolution, finsum_eq_single _ (QuotientGroup.mk (1 : G) : Q)
    (fun x hx => (hx (he x)).elim)]
  obtain ⟨c, hc⟩ := hs (Quotient.out (QuotientGroup.mk (1 : G) : Q))
  rw [← hc, ← map_inv, hψ.2.1, ← mul_one (ζ c), hφ.2.1, map_inv, inv_inv,
    mul_mul_mul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rfl

end Central

set_option maxHeartbeats 800000 in
private theorem rank_zero_transfer {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    {G : CentralTwoCocycle (GeneralLinear 0 F) (rootsOfUnity n F)}
    {D : LocalSplitData (projection G)} (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (χt : Subgroup.center G.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hunr : ∀ z : Subgroup.center G.Extension, z.val ∈ D.lift.range → χt z = 1)
    (hχ : ∀ z, χt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = χ z) :
    HasKPSphericalTransfer G D χt χ := by
  classical
  let K := GeneralLinearGroup.integralSubgroup (Fin 0) (FML.ringOfIntegers F)
  let Z : Fˣ →* GeneralLinear 0 F := GeneralLinear.scalar
  let Kt := D.lift.range
  let Zt := (Subgroup.center G.Extension).subtype
  have hz : ∀ c g, Commute (Z c) g := fun _ _ => Subsingleton.elim _ _
  have hzt : ∀ c g, Commute (Zt c) g := fun c g => (Subgroup.mem_center_iff.mp c.property g).symm
  have hs : Function.Surjective Z := fun _ => ⟨1, Subsingleton.elim _ _⟩
  have hst : Function.Surjective Zt := fun x =>
    ⟨⟨x, G.ker_projection_le_center (show projection G x = 1 from Subsingleton.elim _ _)⟩, rfl⟩
  obtain ⟨f, hf⟩ := sphericalCosetFunction_exists K χ hz 1 1 (by
    intro _ _ _ _ c _
    rw [← hχ]
    apply hunr
    change sectionMap G (GeneralLinear.scalar (c ^ n)) ∈ Kt
    rw [Subsingleton.elim (GeneralLinear.scalar (c ^ n) : GeneralLinear 0 F) 1]
    exact Kt.one_mem)
  obtain ⟨ft, hft⟩ := sphericalCosetFunction_exists Kt χt hzt 1 1 (by
    intro p hp q hq c he
    apply hunr
    simp only [inv_one, one_mul, mul_one] at he
    rw [he] at hp
    exact (Kt.mul_mem_cancel_right hq).mp hp)
  have h1 := sphericalCosetFunction_self K χ hf
  have h1t := sphericalCosetFunction_self Kt χt hft
  have hmem := hf.isSphericalHeckeFunction K χ hz
  have hmemt := hft.isSphericalHeckeFunction Kt χt hzt
  let T : (GeneralLinear 0 F → ℂ) →ₗ[ℂ] (G.Extension → ℂ) :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : GeneralLinear 0 F => ℂ) 1).smulRight ft
  have hT (φ : GeneralLinear 0 F → ℂ) : T φ = φ 1 • ft := rfl
  have hmap (φ : GeneralLinear 0 F → ℂ) : IsSphericalHeckeFunction Kt Zt χt (T φ) :=
    (sphericalHeckeSubmodule Kt Zt χt).smul_mem (φ 1) hmemt
  have hd (a : Fin 0 → Fˣ) : diagonalUnits a = 1 := Subsingleton.elim _ _
  have hm (a : Fin 0 → Fˣ) : kpDiagonalHalfModulus F a = 1 := by simp [kpDiagonalHalfModulus]
  unfold HasKPSphericalTransfer
  dsimp only
  simp only [hd, hm, Complex.ofReal_one, show sectionMap G 1 = 1 from rfl]
  refine ⟨fun _ => ⟨f, hf⟩, fun _ => ⟨ft, hft⟩, ?_, ?_, T, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro φ hφ
    rw [central_spherical_eq hst hφ hmemt h1t]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, hft⟩)
  · intro φ hφ ψ hψ
    rw [central_convolution hst hφ hψ, central_convolution hst hψ hφ]
    calc φ 1 • ψ = φ 1 • (ψ 1 • ft) := congrArg _ (central_spherical_eq hst hψ hmemt h1t)
      _ = ψ 1 • (φ 1 • ft) := smul_comm _ _ _
      _ = ψ 1 • φ := congrArg _ (central_spherical_eq hst hφ hmemt h1t).symm
  · intro a φ ψ _ hφ hψ
    rw [hT, sphericalCosetFunction_self K χ hφ, one_smul]
    exact sphericalCosetFunction_unique Kt χt hft hψ
  · exact fun φ _ => hmap φ
  · intro φ hφ ψ hψ he
    have e := congrFun he 1
    simp only [hT, Pi.smul_apply, smul_eq_mul, h1t, mul_one] at e
    exact (central_spherical_eq hs hφ hmem h1).trans
      ((congrArg (fun z : ℂ => z • f) e).trans (central_spherical_eq hs hψ hmem h1).symm)
  · intro ψ hψ
    refine ⟨ψ 1 • f, (sphericalHeckeSubmodule K Z χ).smul_mem _ hmem, ?_⟩
    rw [hT, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    exact (central_spherical_eq hst hψ hmemt h1t).symm
  · intro φ hφ ψ hψ
    rw [central_convolution hs hφ hψ, map_smul, central_convolution hst (hmap φ) (hmap ψ)]
    simp only [hT, Pi.smul_apply, smul_eq_mul, h1t, mul_one]

set_option maxHeartbeats 800000 in
/-- Theorems 3.3 and 3.4 of Kazhdan–Patterson (1986). -/
theorem kpSphericalHeckeTransfer : KPSphericalHeckeTransferStatement := by
  intro F _ _ _ _ _ n _ hζ hn hn1 hA H hH r c hc ψ hψ G D hD ε χt χ hε hunr hχ
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbert_swap hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) :
      steinbergKPCocycle hc ψ n hn hA H 0 (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  change HasKPSphericalTransfer G D χt χ
  cases r with
  | zero => exact rank_zero_transfer hA χt χ hunr hχ
  | succ m => exact kpSphericalPositiveTransfer hD hζ hn1 hA H c hH hG ε χt χ hε hunr hχ

end Langlands.KazhdanPatterson
