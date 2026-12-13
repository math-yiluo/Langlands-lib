import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalUnitarization
import Langlands.Covering.KazhdanPatterson.KPRankOneSquareIntegrability

/-! # Square-integrability via compact support on the determinant-order kernel -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open Multiplicative (ofAdd toAdd)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u v

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0)
include hn in
private theorem finiteIndex_orderKernel_center (hr : 0 < r) :
    ((kpDeterminantOrder σ).ker ⊔ Subgroup.center σ.Extension).FiniteIndex := by
  let m := r * n
  have hn' : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  let : NeZero m := ⟨Nat.mul_ne_zero hr.ne' hn'⟩
  let q := kpDeterminantOrder σ
  obtain ⟨z, hz⟩ := exists_center_kpDeterminantOrder_eq σ
  let φ := (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp q
  apply Subgroup.finiteIndex_of_le (H := φ.ker)
  intro x hx
  have hxzero : ((q x).toAdd : ZMod m) = 0 := congrArg toAdd (MonoidHom.mem_ker.mp hx)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxzero
  have hzq : q z = ofAdd (r * n : ℤ) := hz
  have hy : x * (z : σ.Extension) ^ (-k) ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    apply toAdd.injective
    change (q (x * (z : σ.Extension) ^ (-k))).toAdd = 0
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hk, hzq, zsmul_eq_mul]
    change ((r : ℤ) * (n : ℤ)) * k + (-k) * ((r : ℤ) * (n : ℤ)) = 0
    ring
  have hz' := Subgroup.zpow_mem (Subgroup.center σ.Extension) z.property k
  have h := Subgroup.mul_mem_sup hy hz'
  rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h

end

/-- Quasicuspidality gives essential square-integrability for every Haar measure. -/
theorem kpQuasicuspidalSquareIntegrability : KPQuasicuspidalSquareIntegrabilityStatement.{u,v} := by
  intro F _ _ _ _ r hr n _ hn σ D
  let := D.topology
  let := D.isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : T2Space σ.Extension := D.t2Space
  have : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    simpa only [Set.centralizer_univ, Subgroup.coe_center] using
      (Set.isClosed_centralizer (Set.univ : Set σ.Extension))
  change ∀ L : SmoothRep.{0,u,v} ℂ σ.Extension, L.IsIrreducible →
    IsKPQuasicuspidal σ D hn L.representation →
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.IsEssentiallySquareIntegrableModuloCenter μ
  intro L hL hQ μ _
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover σ D L hL
  let : Representation.IsIrreducible L.representation := hL
  let : Nontrivial L :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) L.representation.asModule
  have hopen := SmoothRep.HasCentralCharacter.isOpen_ker L (ω := χ) hχ
  obtain ⟨s, ⟨c⟩⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter σ D hr hn
    L.representation χ hopen hχ
  let ν := kpRealPowerCharacter (projection σ) s
  have hν := isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection s
  let W := L.twist ν hν
  let H := (kpDeterminantOrder σ).ker
  let : (H ⊔ Subgroup.center σ.Extension).FiniteIndex := finiteIndex_orderKernel_center σ hn hr
  have he : W.representation.comp H.subtype = L.representation.comp H.subtype := by
    ext x v
    change (kpRealPowerCharacter (projection σ) s x.val : ℂ) • L.representation x.val v =
      L.representation x.val v
    let a := determinant (projection σ x.val)
    have hx : (LocalFieldData.ofInstances F).ord a = 0 := x.property
    have ho : FML.ord F (a : F) = ((0 : ℤ) : WithTop ℤ) := by
      rw [← hx]
      exact FML.ord_of_ne_zero F a.ne_zero
    rw [coe_kpRealPowerCharacter, LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho]
    simp
  refine ⟨ν, hν, c, fun ℓ x => ?_⟩
  have hℓH : IsSmoothVector (Representation.dual (L.representation.comp H.subtype)) ℓ.val := by
    rw [← he, dual_comp_monoidHom]
    exact isSmoothVector_comp H.subtype continuous_subtype_val ℓ.property
  have hH (v : W) : HasCompactSupport (matrixCoefficient (W.representation.comp H.subtype) ℓ.val v) := by
    rw [he]
    exact hasCompactSmoothDualCoefficients_kpDeterminantOrder_ker σ D hn hr L hQ v ℓ.val hℓH
  exact (c.continuous_coefficientNorm ℓ.val x (W.isSmooth x)).memLp_of_hasCompactSupport
    (c.hasCompactSupport_coefficientNorm_of_finiteIndex H ℓ.val hH x)

end Langlands.KazhdanPatterson
