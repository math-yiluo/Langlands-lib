import Langlands.LocalField.UnramifiedMap
import Langlands.LocalField.SmallCopy

/-! # Towers and changes of coordinates for unramified field maps -/

set_option autoImplicit false
noncomputable section

open ValuativeRel Topology
open scoped TensorProduct
universe u v w

namespace Langlands.LocalField.UnramifiedMap

open ClassFieldTheory.Local

variable {K : Type u} {L : Type v} {M : Type w}
  [Field K] [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [Field L] [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
  [Field M] [TopologicalSpace M] [ValuativeRel M] [IsNonarchimedeanLocalField M]

/-- The embedding between copies of the original fields. -/
def transport (f : UnramifiedMap K L) (X : Copy.{u,w} K) (Y : Copy.{v,w} L) :
    UnramifiedMap X.K Y.K where
  hom := Y.equiv.symm.toRingHom.comp (f.hom.comp X.equiv.toRingHom)
  valuation_eq x := by
    change discreteLocalValuation Y.K (Y.equiv.symm (f.hom (X.equiv x))) = _
    have h (z : Y.K) : discreteLocalValuation L (Y.equiv z) = discreteLocalValuation Y.K z := Y.valuation_eq z
    rw [← h, RingEquiv.apply_symm_apply, f.valuation_eq]
    exact X.valuation_eq x

/-- In a triangle of local fields, a continuous upper map is unramified when both
maps out of the ground field preserve normalized valuations. -/
def ofTriangle (f : UnramifiedMap K L) (h : UnramifiedMap K M) (g : L →+* M)
    (hg : Continuous g) (ht : ∀ x, g (f.hom x) = h.hom x) : UnramifiedMap L M where
  hom := g
  valuation_eq y := by
    let _ := g.toAlgebra
    have hv := valuativeExtension_of_continuous (F := L) (E := M) hg
    have he (a b : L) : discreteLocalValuation M (g a) ≤ discreteLocalValuation M (g b) ↔
        discreteLocalValuation L a ≤ discreteLocalValuation L b := by
      rw [← (discreteLocalValuation M).vle_iff_le, ← (discreteLocalValuation L).vle_iff_le]
      exact hv.vle_iff_vle a b
    obtain ⟨x,hx⟩ := discreteLocalValuation_surjective K (discreteLocalValuation L y)
    have hy := (f.valuation_eq x).trans hx
    exact (le_antisymm ((he y (f.hom x)).mpr hy.ge) ((he (f.hom x) y).mpr hy.le)).trans
      (by rw [ht, h.valuation_eq, hx])

variable (f : UnramifiedMap K L) (g : UnramifiedMap L M)

theorem integer_tower : letI := f.integerMap.toAlgebra
    letI := g.integerMap.toAlgebra
    letI := (g.comp f).integerMap.toAlgebra
    IsScalarTower 𝒪[K] 𝒪[L] 𝒪[M] := by
  let _ := f.integerMap.toAlgebra
  let _ := g.integerMap.toAlgebra
  let _ := (g.comp f).integerMap.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The generic comparison fixes the upper integer coefficients. -/
def genericAlgEquiv : letI := f.integerMap.toAlgebra
    𝒪[L] ⊗[𝒪[K]] K ≃ₐ[𝒪[L]] L := by
  let _ := f.integerMap.toAlgebra
  refine { f.genericEquiv with commutes' := ?_ }
  intro x
  change f.genericEquiv (x ⊗ₜ[𝒪[K]] (1 : K)) = (x : L)
  rw [genericEquiv_tmul, map_one, one_mul]

/-- The iterated algebra of matrix entries is the original upper field. -/
def towerEquiv : letI := f.integerMap.toAlgebra
    letI := g.integerMap.toAlgebra
    (𝒪[L] ⊗[𝒪[K]] K) ⊗[𝒪[L]] 𝒪[M] ≃+* M := by
  let _ := f.integerMap.toAlgebra
  let _ := g.integerMap.toAlgebra
  exact (Algebra.TensorProduct.congr f.genericAlgEquiv (AlgEquiv.refl (R := 𝒪[L]) (A₁ := 𝒪[M]))).toRingEquiv.trans
    ((Algebra.TensorProduct.comm 𝒪[L] L 𝒪[M]).toRingEquiv.trans g.genericEquiv)

@[simp] theorem towerEquiv_tmul : letI := f.integerMap.toAlgebra
    letI := g.integerMap.toAlgebra
    ∀ (x : 𝒪[L] ⊗[𝒪[K]] K) (y : 𝒪[M]),
      f.towerEquiv g (x ⊗ₜ[𝒪[L]] y) = g.hom (f.genericEquiv x) * (y : M) := by
  let _ := f.integerMap.toAlgebra
  let _ := g.integerMap.toAlgebra
  intro x y
  exact g.genericEquiv_tmul y (f.genericEquiv x)

end Langlands.LocalField.UnramifiedMap
