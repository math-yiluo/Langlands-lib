import Langlands.BaseChange.Unitary.SimilitudeAmbientGaloisDescent
import Langlands.BaseChange.Unitary.SimilitudeCyclicBoundary
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramLocalization

/-! # The relative Gram coordinate over a Galois extension -/

noncomputable section

open Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P F E L : Type} [Field k] [Field K] [Field P] [Field F] [Field E] [Field L]
  [Algebra k K] [Algebra K P] [Algebra k L] [FiniteDimensional K P]
  [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  {σ : L ≃ₐ[k] L} {l : ℕ}

local notation "ι" => IsScalarTower.toAlgHom k F E
local notation "act[" ρ "]" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom ρ)
local notation "φ" => tensorMap k L ι
local notation "ιL[" R "]" => cyclicInclusion k L R
local notation "τ[" R "]" => coefficientConjugate k L R σ
local notation "q[" R "]" => resolution k K P (L ⊗[k] R)

/-- The basis change over `L ⊗ E` compares the two cyclic lifts, realizes
 their Gram ratio and has the prescribed boundary over `F`. -/
def HasGramBoundary (σ : L ≃ₐ[k] L) (x : Ambient k K P (L ⊗[k] F))
    (d : (FixedAlgebra k K (L ⊗[k] F))ˣ) (b : Ambient k K P E) : Prop :=
  ∃ z : Ambient k K P (L ⊗[k] E), z / ambientMap (coefficientConjugate k L E σ) z = ambientMap φ x ∧
    q[E] z = fixedUnitMap K φ d ∧ ∀ ρ : E ≃ₐ[F] E,
      z / ambientMap (tensorMap k L act[ρ]) z = ambientMap ιL[E] (b / ambientMap act[ρ] b)

private theorem act_extend (ρ : E ≃ₐ[F] E) : (act[ρ]).comp ι = ι := by
  ext a
  exact ρ.commutes a

theorem tensorMap_act_extend (L : Type) [Field L] [Algebra k L] (ρ : E ≃ₐ[F] E) :
    (tensorMap k L act[ρ]).comp (tensorMap k L ι) = tensorMap k L ι := by
  unfold tensorMap
  rw [← Algebra.TensorProduct.map_comp, act_extend]
  rfl

variable [Algebra k P] [IsScalarTower k K P] [FiniteDimensional k P] [IsGalois F E]

theorem hasGramBoundary_iff (hs : ResolutionDescent k K P L E σ l)
    {x : Ambient k K P (L ⊗[k] F)} {d : (FixedAlgebra k K (L ⊗[k] F))ˣ}
    {a u : (FixedAlgebra k K F)ˣ} {b : Ambient k K P E}
    (h : ∃ w, w / ambientMap τ[F] w = x ∧ q[F] w * fixedUnitMap K ιL[F] a = d)
    (hb : resolution k K P E b = fixedUnitMap K ι u) :
    HasGramBoundary σ x d b ↔ (QuotientGroup.mk a : NormQuotient k K P F) = QuotientGroup.mk u := by
  obtain ⟨w, hw, hd⟩ := h
  refine cyclicBoundary_iff (r := resolution k K P F) (q := q[E]) (w := ambientMap φ w)
    (A₀ := Ambient k K P F) (A := Ambient k K P E) (B := Ambient k K P (L ⊗[k] E))
    (C₀ := (FixedAlgebra k K F)ˣ) (C := (FixedAlgebra k K E)ˣ)
    (D := (FixedAlgebra k K (L ⊗[k] E))ˣ) (Γ := E ≃ₐ[F] E)
    (x := ambientMap φ x) (d := fixedUnitMap K φ d) (a := a) (u := u)
    (i := ambientMap ιL[E]) (s := ambientMap τ[E])
    (α := ambientMap (K := K) (P := P) ι) (β := fixedUnitMap K ι)
    (j := fixedUnitMap K ιL[E]) (S := fun ρ : E ≃ₐ[F] E => ambientMap act[ρ])
    (T := fun ρ : E ≃ₐ[F] E => ambientMap (tensorMap k L act[ρ]))
    (b := b) hs.1 (hs.2.injective.comp (Units.map_injective (fixedMap_field_injective K ι)))
    ?_ ?_ (descendAmbient (F := F)) ?_ ?_ ?_ ?_ ?_
  · intro t
    rw [resolution_map, resolution_map]
  · intro ρ t
    rw [ambientMap_comp_apply, act_extend]
  · intro ρ t
    rw [ambientMap_comp_apply, ambientMap_comp_apply, tensorMap_cyclicInclusion]
  · rw [← ambientMap_tensorMap_comm, ← map_div, hw]
  · rw [← fixedUnitMap_cyclicInclusion, ← hd, map_mul]
    exact congrArg (· * _) (resolution_map φ w)
  · intro ρ
    rw [ambientMap_comp_apply, tensorMap_act_extend]
  · rw [resolution_map, hb]

end Langlands.BaseChange.Unitary.SimilitudeTorus
