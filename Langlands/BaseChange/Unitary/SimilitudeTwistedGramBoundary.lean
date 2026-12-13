import Langlands.BaseChange.Unitary.SimilitudeGramBoundary

/-! # The boundary of a geometric twisted conjugator -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B F E L : Type} [Field k] [Field K] [Field P] [Field F] [Field E] [Field L]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [Algebra k L] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] {σ : L ≃ₐ[k] L} {l : ℕ}
  {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g}

local notation "ι" => IsScalarTower.toAlgHom k F E
local notation "act[" ρ "]" => AlgHom.restrictScalars k (AlgEquiv.toAlgHom ρ)
local notation "φ" => tensorMap k L ι
local notation "T[" ρ "]" => tensorMap k L act[ρ]
local notation "ιL" => cyclicInclusion k L E
local notation "FE" => L ⊗[k] E
local notation "invAlg" => s.baseChange (FE)
local notation "under" => (invAlg).underlyingUnit
local notation "mult" => (invAlg).multiplier
local notation "emb" => gramCentralizerMap (K := K) (R := FE) e
local notation "θ" => coefficientConjugate k L E σ

theorem coefficientUnits_act_extend (ρ : E ≃ₐ[F] E) (x : ((L ⊗[k] F) ⊗[k] B)ˣ) :
    coefficientUnits T[ρ] (coefficientUnits φ x) = coefficientUnits φ x := by
  apply Units.ext
  change Algebra.TensorProduct.map T[ρ] (AlgHom.id k B)
    (Algebra.TensorProduct.map φ (AlgHom.id k B) x.val) =
    Algebra.TensorProduct.map φ (AlgHom.id k B) x.val
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, tensorMap_act_extend]
  rfl

private theorem transport_boundary {G : Type} [Group G] (f : G →* G) {W V : G}
    (hw : f W = W) (hv : f V = V) (x : G) :
    W * x * V⁻¹ / f (W * x * V⁻¹) = W * (x * (f x)⁻¹) * W⁻¹ := by
  rw [map_mul, map_mul, map_inv, hw, hv, div_eq_mul_inv, mul_inv_rev, inv_inv,
    mul_inv_rev, ← mul_assoc, inv_mul_cancel_right, mul_assoc W, mul_assoc W, mul_assoc x]

private theorem boundary_pair_iff (ρ : E ≃ₐ[F] E) (p : Ambient k K P (FE))
    (b : (CentralizerAlgebra k K P E)ˣ) :
    (emb p.1 / coefficientUnits T[ρ] (emb p.1) = coefficientUnits ιL
        (gramCentralizerMap e (b / Units.map (centralizerMap K P act[ρ]).toMonoidHom b)) ∧
      p.2 / Units.map (T[ρ]).toMonoidHom p.2 = 1) ↔
    p / ambientMap T[ρ] p = ambientMap ιL ((b, (1 : Eˣ)) / ambientMap act[ρ] (b, (1 : Eˣ))) := by
  rw [← gramCentralizerMap_naturality, ← gramCentralizerMap_naturality, ← map_div,
    (gramCentralizerMap_injective (K := K) (R := FE) e).eq_iff, Prod.ext_iff]
  refine and_congr Iff.rfl ?_
  change _ ↔ p.2 / Units.map (T[ρ]).toMonoidHom p.2 =
    Units.map (ιL).toMonoidHom (1 / Units.map (act[ρ]).toMonoidHom 1)
  rw [map_one, div_one, map_one]

variable [FiniteDimensional K P] [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  {y z : (s.baseChange (L ⊗[k] F)).similitudes}

/-- Transport by a norm conjugator identifies the boundary in the resolution
with the cocycle of a twisted conjugator of the two geometric points. -/
theorem TwistedGramWitness.hasGramBoundary_iff
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (h : IsCyclicAlgebra σ l) (w : TwistedGramWitness (R := F) (K := K) e σ l y)
    (v : TwistedGramWitness (R := F) (K := K) e σ l z) (b : (CentralizerAlgebra k K P E)ˣ) :
    HasGramBoundary σ (w.ambient / v.ambient) (w.parameter / v.parameter) (b, (1 : Eˣ)) ↔
    ∃ r : s.Points (FE), r⁻¹ * s.pointsMap φ y * s.pointsMap θ r = s.pointsMap φ z ∧
      ∀ ρ : E ≃ₐ[F] E,
        coefficientUnits φ w.conjugator * under (r * (s.pointsMap T[ρ] r)⁻¹) *
          (coefficientUnits φ w.conjugator)⁻¹ = coefficientUnits ιL
            (gramCentralizerMap e (b / Units.map (centralizerMap K P act[ρ]).toMonoidHom b)) ∧
        mult (r * (s.pointsMap T[ρ] r)⁻¹) = 1 := by
  let Q := fun (a : ((FE) ⊗[k] B)ˣ) (c : (FE)ˣ) => ∀ ρ : E ≃ₐ[F] E,
    a / coefficientUnits T[ρ] a = coefficientUnits ιL
      (gramCentralizerMap e (b / Units.map (centralizerMap K P act[ρ]).toMonoidHom b)) ∧
    c / Units.map (T[ρ]).toMonoidHom c = 1
  refine Iff.trans ?_ (Iff.trans (exists_conjugator_iff hn h (w.map ι) (v.map ι) Q).symm ?_)
  · unfold HasGramBoundary
    simp only [map_div (ambientMap (K := K) (P := P) φ), map_div (fixedUnitMap K φ)]
    refine exists_congr fun p => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact forall_congr' fun ρ => (boundary_pair_iff (e := e) ρ p b).symm
  · refine exists_congr fun r => and_congr Iff.rfl (forall_congr' fun ρ => ?_)
    have he := transport_boundary (coefficientUnits T[ρ])
      (coefficientUnits_act_extend ρ w.conjugator) (coefficientUnits_act_extend ρ v.conjugator) (under r)
    dsimp only [TwistedGramWitness.map]
    rw [he, div_eq_mul_inv]
    rfl

end Langlands.BaseChange.Unitary.SimilitudeTorus
