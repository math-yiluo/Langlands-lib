import Langlands.Endoscopy.TwistedAubert.CellGeometry
import Langlands.Endoscopy.TwistedAubert.CellInduction
import Langlands.Endoscopy.TwistedAubert.CuspidalOpenCell
import Langlands.Representation.Induction.OppositeProductReversalProof

/-! # Reversed tensor coefficients in the Jacquet module -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CellMap
open GeneralLinear GenericIntertwining GenericIntertwining.BlockModels
open Aubert Aubert.ActualCutComplex
universe u v w

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {n k : ℕ}

lemma ev_action {D : F.TopologicalData} (W : CuspidalWord.{u,v} D n k) : letI := D.topology
    ∀ g y, W.ev (W.induced.representation g y) =
      Induction.eval (W.shape.parabolic F.Carrier) (covariance D W.shape W.tensor) y g := by
  let := D.topology
  intro g y
  change Induction.eval _ (covariance D W.shape W.tensor) y (1 * g) = _
  rw [one_mul]

lemma reverse_action {D : F.TopologicalData} (W : CuspidalWord.{u,v} D n k) : letI := D.topology
    ∀ (m : W.shape.Levi F.Carrier) t,
      W.reverseTensor.symm (W.reverse.tensor.representation (fun i => m i.rev) t) =
        W.tensor.representation m (W.reverseTensor.symm t) := by
  let := D.topology
  intro m t
  let e := FiniteTensor.reindexGroup (fun i => GeneralLinear (W.shape.size i) F.Carrier) Fin.revPerm
  have h (g : W.reverse.shape.Levi F.Carrier) (x : W.tensor) :
      W.reverseTensor (W.tensor.representation (e.symm g) x) =
        W.reverse.tensor.representation g (W.reverseTensor x) :=
    FiniteTensor.reindexEquiv_apply_action Fin.revPerm (fun i => (W.blocks i).representation) g x
  have he := h (e m) (W.reverseTensor.symm t)
  rw [MulEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at he
  exact W.reverseTensor.symm_apply_eq.mpr he.symm

lemma translate_invariant {V : Type v} [AddCommGroup V] [Module ℂ V]
    (B C : BlockShape n) (hBC : B.reverse = C)
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (x : B.oppositeUnipotentSubgroup F.Carrier) (y : V) :
    C.jacquetMk ρ (ρ (long F B) (ρ x y)) = C.jacquetMk ρ (ρ (long F B) y) := by
  let w := long F B
  have hx : w * x * w⁻¹ ∈ C.unipotentSubgroup F.Carrier := hBC ▸ (long_lower F B x).mp x.2
  have e : ρ (w * x * w⁻¹) (ρ w y) = ρ w (ρ x y) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
  apply (C.jacquetModuleEquiv ρ).injective
  rw [← e]
  exact Jacquet.mk_apply_subgroup ρ _ ⟨_, hx⟩ (ρ w y)

lemma translate_levi {V : Type v} [AddCommGroup V] [Module ℂ V]
    (B : BlockShape n) (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (a : B.Levi F.Carrier) (z : V) :
    ρ (long F B) (ρ (B.leviEmbedding F.Carrier a) z) =
      ρ (B.reverse.leviEmbedding F.Carrier (fun i => a i.rev)) (ρ (long F B) z) := by
  rw [← long_levi F B a, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, inv_mul_cancel_right]

variable {K : Type w} [Field K] [Algebra K F.Carrier]
    (σ : F.Carrier ≃ₐ[K] F.Carrier) (hσ : σ * σ = 1)

set_option maxHeartbeats 1800000 in
/-- The same lift represents a value and, after applying the corresponding
operator, its transforms under the pinned twist and normalized Levi action. -/
theorem coefficient (W : CuspidalWord.{u,v} F.canonicalTopologicalData n k)
    (hB : W.shape.reverse = W.shape) :
    let D := F.canonicalTopologicalData
    letI := D.topology
    let ρ := W.induced.representation
    let C := shape W.shape.cuts
    let R := W.reverseTensor
    ∀ (_hc : Continuous σ) (S : W.induced ≃ₗ[ℂ] W.induced) (A : W.tensor ≃ₗ[ℂ] W.tensor),
      (∀ g v, S (ρ g v) = ρ (glTwist σ n hσ g) (S v)) →
      (∀ f, W.ev (S f) = A (W.ev f)) →
      ∃ i : W.reverse.tensor →ₗ[ℂ] C.JacquetModule ρ,
        (∀ t, ∃ y, i t = C.jacquetMk ρ y ∧ i (R (A (R.symm t))) = C.jacquetMk ρ (S y) ∧
          ∀ m : W.reverse.shape.Levi F.Carrier,
            (D.leviHalfModulus W.reverse.shape m : ℂ) • i (W.reverse.tensor.representation m t) =
              C.jacquetMk ρ (ρ (W.reverse.shape.leviEmbedding F.Carrier m) y)) ∧
        ∀ y, W.OpenSupport y → ∃ t, i t = C.jacquetMk ρ y := by
  intro D ρ C R hc S A hs hev
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.generalLinearTopologicalGroup n
  let B := W.shape
  let w := long F B
  have hBC : B.reverse = C := hB.trans ((BlockShape.cutEquiv n).symm_apply_apply B).symm
  let q := (C.jacquetMk ρ).comp (ρ w)
  have he (f : W.induced) (x : GeneralLinear n F.Carrier) := hev (ρ x f)
  have hs' (f : W.induced) (x : GeneralLinear n F.Carrier) :
      Induction.eval _ (covariance D B W.tensor) (S f) (glTwist σ n hσ x) =
        A (Induction.eval _ (covariance D B W.tensor) f x) := by
    rw [← ev_action W, ← ev_action W, ← hs x, he]
  obtain ⟨L, hL, hr⟩ := blockRepresentatives D B W.tensor (glTwistContinuous σ n hσ hc)
    (glTwist_glTwist σ n hσ) (stable_upper F B σ hσ hB) (stable_lower F B σ hσ hB)
    S A hs' q (translate_invariant B C hBC ρ)
  refine ⟨L.comp R.symm.toLinearMap, ?_, ?_⟩
  · intro t
    obtain ⟨z, hz, hz', hm⟩ := hL (R.symm t)
    refine ⟨ρ w z, hz, ?_, ?_⟩
    · change L (R.symm (R _)) = _
      rw [LinearEquiv.symm_apply_apply]
      have e := hs w z
      rw [show glTwist σ n hσ w = w from fixed_long F B σ hσ hB] at e
      exact hz'.trans (congrArg (C.jacquetMk ρ) e.symm)
    · intro m
      obtain ⟨a, rfl⟩ := (FiniteTensor.reindexGroup
        (fun i => GeneralLinear (B.size i) F.Carrier) Fin.revPerm).surjective m
      change (D.leviHalfModulus B.reverse (fun i => a i.rev) : ℂ) •
        L (W.reverseTensor.symm (W.reverse.tensor.representation (fun i => a i.rev) t)) =
        C.jacquetMk ρ (ρ (B.reverse.leviEmbedding F.Carrier (fun i => a i.rev)) (ρ w z))
      rw [D.leviHalfModulus_reverse B a, reverse_action W a, hm a, smul_smul,
        Units.inv_mul, one_smul]
      exact congrArg (C.jacquetMk ρ) (translate_levi B ρ a z)
  · intro y hy
    obtain ⟨t, ht⟩ := hr (ρ w⁻¹ y) (fun g hg => open_product F B hB g (hy _ hg))
    refine ⟨R t, ?_⟩
    change L (R.symm (R t)) = _
    rw [LinearEquiv.symm_apply_apply, ht]
    change C.jacquetMk ρ (ρ w (ρ w⁻¹ y)) = _
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

end Langlands.Endoscopy.TwistedAubert.CellMap
