import Langlands.Covering.KazhdanPatterson.KPUniformLeviReversal
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics

/-! # Reversing uniform metaplectic tensor products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Aubert.General (conjugationEquiv conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

private theorem revTensor_symm_apply_action
    {l : ℕ} {H : Type*} [Group H] {V : Fin l → Type uV}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ H (V i)) (x : Fin l → H)
    (w : PiTensorProduct ℂ (fun i : Fin l => V i.rev)) :
    let R := (FiniteTensor.reindexEquiv Fin.revPerm ρ).toLinearEquiv
    R.symm (FiniteTensor.external (fun i : Fin l => ρ i.rev) x w) =
      FiniteTensor.external ρ (fun i : Fin l => x i.rev) (R.symm w) := by
  let R : PiTensorProduct ℂ V ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin l => V i.rev) :=
    (FiniteTensor.reindexEquiv Fin.revPerm ρ).toLinearEquiv
  let e := FiniteTensor.reindexGroup (fun _ : Fin l => H) Fin.revPerm
  have hx : e.symm x = fun i => x i.rev := by
    funext i
    have h := FiniteTensor.reindexGroup_symm_apply_image (fun _ : Fin l => H) Fin.revPerm x i.rev
    change e.symm x i.rev.rev = x i.rev at h
    rwa [Fin.rev_rev] at h
  change R.symm (FiniteTensor.external (fun i : Fin l => ρ i.rev) x w) =
    FiniteTensor.external ρ (fun i : Fin l => x i.rev) (R.symm w)
  apply R.injective
  rw [R.apply_symm_apply]
  have h := FiniteTensor.reindexEquiv_apply_action Fin.revPerm ρ x (R.symm w)
  change R (FiniteTensor.external ρ (e.symm x) (R.symm w)) =
    FiniteTensor.external (fun i : Fin l => ρ i.rev) x (R (R.symm w)) at h
  rw [hx, R.apply_symm_apply] at h
  exact h.symm

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {l r : ℕ} (hr : 0 < r)

local notation "B" => BlockShape.uniform l r hr

variable (σ : CentralTwoCocycle (GeneralLinear (l * r) F) A)
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)

private theorem uniformReverseConjugation_of_center {g : σ.Extension}
    (hg : projection σ g = (B).reverseMatrix F) (z : leviPreimage B σ)
    (hz : z.val ∈ Subgroup.center σ.Extension) :
    letI := D.topology
    letI := D.isTopologicalGroup
    conjugationEquiv g (uniform_reverseLift_leviMembership hr σ hg) z = z := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  apply Subtype.ext
  change g⁻¹ * z.val * g = z.val
  rw [Subgroup.mem_center_iff.mp hz g⁻¹, mul_assoc, inv_mul_cancel, mul_one]

/-- The reversal conjugate of a genuine representation of a uniform covered Levi,
with the same scalar action on the central coefficients. -/
def uniformReverseTensorTransport {g : σ.Extension}
    (hg : projection σ g = (B).reverseMatrix F) :
    letI := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε →
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro τ
  let h := uniform_reverseLift_leviMembership hr σ hg
  refine ⟨(conjugationFunctor g h).obj τ.obj, ?_⟩
  change ∀ a (v : τ.obj), τ.obj.representation
    (conjugationEquiv g h (leviPreimageCoefficientInclusion B σ a)) v = (ε.val a : ℂ) • v
  intro a v
  rw [uniformReverseConjugation_of_center hr σ D hg _ (σ.inl_mem_center a)]
  exact τ.property a v

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reversal conjugate of a metaplectic tensor in a uniform shape is a
metaplectic tensor of the reversed factors with the same ambient central character. -/
theorem isGenuineMetaplecticTensorProduct_uniformReverse
    {g : σ.Extension} (hg : projection σ g = (B).reverseMatrix F)
    (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1) (hl : 0 < l)
    (κ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (D₀ : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun _ => κ) H c) σ
      (MonoidHom.id A) ((B).leviEmbedding F))
    (π : ∀ i : Fin (B).length,
      letI := D₀.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (κ.pointwiseMul (determinantTwist H c))) ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (τ : letI := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε)
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl π ω τ) :
    IsGenuineMetaplecticTensorProduct B e σ he D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl (fun i => π i.rev) ω (uniformReverseTensorTransport hr σ D ε hg τ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : TopologicalSpace (κ.pointwiseMul (determinantTwist H c)).Extension := D₀.topology
  let : ∀ j : Fin (B).length, TopologicalSpace (powerFactorPreimage B e (fun _ => κ) H c j) :=
    fun j => powerFactorPreimageTopology B e (fun _ => κ) H c j D₀
  let h := uniform_reverseLift_leviMembership hr σ hg
  let τ' := uniformReverseTensorTransport hr σ D ε hg τ
  obtain ⟨hirr, hω, f, u, hu⟩ := hτ
  refine ⟨(isIrreducible_conjugationFunctor_obj_iff g h τ.obj).mpr hirr, ?_, ?_⟩
  · change ∀ (z : Subgroup.center σ.Extension) (v : τ.obj),
      τ.obj.representation (conjugationEquiv g h ⟨z.val, center_le_leviPreimage B σ z.property⟩) v =
        (ω z : ℂ) • v
    intro z v
    rw [uniformReverseConjugation_of_center hr σ D hg _ z.property]
    exact hω z v
  · let V := fun i => (blockPowerRestriction B e ε (fun _ => κ) H c (fun _ => D₀) i).obj (π i)
    let V' := fun i : Fin (B).length => V i.rev
    let T := (coveredLeviPowerTensor B e σ he D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl V).obj
    let T' := (coveredLeviPowerTensor B e σ he D ε (fun _ => κ) H c m hexp
      (fun _ => D₀) hl V').obj
    let p := localAmbientPowerPresentation B e (fun _ => κ) H c σ m hexp hl
    let Y (x : ∀ i, powerFactorPreimage B e (fun _ => κ) H c i) :=
      coveredLeviPowerEquiv B e σ (p.projection x)
    have hY : Function.Surjective Y := (coveredLeviPowerEquiv B e σ).surjective.comp p.surjective
    let reindex := FiniteTensor.reindexEquiv Fin.revPerm (fun i => (V i).obj.representation)
    let R : PiTensorProduct ℂ (fun i => (V i).obj) ≃ₗ[ℂ]
        PiTensorProduct ℂ (fun i => (V' i).obj) := reindex.toLinearEquiv
    have hback (x : ∀ i, powerFactorPreimage B e (fun _ => κ) H c i) :
        conjugationEquiv g h (Y x).val = (Y (fun i => x i.rev)).val := by
      apply Subtype.ext
      change g⁻¹ * (Y x).val.val * g = (Y (fun i => x i.rev)).val.val
      have hrev := uniform_reverseLift_powerProjection hr σ κ H c m e he hexp hl hg
        (fun i => x i.rev)
      change g * (Y (fun i => x i.rev)).val.val * g⁻¹ =
        (Y (fun i => x i.rev.rev)).val.val at hrev
      rw [show (fun i => x i.rev.rev) = x from funext (fun i => by rw [Fin.rev_rev])] at hrev
      rw [← hrev]
      group
    have hR (x : ∀ i, powerFactorPreimage B e (fun _ => κ) H c i) (w : T') :
        R.symm (T'.representation (Y x) w) =
          T.representation (Y (fun i => x i.rev)) (R.symm w) := by
      change R.symm ((coveredLeviPowerTensor B e σ he D ε (fun _ => κ) H c m hexp
          (fun _ => D₀) hl V').obj.representation (Y x) w) =
        (coveredLeviPowerTensor B e σ he D ε (fun _ => κ) H c m hexp
          (fun _ => D₀) hl V).obj.representation (Y (fun i => x i.rev)) (R.symm w)
      rw [coveredLeviPowerTensor_projection, coveredLeviPowerTensor_projection]
      let S : Subgroup (κ.pointwiseMul (determinantTwist H c)).Extension :=
        (determinantPowerSubgroup e r F).comap (projection _)
      exact revTensor_symm_apply_action (H := S) (fun i => (V i).obj.representation) x w
    let F' : T'.representation.IntertwiningMap
        ((coveredLeviPowerRestriction B e σ D ε).obj τ').obj.representation :=
      { toLinearMap := (SmoothRep.hom f).toLinearMap.comp R.symm.toLinearMap
        isIntertwining' := fun y => by
          apply LinearMap.ext
          intro w
          obtain ⟨x, rfl⟩ := hY y
          change SmoothRep.hom f (R.symm (T'.representation (Y x) w)) =
            τ.obj.representation (conjugationEquiv g h (Y x).val)
              (SmoothRep.hom f (R.symm w))
          rw [hback, hR]
          exact (SmoothRep.hom f).isIntertwining _ _ (Y (fun i => x i.rev)) (R.symm w) }
    refine ⟨SmoothRep.ofHom F', R u, ?_⟩
    change SmoothRep.hom f (R.symm (R u)) ≠ 0
    rwa [R.symm_apply_apply]

end Langlands.KazhdanPatterson
