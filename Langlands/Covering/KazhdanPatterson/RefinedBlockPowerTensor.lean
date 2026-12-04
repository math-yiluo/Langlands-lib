import Langlands.Covering.KazhdanPatterson.RefinedRankPowerCoordinates
import Langlands.Covering.KazhdanPatterson.BlockTensorTransfer

/-! # Regrouping the block power tensor for a refinement -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "C" => B.flatten S
local notation "e" => B.flattenBlockEquiv S
local notation "κ₀" => fun k => K ((C).size k)
local notation "κᵢ" => fun i j => K ((S i).size j)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)

variable (D : ∀ s, LocalSplitData (projection (((fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))) s)))

/-- Genuine smooth representations of the rank-`s` member of the cover family. -/
abbrev KPFamilyRep (s : ℕ) :=
  letI := (D s).topology
  GenuineSmoothRep.{u, u, u} (inl ((K s).pointwiseMul (determinantTwist H c))) ε

local notation "RankRep" => KPFamilyRep K H c ε D

/-- Rank transport carries the vector space of the genuine representation
by the same equality. -/
def rankRepCarrierCongr {s t : ℕ} (h : s = t) (π : (RankRep) s) :
    letI := (D s).topology
    letI := (D t).topology
    π.obj ≃ₗ[ℂ] ((h ▸ π : (RankRep) t).obj : Type u) := by
  subst t
  exact LinearEquiv.refl ℂ _

/-- Rank transport intertwines the action of a determinant-power element with
the action of its transported element. -/
theorem rankRepCarrierCongr_action {s t : ℕ} (h : s = t) (ρ : (RankRep) s)
    (x : determinantPowerPreimage ((G) s) n) (w : letI := (D s).topology; ρ.obj) :
    letI := (D s).topology
    letI := (D t).topology
    rankRepCarrierCongr K H c ε D h ρ (ρ.obj.representation x.val w) =
      (h ▸ ρ : (RankRep) t).obj.representation (rankPowerCongr K n H c h x).val
        (rankRepCarrierCongr K H c ε D h ρ w) := by
  subst t
  rfl

variable (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

/-- Read the flattened family of representations in the inner rank coordinates. -/
def nestedRankRep (i : Fin B.length) (j : Fin (S i).length) : (RankRep) ((S i).size j) :=
  B.flatten_size_flattenBlockEquiv S ⟨i, j⟩ ▸ α (e ⟨i, j⟩)

variable
  (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c) (((fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))) r)
    (MonoidHom.id _) (((B.flatten S)).leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (((fun i j => K ((S i).size j))) i) H c)
    (((fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))) (B.size i)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (hC : 0 < ((B.flatten S)).length) (hS : ∀ i, 0 < (S i).length)

local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "E₀" => coveredLeviBlockPowerTensor C n ((G) r) hn (D r) ε
  κ₀ H c m₀ hA (fun k => D ((C).size k)) hC α
local notation "Eᵢ" => fun i => coveredLeviBlockPowerTensor (S i) n ((G) (B.size i)) hn
  (D (B.size i)) ε ((κᵢ) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (αᵢ i)

/-- Underlying linear comparison of the flat and nested power tensors. -/
def refinedBlockPowerTensorEquiv :
    letI := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    (E₀).obj ≃ₗ[ℂ] PiTensorProduct ℂ (fun i => ((Eᵢ) i).obj) := by
  letI : TopologicalSpace ((G) r).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  letI : ∀ k, TopologicalSpace ((G) ((C).size k)).Extension := fun k => (D ((C).size k)).topology
  let q := FiniteTensor.regroupLinearEquiv ℂ (fun k => (α k).obj) e
  exact q.trans (PiTensorProduct.congr (fun i => PiTensorProduct.congr fun j =>
    rankRepCarrierCongr K H c ε D (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩) (α (e ⟨i, j⟩))))

set_option maxHeartbeats 3000000 in
/-- On each factor a projected fine block acts through its transported
rank. The comparison therefore intertwines the flat and nested actions
on the full tuple of determinant-power elements. -/
theorem refinedBlockPowerTensorEquiv_apply_action
    (y : ∀ k, powerFactorPreimage C n κ₀ H c k) :
    letI := (D r).topology
    letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
    let p₀ := (localAmbientPowerPresentation C n κ₀ H c ((G) r) m₀ hA hC).projection
    let y' := refinedRankPowerTuple B S K n H c y
    let pᵢ i := (localAmbientPowerPresentation (S i) n ((κᵢ) i) H c ((G) (B.size i))
      (mᵢ i) hA (hS i)).projection
    ∀ v : (E₀).obj,
      refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
          ((E₀).obj.representation (coveredLeviPowerEquiv C n ((G) r) (p₀ y)) v) =
        FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation)
          (fun i => coveredLeviPowerEquiv (S i) n ((G) (B.size i)) (pᵢ i (y' i)))
          (refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS v) := by
  let : TopologicalSpace ((G) r).Extension := (D r).topology
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let : ∀ k, TopologicalSpace ((G) ((C).size k)).Extension := fun k => (D ((C).size k)).topology
  let p₀ := (localAmbientPowerPresentation C n κ₀ H c ((G) r) m₀ hA hC).projection
  let y' := refinedRankPowerTuple B S K n H c y
  let pᵢ i := (localAmbientPowerPresentation (S i) n ((κᵢ) i) H c ((G) (B.size i))
    (mᵢ i) hA (hS i)).projection
  let φ := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  let l i j := rankRepCarrierCongr K H c ε D (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩) (α (e ⟨i, j⟩))
  have hp (v : ∀ k, (α k).obj) :
      φ (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (fun j => l i j (v (e ⟨i, j⟩)))) := by
    change (PiTensorProduct.congr fun i => PiTensorProduct.congr fun j => l i j)
      (FiniteTensor.regroupLinearEquiv ℂ (fun k => (α k).obj) e (PiTensorProduct.tprod ℂ v)) = _
    rw [FiniteTensor.regroupLinearEquiv_tprod, PiTensorProduct.congr_tprod]
    congr 1
    funext i
    rw [PiTensorProduct.congr_tprod]
  have h0 := coveredLeviBlockPowerTensor_apply C n ((G) r) hn (D r) ε κ₀ H c m₀ hA
    (fun k => D ((C).size k)) hC α y
  have hi (i : Fin B.length) := coveredLeviBlockPowerTensor_apply (S i) n ((G) (B.size i)) hn
    (D (B.size i)) ε ((κᵢ) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (αᵢ i) (y' i)
  have hmain : φ.toLinearMap ∘ₗ
        FiniteTensor.external (fun k => (α k).obj.representation) (fun k => (y k).val) =
      FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation)
          (fun i => coveredLeviPowerEquiv (S i) n ((G) (B.size i)) (pᵢ i (y' i))) ∘ₗ
        φ.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    exact (congrArg φ (FiniteTensor.external_tprod _ _ v)).trans ((hp _).trans
      ((congrArg (PiTensorProduct.tprod ℂ) (funext fun i => congrArg (PiTensorProduct.tprod ℂ)
        (funext fun j => rankRepCarrierCongr_action K H c ε D
          (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩) (α (e ⟨i, j⟩)) (y (e ⟨i, j⟩))
          (v (e ⟨i, j⟩))))).trans
      ((congrArg (PiTensorProduct.tprod ℂ (s := fun i => (((Eᵢ) i).obj : Type u))) (funext fun i =>
        (FiniteTensor.external_tprod _ _ _).symm.trans
          (LinearMap.congr_fun (hi i) _).symm)).trans
      ((FiniteTensor.external_tprod (fun i => ((Eᵢ) i).obj.representation)
          (fun i => coveredLeviPowerEquiv (S i) n ((G) (B.size i)) (pᵢ i (y' i))) _).symm.trans
        (congrArg (FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation)
          (fun i => coveredLeviPowerEquiv (S i) n ((G) (B.size i)) (pᵢ i (y' i))))
          (hp v).symm)))))
  intro _ _ _ v
  have h1 := congrArg φ (LinearMap.congr_fun h0 v)
  have h2 := LinearMap.congr_fun hmain v
  have h3 := h1.trans h2
  exact h3

end Langlands.KazhdanPatterson
