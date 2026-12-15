import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountPieces
/-! # Testing exterior counts on just one block -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open UniversalEnvelopingAlgebra
open scoped TensorProduct
open private traceTwist from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalTensorAction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
  (p q : Fin B.length) (u : TranslationFrame N) (d m : ℕ)
  (i : Fin B.length)
local notation "F" => u.pair d m
local notation "G" => realDiagonalTensorAction π s F p q
local notation "V" => (Block.KFinite (π p) ⊗[ℂ] Block.KFinite (π q))
local instance transferGroup : AddCommGroup (V ⊗[ℂ] (F).Space) := tensorGroup π F p q

/-- Lie inclusion into the ambient group from a single diagonal block. -/
def realDiagonalAmbientDirection (B : BlockShape N) (i : Fin B.length) :
    (glReal (B.size i)).complexLieAlgebra →ₗ⁅ℂ⁆ (glReal N).complexLieAlgebra :=
  (realOrdinaryLieProduct N).symm.toLieHom.comp
    ((blockMatrixInclusion B (ι := Unit)).toLieHom.comp (realDiagonalBlockDirection B i))

variable (E : ModuleRep.{0,0,0} (glReal (B.size i)).harishChandraPair)

local notation "A" => realDiagonalPairAction π s p q
local notation "R" => realDiagonalTranslatedAction π i E

private theorem transfer_kill
    (k : E.Space →ₗ[ℂ] (u.pair d m).Space)
    (hk : ∀ X y, (F).lieAction (realDiagonalAmbientDirection B i X) (k y) = k (E.lieAction X y))
    (j : ↥(π i).KFinite →ₗ[ℂ] V)
    (hj : ∀ X y, A (realDiagonalBlockDirection B i X) (j y) =
      realDiagonalBlockScalar B s i X • j y + j ((realBlockPairModule (π i)).lieAction X y))
    (z : (glReal (B.size i)).envelopingCenter) (hz : ∀ y, lift ℂ R z.val y = 0)
    (x : (π i).KFinite) (e : E.Space) :
    lift ℂ G (realDiagonalBlockCenter B s i z).val (j x ⊗ₜ[ℂ] k e) = 0 := by
  let f : ↥(π i).KFinite ⊗[ℂ] E.Space →ₗ[ℂ] V ⊗[ℂ] (F).Space := TensorProduct.map j k
  suffices ∀ X y, G (realDiagonalBlockDirection B i X) (f y) =
      realDiagonalBlockScalar B s i X • f y + f (R X y) by
    have h := realDiagonalBlockCenter_action B s i R G f this z (x ⊗ₜ[ℂ] e)
    rw [hz,map_zero] at h
    exact h
  intro X y
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb,smul_add]; abel
  | tmul a b =>
    rw [show f (a ⊗ₜ[ℂ] b) = j a ⊗ₜ[ℂ] k b from rfl,realDiagonalTensorAction,lieTensorRepresentation_tmul,hj]
    change _ + j a ⊗ₜ[ℂ] (F).lieAction (realDiagonalAmbientDirection B i X) (k b) = _
    rw [hk,realDiagonalTranslatedAction,lieTensorRepresentation_tmul]
    simp only [f,TensorProduct.map_tmul,map_add,TensorProduct.add_tmul,TensorProduct.smul_tmul',add_assoc]

private theorem transfer_piece
    (k : E.Space →ₗ[ℂ] (u.pair d m).Space)
    (hk : ∀ X y, (F).lieAction (realDiagonalAmbientDirection B i X) (k y) = k (E.lieAction X y))
    (hne : p ≠ q) (hi : i = p ∨ i = q)
    (z : (glReal (B.size i)).envelopingCenter) (hz : ∀ y, lift ℂ R z.val y = 0)
    (x : TranslationTensorIndex N d m) (hx : realDiagonalBasis u d m x ∈ LinearMap.range k) :
    ∀ y ∈ realDiagonalPiece p q π u d m x, lift ℂ G (realDiagonalBlockCenter B s i z).val y = 0 := by
  rintro _ ⟨v,rfl⟩
  change lift ℂ G _ (v ⊗ₜ[ℂ] realDiagonalBasis u d m x) = 0
  obtain ⟨e,he⟩ := hx
  rw [← he]
  induction v using TensorProduct.inductionOn with
  | add a b ha hb => rw [TensorProduct.add_tmul,map_add,ha,hb,zero_add]
  | tmul a b =>
    have h (l : Fin B.length) (X) : realDiagonalBlockAction π l X =
        (realBlockPairModule (π l)).lieAction (realDiagonalComponent l X) := rfl
    rcases hi with rfl | rfl
    · refine transfer_kill π s i q u d m i E k hk ((TensorProduct.mk ℂ _ _).flip b) ?_ z hz a e
      intro X y
      simp only [realDiagonalPairAction,traceTwist,LieHom.coe_mk,LinearMap.add_apply,
        LinearMap.smul_apply,LinearMap.id_apply,LinearMap.flip_apply,TensorProduct.mk_apply,
        lieTensorRepresentation_tmul,h,realDiagonalTrace_block,realDiagonalComponent_same,
        realDiagonalComponent_other i q hne.symm,map_zero,LinearMap.zero_apply,TensorProduct.tmul_zero,add_zero]
    · refine transfer_kill π s p i u d m i E k hk (TensorProduct.mk ℂ _ _ a) ?_ z hz b e
      intro X y
      simp only [realDiagonalPairAction,traceTwist,LieHom.coe_mk,LinearMap.add_apply,
        LinearMap.smul_apply,LinearMap.id_apply,TensorProduct.mk_apply,
        lieTensorRepresentation_tmul,h,realDiagonalTrace_block,realDiagonalComponent_same,
        realDiagonalComponent_other i p hne,map_zero,LinearMap.zero_apply,TensorProduct.zero_tmul,zero_add]

variable (r : ℕ) (b t : ℝ) (pad : Multiset ℝ)

/-- For every exterior tensor index, a block module maps onto the corresponding
vector and satisfies the weight bound at every possible central character. -/
def RealDiagonalBlockTest : Prop :=
  ∀ x : TranslationTensorIndex N d m,
    ∃ (C : ModuleRep.{0,0,0} (glReal (B.size i)).harishChandraPair) (f : C.Space →ₗ[ℂ] (F).Space),
    (∀ X y, (F).lieAction (realDiagonalAmbientDirection B i X) (f y) = f (C.lieAction X y)) ∧
    realDiagonalBasis u d m x ∈ LinearMap.range f ∧
    ∀ a : Fin (B.size i) → ℂ,
      (∀ z : (glReal (B.size i)).envelopingCenter,
        (∀ y, lift ℂ (realDiagonalTranslatedAction π i C) z.val y = 0) →
          realPairedNormalizedCharacter (Equiv.refl _) (fun _ => rfl) a z = 0) →
      RealDiagonalWeightSpectrum r m b t (realDiagonalEntries B i (Prod.fst ∘ x))
        (realDiagonalEntries B i (Prod.snd ∘ x)) ((realDiagonalShiftedSupport a (s i)).map Complex.re + pad)

/-- The single-block test implies the count bound for the full tensor. -/
def RealDiagonalCountTransferStatement : Prop :=
  p ≠ q → (i = p ∨ i = q) → RealDiagonalBlockTest π s u d m i r b t pad →
  RealDiagonalCountBound B s i G (realDiagonalPiece p q π u d m) r m b t
    (fun x => realDiagonalEntries B i (Prod.fst ∘ x)) (fun x => realDiagonalEntries B i (Prod.snd ∘ x)) pad

theorem realDiagonalCountTransfer : RealDiagonalCountTransferStatement π s p q u d m i r b t pad := by
  intro hne hi h x a ha
  obtain ⟨C,f,hf,hx,hs⟩ := h x
  exact hs a fun z hz => ha z (transfer_piece π s p q u d m i C f hf hne hi z hz x hx)

#check RealDiagonalBlockTest
#check RealDiagonalCountTransferStatement
end Langlands.NormalizedIntertwining.Archimedean
