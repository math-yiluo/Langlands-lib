import Langlands.Endoscopy.GenericIntertwining.BlockExchange
import Langlands.Representation.NormalizedIntertwining.UnnormalizedRepresentation

noncomputable section
set_option maxHeartbeats 800000
namespace Langlands.Endoscopy.GenericIntertwining.BlockModels
open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open Aubert.General

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
variable {N : ℕ} (B : BlockShape N) (w : Equiv.Perm (Fin B.length))
local notation "K₀" => maximalCompact T₀ N
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w

/-- The block determinant orders, in the original Levi coordinates on both sides. -/
def blockHeight : B.leviSubgroup F.Carrier →* Multiplicative (Fin B.length → ℤ) where
  toFun m := Multiplicative.ofAdd (fun i => ((T₀).ordUnits (blockDeterminants F B m i)).toAdd)
  map_one' := by simp; rfl
  map_mul' m n := by simp; rfl

theorem blockHeight_character (s : Fin B.length → ℂ) :
    (parameterMap F B (parameterPoint T₀ s)).val.toMonoidHom =
      unramifiedCharacter (blockHeight F B) (T₀).residueCardinality s := by
  apply MonoidHom.ext
  intro m
  change (parameterMap F B (parameterPoint T₀ s)).val m = _
  rw [parameterMap_parameterPoint_apply]
  apply Units.ext
  simp only [Units.coe_prod, (T₀).unramifiedCharacter_apply, Units.val_zpow_eq_zpow_val,
    LocalFactor.spectralParameter, Units.val_mk0, ← Complex.exp_int_mul, ← Complex.exp_sum,
    unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, blockHeight, toAdd_ofAdd,
    (T₀).ordUnits_apply]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem leviAction_eq_unramifiedTwist (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) :
    leviAction F B π s =
      unramifiedTwist (leviAction F B π 0) (blockHeight F B) (T₀).residueCardinality s := by
  change inducingAction F B π s = _
  rw [inducingAction_eq_twist, blockHeight_character]
  rfl

theorem blockHeight_compact (m : B.leviSubgroup F.Carrier)
    (hm : m.val ∈ K₀) : blockHeight F B m = 1 := by
  let l := (B.leviEquiv F.Carrier).symm m
  have hl : B.leviEmbedding F.Carrier l ∈ K₀ := by
    rwa [show B.leviEmbedding F.Carrier l = m.val from congrArg Subtype.val
      ((B.leviEquiv F.Carrier).apply_symm_apply m)]
  apply Multiplicative.toAdd.injective
  funext i
  change (T₀).ordUnits (blockDeterminants F B m i) = 1
  rw [← MonoidHom.mem_ker, (T₀).ker_ordUnits, MonoidHom.mem_ker]
  exact determinantNorm_eq_one_of_mem_integralSubgroup (T := T₀) (l i)
    ((BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff B l).mp hl i)

private theorem height_of_split (P : LeviParabolic (B.leviSubgroup F.Carrier))
    (hw : ∀ g : GeneralLinear N F.Carrier, ∃ (m : B.leviSubgroup F.Carrier) (n : P.N)
      (k : GeneralLinear N F.Carrier), k ∈ K₀ ∧ g = m.val * n.val * k)
    (hs : ∀ (m : B.leviSubgroup F.Carrier) (n : P.N),
      m.val * n.val ∈ K₀ ↔ m.val ∈ K₀ ∧ n.val ∈ K₀) :
    P.HeightData K₀ (blockHeight F B) where
  compact := BaseChange.TwistedVanDijk.isCompact_integralGL N
  isOpen := BaseChange.TwistedVanDijk.isOpen_integralGL N
  iwasawa g := by
    obtain ⟨m, n, k, hk, e⟩ := hw g
    exact ⟨_, P.P.mul_mem (P.split.levi_le m.property) (P.split.unipotent_le n.property), k, hk, e⟩
  trivial x hx := by
    let m := P.split.projection x
    let n : P.N := ⟨_, P.split.projection_inv_mul_mem x⟩
    have e : m.val * n.val = x.val := mul_inv_cancel_left _ _
    exact blockHeight_compact F B m ((hs m n).mp (e.symm ▸ hx)).1

theorem standard_height : (P₀).HeightData K₀ (blockHeight F B) :=
  height_of_split F B P₀ (exists_levi_mul_radical_mul_maximalCompact B T₀)
    (levi_mul_radical_mem_maximalCompact_iff B T₀)

theorem target_height : (Q₀).HeightData K₀ (blockHeight F B) :=
  height_of_split F B Q₀ (exists_levi_mul_targetRadical_mul_maximalCompact B w T₀)
    (levi_mul_targetRadical_mem_maximalCompact_iff B w T₀)

end Langlands.Endoscopy.GenericIntertwining.BlockModels
