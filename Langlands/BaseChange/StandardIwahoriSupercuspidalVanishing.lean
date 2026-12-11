import Langlands.BaseChange.StandardIwahoriMirabolicContraction
import Langlands.BaseChange.StandardIwahoriSimpleCompression
import Langlands.Representation.Classification.SupercuspidalDerivativeVanishing
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility

/-! # Supercuspidal vanishing on standard Iwahori fixed vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet GeneralLinear ValuativeRel

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

local notation "G" => GeneralLinear (m + 2) F
local notation "S" => BlockShape.singletons (m + 2)

/-- In rank at least two, a supercuspidal complex representation has
zero fixed space under the standard Iwahori. -/
def StandardIwahoriSupercuspidalVanishingStatement (ρ : Representation ℂ G V) : Prop :=
  have := ‹IsNonarchimedeanLocalField F›;
  IsSupercuspidal ρ → fixedVectors ρ (J0 F (blkOf S)) = ⊥

set_option maxHeartbeats 850000 in
theorem standardIwahoriSupercuspidalVanishing (ρ : Representation ℂ G V) :
    StandardIwahoriSupercuspidalVanishingStatement ρ := by
  intro hρ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let K : OpenSubgroup G := rotationParahoric hϖ S
  have hK : IsCompact (K : Set G) := isCompact_rotationParahoric hϖ S
  let p := (Fin.last m).castSucc
  let q := Fin.last (m + 1)
  let s := permutation (m + 2) F (Equiv.swap p q)
  let ζ := iwahoriRotation hϖ (m + 1)
  let g := s * ζ
  let hρs : IsSmooth ρ := hρ.1.1
  let U := fixedVectors ρ K.toSubgroup
  let Cs : Module.End ℂ U := Jacquet.compressedAction ρ hρs K hK s
  let C : Module.End ℂ U := Jacquet.compressedAction ρ hρs K hK g
  have hζ := IwahoriSliceTrace.iwahoriRotation_mem_normalizer (m := m + 1) hϖ
  let rotate (x : U) : U :=
    ⟨ρ ζ x.val, Jacquet.apply_mem_fixedVectors_of_mem_normalizer ρ K.toSubgroup hζ x.property⟩
  have hrotate : Function.Injective rotate := by
    intro x y h
    apply Subtype.ext
    exact (Representation.apply_bijective ρ ζ).injective (congrArg Subtype.val h)
  have hCs : Function.Injective Cs := LinearMap.ker_eq_bot.mp
    (standardIwahoriSimpleCompression (m := m + 1) hϖ ρ hρs p q rfl)
  have hcomp (x : U) : C x = Cs (rotate x) := by
    apply Subtype.ext
    change Compact.averageMap ρ hρs K hK (ρ (s * ζ) x.val) =
      Compact.averageMap ρ hρs K hK (ρ s (ρ ζ x.val))
    rw [map_mul, Module.End.mul_apply]
  have hC : Function.Injective C := by
    intro x y h
    apply hrotate
    apply hCs
    rwa [← hcomp x, ← hcomp y]
  have hker (r : ℕ) : LinearMap.ker (C ^ r) = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    rw [Module.End.coe_pow]
    exact hC.iterate r
  have hpow : Jacquet.powerKernelSup ρ hρs K hK g = ⊥ := by
    change (⨆ r : ℕ, LinearMap.ker (C ^ r)) = ⊥
    simp only [hker, iSup_const]
  let B := BlockShape.binary (m + 1) 1 (Nat.succ_pos m) zero_lt_one
  let N := B.unipotentSubgroup F
  let M := B.leviSubgroup F
  let hMN := B.leviSubgroup_le_normalizer_unipotentSubgroup F
  have hcontraction : Jacquet.IsIwahoriContraction K N M (B.oppositeUnipotentSubgroup F) g :=
    standardIwahoriMirabolicContraction hϖ m
  have hquot := Jacquet.powerKernelSup_eq_ker_of_iwahoriContraction ρ hρs hK hcontraction hMN
  rw [hpow] at hquot
  have hvanish : Subsingleton (Jacquet.Coinvariants ρ N) := by
    change Subsingleton (Jacquet.Coinvariants ρ (B.unipotentSubgroup F))
    rw [← CuspidalSupport.conjugateUnipotent_one (F := F) B]
    exact hρ.2 B (Classification.SupercuspidalDerivativeVanishing.binary_parabolic_ne_top
      (Nat.succ_pos m) zero_lt_one) 1
  change fixedVectors ρ K.toSubgroup = ⊥
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hz : (⟨x, hx⟩ : U) ∈ LinearMap.ker (Jacquet.fixedJacquetMap ρ N M hMN K.toSubgroup) :=
    LinearMap.mem_ker.mpr (Subtype.ext (hvanish.elim _ _))
  rw [← hquot, Submodule.mem_bot] at hz
  exact congrArg Subtype.val hz

end Langlands.BaseChange
