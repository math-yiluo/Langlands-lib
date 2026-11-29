import Langlands.Covering.KazhdanPatterson.CompactSpinTopology
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The real special-linear double covering group -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Topology

variable (m : ℕ)

local notation "D" => (realSLRetraction m)
local notation "p" => (realCliffordSpinProjection m)
local notation "hp" => (realCliffordSpinProjection_isCoveringMap m)

/-- The spin covering of real `SL`, pulled back from the compact Clifford spin cover. -/
abbrev RealSLSpin := CoveringGroupRetraction.TotalSpace D p

local notation "E" => (RealSLSpin m)
local notation "SL" => (SpecialLinearGroup (Fin m) ℝ)

noncomputable instance realSLSpinGroup : Group E := (D).extendedGroup p hp

instance realSLSpinTopologicalGroup : IsTopologicalGroup E := (D).isTopologicalGroup_extendedGroup p hp

/-- The covering homomorphism onto real `SL`. -/
noncomputable def realSLSpinProjection : E →* SL := (D).extendedProjection p hp

@[simp]
theorem realSLSpinProjection_apply (x : E) : realSLSpinProjection m x = x.val.2 := rfl

/-- The compact Clifford spin group embeds in the real `SL` cover. -/
noncomputable def realSLSpinInclude : RealCliffordSpin m →* E := (D).includeCoverHom p hp

@[simp]
theorem realSLSpinProjection_include (x : RealCliffordSpin m) :
    realSLSpinProjection m (realSLSpinInclude m x) = realSOInclusion m (p x) := rfl

theorem realSLSpinInclude_injective : Function.Injective (realSLSpinInclude m) := by
  intro x y h
  exact congrArg (fun z : E => z.val.1) h

/-- The central scalar signs in the real `SL` cover. -/
noncomputable def realSLSpinScalar : rootsOfUnity 2 ℝ →* E :=
  (realSLSpinInclude m).comp (realCliffordSpinScalar m)

/-- The coefficients are identified with the kernel of the real `SL` covering. -/
noncomputable def realSLSpinKernelEquiv : rootsOfUnity 2 ℝ ≃* (realSLSpinProjection m).ker :=
  (((realCliffordSpinScalar m).ofInjective (realCliffordSpinScalar_injective m)).trans
    (MulEquiv.subgroupCongr (range_realCliffordSpinScalar m))).trans ((D).extendedKernelEquiv p hp).symm

@[simp]
theorem realSLSpinKernelEquiv_val (a : rootsOfUnity 2 ℝ) :
    (realSLSpinKernelEquiv m a).val = realSLSpinScalar m a := rfl

theorem realSLSpinKernel_central : (realSLSpinProjection m).ker ≤ Subgroup.center E :=
  (D).extendedKernel_central p hp (realCliffordSpinKernel_central m)

theorem realSLSpinKernel_sq (x : E) (hx : x ∈ (realSLSpinProjection m).ker) : x ^ 2 = 1 := by
  obtain ⟨a, ha⟩ := (realSLSpinKernelEquiv m).surjective ⟨x, hx⟩
  have hval : realSLSpinScalar m a = x := congrArg Subtype.val ha
  have h : a ^ 2 = 1 := Subtype.ext a.property
  rw [← hval, ← map_pow, h, map_one]

theorem realSLSpinProjection_isCoveringMap : IsCoveringMap (realSLSpinProjection m) :=
  (D).isCoveringMap_extendedProjection p hp

theorem realSLSpinProjection_surjective : Function.Surjective (realSLSpinProjection m) :=
  (D).extendedProjection_surjective p hp (realCliffordSpinProjection_surjective m)

/-- A fibre of the real special-linear projection contains two points. -/
theorem realSLSpinProjection_card_fiber (g : SL) : Nat.card {x : E // realSLSpinProjection m x = g} = 2 := by
  obtain ⟨x, hx⟩ := realSLSpinProjection_surjective m g
  let q := realSLSpinProjection m
  let e : q.ker ≃ {y : E // q y = g} :=
    { toFun z := ⟨z.val * x, by rw [map_mul, MonoidHom.mem_ker.mp z.property, one_mul]; exact hx⟩
      invFun y := ⟨y.val * x⁻¹, by
        change q (y.val * x⁻¹) = 1
        rw [map_mul, map_inv, y.property, show q x = g from hx, mul_inv_cancel]⟩
      left_inv z := Subtype.ext (mul_inv_cancel_right z.val x)
      right_inv y := Subtype.ext (inv_mul_cancel_right y.val x) }
  change Nat.card {x : E // q x = g} = 2
  rw [← Nat.card_congr e, ← Nat.card_congr (realSLSpinKernelEquiv m).toEquiv]
  exact (IsPrimitiveRoot.neg_one (R := ℝ) 0 (by decide)).card_rootsOfUnity

instance realSLSpinT2 : T2Space E := inferInstanceAs (T2Space (CoveringGroupRetraction.TotalSpace D p))

instance realSLSpinLocallyCompact : LocallyCompactSpace E := by
  have : LocallyCompactSpace (Matrix (Fin m) (Fin m) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin m → Fin m → ℝ))
  have : LocallyCompactSpace SL := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  exact (isClosed_eq ((hp).continuous.comp continuous_fst) ((D).retract.continuous.comp continuous_snd)).locallyCompactSpace

end Langlands.KazhdanPatterson
