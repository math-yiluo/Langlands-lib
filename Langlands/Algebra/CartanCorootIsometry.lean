import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! # Coroot reflections of an invariant form -/

open LieAlgebra LieModule

noncomputable section

namespace Langlands.Algebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

local notation "P" => IsKilling.rootSystem H

/-- Coroot reflections preserve the restriction to a splitting Cartan
subalgebra of any symmetric invariant bilinear form. -/
def cartanCorootBilinIsometry (B : LinearMap.BilinForm K L)
    (hB : B.lieInvariant L) (hSymm : B.IsSymm) (i : H.root) :
    (B.restrict H).IsometryEquiv (B.restrict H) := by
  refine ⟨(P).coreflection i, ?_⟩
  intro x y
  have hi := H.isNonZero_coe_root i
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hi
  let u := (P).coroot i
  let α := (P).root' i
  have hu : h = (u : L) := ht.h_eq_coroot hi he hf
  have hpair (z : H) : B (u : L) (z : L) = α z * B e f := by
    have hez : ⁅(z : L), e⁆ = α z • e := IsKilling.lie_eq_smul_of_mem_rootSpace he z
    have hez' : ⁅e, (z : L)⁆ = -(α z • e) := by rw [← lie_skew, hez]
    rw [← hu, ← ht.lie_e_f, hB e f (z : L), hez', map_neg, neg_neg, map_smul, smul_eq_mul,
      hSymm.eq f e]
  have htwo : α u = 2 := (P).root_coroot_two i
  change B ((P).coreflection i x : L) ((P).coreflection i y : L) = B (x : L) (y : L)
  rw [(P).coreflection_apply, (P).coreflection_apply]
  change B ((x : L) - α x • (u : L)) ((y : L) - α y • (u : L)) = B (x : L) (y : L)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hSymm.eq (x : L) (u : L), hpair, htwo]
  ring

@[simp]
theorem cartanCorootBilinIsometry_apply (B : LinearMap.BilinForm K L)
    (hB : B.lieInvariant L) (hSymm : B.IsSymm) (i : H.root) (x : H) :
    cartanCorootBilinIsometry B hB hSymm i x = (P).coreflection i x :=
  rfl

end Langlands.Algebra
