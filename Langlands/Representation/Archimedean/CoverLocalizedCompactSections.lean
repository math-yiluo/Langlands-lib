import Langlands.Representation.Archimedean.CoverOppositeWeightFiniteness
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Localizing a compact section by the opposite weight

Pointwise multiplication by a scalar function with finite translation span
preserves finite translation span for vector-valued sections. On a minimal
pair, the compact opposite weight preserves the right Levi covariance as well.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.Archimedean

open Langlands.RealReductive

private theorem finiteDimensional_leftTranslate_smul
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {f : K → ℂ} {s : K → V}
    (hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k => f (g⁻¹ * k))))
    (hs : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k)))) :
    FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun g : K => fun k => f (g⁻¹ * k) • s (g⁻¹ * k))) := by
  let A := Submodule.span ℂ (Set.range fun g : K => fun k => f (g⁻¹ * k))
  let S := Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k))
  let : FiniteDimensional ℂ A := hf
  let : FiniteDimensional ℂ S := hs
  let B : A →ₗ[ℂ] S →ₗ[ℂ] (K → V) :=
    LinearMap.mk₂ ℂ (fun a b k => a.val k • b.val k)
      (fun a b z => funext fun k => add_smul (a.val k) (b.val k) (z.val k))
      (fun c a z => funext fun k => mul_smul c (a.val k) (z.val k))
      (fun a b z => funext fun k => smul_add (a.val k) (b.val k) (z.val k))
      (fun c a z => funext fun k => smul_comm (a.val k) c (z.val k))
  let L : A ⊗[ℂ] S →ₗ[ℂ] (K → V) := TensorProduct.lift B
  have : FiniteDimensional ℂ (LinearMap.range L) := Module.Finite.range L
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L)
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  let a : A := ⟨fun k => f (g⁻¹ * k), Submodule.subset_span ⟨g, rfl⟩⟩
  let b : S := ⟨fun k => s (g⁻¹ * k), Submodule.subset_span ⟨g, rfl⟩⟩
  exact ⟨a ⊗ₜ[ℂ] b, TensorProduct.lift.tmul (f' := B) a b⟩

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E]
  (p : E →* G) (P : ParabolicPair R)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "K" => R.coverMaximalCompact p

/-- Multiply a continuous compact section by a power of the lifted opposite weight. -/
def coverLocalizedCompactSection (hp : IsFiniteCentralCover p)
    (s : C(K, V)) (n : ℕ) : C(K, V) where
  toFun k := (P.coverCompactOppositeWeight p k : ℂ) ^ n • s k
  continuous_toFun := by
    have h : Continuous (fun k : K => (⟨p k, k.2⟩ : R.maximalCompact)) :=
      (hp.isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
    exact ((Complex.continuous_ofReal.comp (P.continuous_compactOppositeWeight.comp h)).pow n).smul
      s.continuous

@[simp]
theorem coverLocalizedCompactSection_apply (hp : IsFiniteCentralCover p)
    (s : C(K, V)) (n : ℕ) (k : K) :
    coverLocalizedCompactSection p P hp s n k = (P.coverCompactOppositeWeight p k : ℂ) ^ n • s k :=
  rfl

@[simp]
theorem coverLocalizedCompactSection_one (hp : IsFiniteCentralCover p)
    (s : C(K, V)) (n : ℕ) :
    coverLocalizedCompactSection p P hp s n 1 = s 1 := by
  have h : P.coverCompactOppositeWeight p 1 = 1 := by
    unfold ParabolicPair.coverCompactOppositeWeight
    exact (congrArg P.compactOppositeWeight (Subtype.ext (map_one p))).trans
      P.compactOppositeWeight_one
  simp [h]

theorem finiteDimensional_leftTranslate_coverLocalizedCompactSection (hp : IsFiniteCentralCover p)
    (s : C(K, V))
    (hs : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k))))
    (n : ℕ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : K => fun k =>
      coverLocalizedCompactSection p P hp s n (g⁻¹ * k))) := by
  let f (k : K) : ℂ := P.coverCompactOppositeWeight p k
  have hf : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun g : K => fun k => f (g⁻¹ * k))) :=
    P.finiteDimensional_leftTranslate_coverCompactOppositeWeight p
  change FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun g : K => fun k => f (g⁻¹ * k) ^ n • s (g⁻¹ * k)))
  induction n with
  | zero =>
    have he : (fun g k : K => f (g⁻¹ * k) ^ 0 • s (g⁻¹ * k)) =
        (fun g k : K => s (g⁻¹ * k)) := by
      funext g k
      rw [pow_zero, one_smul]
    rw [he]
    exact hs
  | succ n ih =>
    have he : (fun g k : K => f (g⁻¹ * k) ^ (n + 1) • s (g⁻¹ * k)) =
        (fun g k : K => f (g⁻¹ * k) • (f (g⁻¹ * k) ^ n • s (g⁻¹ * k))) := by
      funext g k
      rw [pow_succ', mul_smul]
    rw [he]
    exact finiteDimensional_leftTranslate_smul (f := f) (s := fun k => f k ^ n • s k) hf ih

theorem coverLocalizedCompactSection_covariance_of_minimal (hp : IsFiniteCentralCover p)
    (hP : IsMinimalParabolicPair P) (σ : P.coverM p →* (V →L[ℂ] V))
    (s : C(K, V))
    (hcov : ∀ k (m : P.coverM p),
      s (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
        σ m⁻¹ (s k)) (n : ℕ) (k : K) (m : P.coverM p) :
    coverLocalizedCompactSection p P hp s n
        (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
      σ m⁻¹ (coverLocalizedCompactSection p P hp s n k) := by
  let i := Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
  let r := (p.comp (R.coverMaximalCompact p).subtype).codRestrict R.maximalCompact Subtype.property
  have hw : P.coverCompactOppositeWeight p (k * i m) = P.coverCompactOppositeWeight p k := by
    change P.compactOppositeWeight (r (k * i m)) = P.compactOppositeWeight (r k)
    rw [map_mul]
    exact P.compactOppositeWeight_mul_of_mem_convergent (r k) (r (i m))
      (P.coe_mem_convergentConjugationSubalgebra_of_parabolic
        (P.coverM_le_coverContractingParabolic p m.property))
  have hs : s (k * i m) = σ m⁻¹ (s k) := hcov k m
  change coverLocalizedCompactSection p P hp s n (k * i m) =
    σ m⁻¹ (coverLocalizedCompactSection p P hp s n k)
  simp only [coverLocalizedCompactSection_apply, hw, hs, map_smul]

end Langlands.Archimedean
