import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationProof
import Langlands.Covering.KazhdanPatterson.KPOpenIntegralSplitting
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KernelCoefficients
import Langlands.KTheory.MilnorK2Laws
import Langlands.LocalField.ValuativeInfinite

noncomputable section

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne KTheory
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u

section Kernel
variable {F A : Type u} [Field F] [CommGroup A]

private theorem opposite_defect_one (α : TypeARoot 2) (a b : Fˣ) :
    typeASteinbergDefect ((typeASteinbergData 1).opposite α) a b =
      (typeASteinbergDefect α b a)⁻¹ := by
  let h := SteinbergGroup.torusWord (F := F) (typeASteinbergData 1)
  let d : TypeASteinbergGroup 1 F := typeASteinbergDefect α b a
  have hd : d * h α (a * b) = h α b * h α a := by
    change h α b * h α a * (h α (b * a))⁻¹ * _ = _
    rw [mul_comm b a, inv_mul_cancel_right]
  have he := Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem
    ((typeARankOneMatsumotoKernel F).1 (typeASteinbergDefect α b a).property)) (h α (a * b))
  apply Subtype.ext
  change h _ a * h _ b * (h _ (a * b))⁻¹ = d⁻¹
  dsimp only [h]
  rw [SteinbergGroup.torusWord_opposite _ rfl, SteinbergGroup.torusWord_opposite _ rfl,
    SteinbergGroup.torusWord_opposite _ rfl, inv_inv, ← mul_inv_rev, ← hd, mul_inv_rev,
    mul_assoc, ← he, inv_mul_cancel_left]

/-- The inverse symbol is realized by a kernel homomorphism in every rank,
including the symplectic kernel in rank one. -/
theorem exists_kpKernelCharacter_allRanks [Infinite F] (H : Fˣ →* Fˣ →* A)
    (hH : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H a b = 1) (r : ℕ) :
    (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F) ∧
    ∃ ψ : (typeASteinbergProjection r F).ker →* A,
      ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y := by
  match r with
  | 0 =>
    have he (α : TypeARoot 1) : False := α.property (Subsingleton.elim _ _)
    refine ⟨?_, 1, fun α => (he α).elim⟩
    intro g _
    have h : (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
      apply SteinbergGroup.hom_ext
      exact fun α => (he α).elim
    rw [Subgroup.mem_center_iff]
    intro z
    have hz := DFunLike.congr_fun h z
    change g * z * g⁻¹ = z at hz
    exact (mul_inv_eq_iff_eq_mul.mp hz).symm
  | 1 =>
    obtain ⟨hc, k, hk⟩ := typeARankOneMatsumotoKernel F
    have hs := symplecticKernelCoefficient_simpleDefect H hH k
      (fun i a b => Subtype.ext (hk _ ⟨i, rfl⟩ a b)) 0
    refine ⟨hc, symplecticKernelCoefficient H hH k, ?_⟩
    rintro ⟨⟨i,j⟩, hij⟩ a b
    have h : i ≠ j := hij
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hs a b
    · change symplecticKernelCoefficient H hH k
        (typeASteinbergDefect ((typeASteinbergData 1).opposite (TypeARoot.simple 0)) a b) = _
      rw [opposite_defect_one, map_inv, hs]
      exact ((inverseMilnorSymbol H hH).swap b a).symm
    · exact (h rfl).elim
  | r + 2 =>
    exact ⟨(kpMilnorKernel F r).1, exists_typeASteinbergKernelHom (inverseMilnorSymbol H hH)⟩
end Kernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

/-- A rank of the Steinberg family, including a splitting for the twisted cocycle. -/
structure KPSplitSteinbergDatum (r : ℕ) where
  hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)
  ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F
  defect : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y
  D : LocalSplitData (projection ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul
    (determinantTwist H c)))

theorem KPSplitSteinbergDatum.nonempty
    (hH : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H a b = 1) (r : ℕ) :
    Nonempty (KPSplitSteinbergDatum hn hA H c r) := by
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨hc, ψ, hψ⟩ := exists_kpKernelCharacter_allRanks H hH r
  have hex := exists_integral_localSplitData hn H c hc ψ hψ hA
  rw [steinbergKPCocycle_eq_twist_zero] at hex
  obtain ⟨D, -⟩ := hex
  exact ⟨⟨hc, ψ, hψ, D⟩⟩

/-- Complete a given rank to an entire family without changing its splitting. -/
theorem KPSplitSteinbergDatum.exists_family
    (hH : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → H a b = 1) {r : ℕ}
    (d : KPSplitSteinbergDatum hn hA H c r) :
    ∃ f : ∀ s, KPSplitSteinbergDatum hn hA H c s, f r = d := by
  exact ⟨Function.update (fun s => Classical.choice (nonempty hn hA H c hH s)) r d,
    Function.update_self ..⟩

end Langlands.KazhdanPatterson
