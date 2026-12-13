import Langlands.Covering.KazhdanPatterson.HilbertPushoutCovers
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationProof
import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelProof
import Langlands.Covering.KazhdanPatterson.KPOpenIntegralSplitting
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.KTheory.HilbertNormResidueSteinbergProof
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Extending rank data of Kazhdan–Patterson covers to families over all ranks -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open KTheory (MilnorK2 SteinbergSymbol)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n]

/-- The Steinberg relation for the Hilbert pairing and for its inverse. -/
theorem kpHilbertPairing_steinberg (hζ : (primitiveRoots n F).Nonempty)
    {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (a b : Fˣ) (hab : (a : F) + (b : F) = 1) : H a b = 1 := by
  have h : KTheory.hilbertNormResiduePairing hζ a b = 1 :=
    KTheory.hilbertNormResidue_steinberg hζ a b hab
  rcases hH with rfl | rfl
  · exact h
  · change (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ = 1
    rw [h, inv_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rank-zero type A Steinberg group has no generators, so it is trivial. -/
theorem typeASteinbergGroup_zero_eq_one (x : TypeASteinbergGroup 0 F) : x = 1 := by
  have hempty : IsEmpty (TypeARoot (0 + 1) × F) := by
    refine ⟨fun p => ?_⟩
    obtain ⟨⟨⟨i, j⟩, hij⟩, -⟩ := p
    exact hij (Subsingleton.elim (α := Fin 1) i j)
  have hx : x ∈ Subgroup.closure (Set.range (PresentedGroup.of
      (rels := (typeASteinbergData 0).steinbergRelations (F := F)))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  rw [Set.range_eq_empty, Subgroup.closure_empty] at hx
  exact hx

/-- In every rank the kernel of the type A Steinberg projection is central and carries a
homomorphism to the `n`-th roots of unity sending each torus defect `d_α(x, y)` to `H⁻¹(x, y)`,
when `H` is the Hilbert pairing or its inverse. Rank `0` has the trivial Steinberg group, rank
`1` uses Matsumoto's presentation of the kernel for `SL₂` by symplectic symbols, and ranks at
least `2` use the Milnor `K₂` presentation of the kernel. -/
theorem exists_kpSteinbergKernelData [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (s : ℕ) :
    ∃ (_ : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
      ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y := by
  have hst := kpHilbertPairing_steinberg hζ hH
  rcases s with _ | _ | s
  · refine ⟨fun x _ => ?_, 1, fun α => ?_⟩
    · rw [typeASteinbergGroup_zero_eq_one x]
      exact Subgroup.one_mem _
    · obtain ⟨⟨i, j⟩, hij⟩ := α
      exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
  · obtain ⟨hc, k, hk⟩ := typeARankOneMatsumotoKernel F
    have hk' : ∀ a b : Fˣ, k (SymplecticSteinbergK2.symbol a b) =
        typeASteinbergDefect (TypeARoot.simple (m := 1) 0) a b := fun a b =>
      Subtype.ext (hk (TypeARoot.simple 0) ⟨0, rfl⟩ a b)
    exact ⟨hc, symplecticKernelCoefficient H hst k,
      symplecticKernelCoefficient_defect_of_one hζ H hst hc k _ hk'⟩
  · have : Infinite F := Infinite.of_injective (fun m : ℕ => (m : F)) Nat.cast_injective
    obtain ⟨hc, -⟩ := kpMilnorKernel F s
    obtain ⟨θ, hθ⟩ := exists_typeASteinbergKernelHom (r := s) (inverseMilnorSymbol H hst)
    exact ⟨hc, θ, hθ⟩

omit [NeZero n] in
/-- Every cover `K · (det, det)^c` built from such kernel data has local splitting data. -/
theorem nonempty_kpLocalSplitData (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) {s : ℕ}
    (hc : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    Nonempty (LocalSplitData (projection
      ((steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)))) := by
  obtain ⟨D, -⟩ := exists_integral_localSplitData hn H c hc ψ hψ hA
  rw [steinbergKPCocycle_eq_twist_zero hc ψ hn hA H c] at D
  exact ⟨D⟩

/-- Data of rank `r` (a central kernel, a coefficient homomorphism with the Hilbert defect law
and local splitting data for the cover `K · (det, det)^c`) extend to such data in every rank,
with the given data in rank `r`. -/
theorem exists_kpSteinbergFamily_extending [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ) {r : ℕ}
    (hc₀ : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ₀ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ₀ : ∀ α x y, ψ₀ (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D₀ : LocalSplitData (projection
      ((steinbergKPCocycle hc₀ ψ₀ n hn hA H 0).pointwiseMul (determinantTwist H c)))) :
    ∃ (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
      (_hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
      (D : ∀ s, LocalSplitData (projection
        ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)))),
      ψ r = ψ₀ ∧ HEq (D r) D₀ := by
  classical
  choose hc ψF hψF using exists_kpSteinbergKernelData hζ hH
  let ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F :=
    Function.update ψF r ψ₀
  have hψr : ψ r = ψ₀ := Function.update_self r ψ₀ ψF
  have hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y := by
    intro s
    by_cases hs : s = r
    · subst hs
      rw [hψr]
      exact hψ₀
    · intro α x y
      rw [show ψ s = ψF s from Function.update_of_ne hs ψ₀ ψF]
      exact hψF s α x y
  let Dc : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))) :=
    fun s => (nonempty_kpLocalSplitData hn hA H c (hc s) (ψ s) (hψ s)).some
  let D₁ : LocalSplitData (projection
      ((steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c))) :=
    hψr ▸ D₀
  have hD₁ : HEq D₁ D₀ := by
    change HEq (hψr ▸ D₀) D₀
    exact eqRec_heq_self _ _
  let D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))) :=
    Function.update Dc r D₁
  refine ⟨hc, ψ, hψ, D, hψr, ?_⟩
  have hDr : D r = D₁ := Function.update_self r D₁ Dc
  rw [hDr]
  exact hD₁

end Langlands.KazhdanPatterson
