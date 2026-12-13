import Langlands.Representation.RealReductive.JacquetTranslationChamber
import Langlands.Algebra.HarishChandra.MirrorVermaCharacter
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.RealReductive.MirrorTensorWeight
import Langlands.Representation.RealReductive.ParabolicInductionParameters

/-! # A highest functional at a prescribed split exponent -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.JacquetTranslation

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra LieModule GKModule

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (X : GKModule.{u,v,w} R) [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]

local notation "L" => R.complexLieAlgebra

variable {H : LieSubalgebra ℂ R.complexLieAlgebra} (hC : IsSplitCartan H) (C : WeightBasis H)
  (H₀ : H) (h₀ : (H₀ : R.complexLieAlgebra) = P.regularComplex) {Y : H}
  (hdom : ∀ χ : H → ℂ, LieModule.weightSpace R.complexLieAlgebra χ ≠ ⊥ → 0 < (χ Y).re → 0 ≤ (χ H₀).re)

include hC h₀ in
theorem normalizes (h : H) (y : L) (hy : y ∈ P.complexNilradical) :
    ⁅(h : L), y⁆ ∈ P.complexNilradical := by
  refine P.lie_mem_complexNilradical_of_lie_eq_smul (c := 0) ?_ le_rfl hy
  rw [← h₀, zero_smul]
  exact congrArg Subtype.val (hC.isLieAbelian.trivial H₀ h)

include hC C h₀ hdom in
private theorem exists_functional (a : P.splitPart) (D : H) (hD : (D : L) = splitElement P a)
    (c : ℂ) (f : Module.Dual ℂ X.Space) (hf : f ≠ 0) (hk : X.nilradicalPower P 1 ≤ f.ker)
    (hc : ∀ x, f (X.lieAction (splitElement P a) x) = c * f x) :
    ∃ (q : Module.Dual ℂ X.Space) (ν : H →ₗ[ℂ] ℂ), q ≠ 0 ∧ ν D = c ∧
      (∀ E ∈ positiveRootSubmodule H Y, ∀ v, q (X.lieAction E v) = 0) ∧
      ∀ h : H, ∀ v, q (X.lieAction h v) = ν h * q v := by
  classical
  -- the transposed operators
  let σ : R.complexLieAlgebra →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ X.Space) :=
    Module.Dual.transpose ∘ₗ X.lieAction.toLinearMap
  have hσapp : ∀ (E : R.complexLieAlgebra) (m : Module.Dual ℂ X.Space),
      σ E m = m ∘ₗ X.lieAction E := fun _ _ => rfl
  let ρ : H →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ X.Space) := σ ∘ₗ H.toSubmodule.subtype
  have hρapp : ∀ (h : H) (m : Module.Dual ℂ X.Space),
      ρ h m = m ∘ₗ X.lieAction (h : R.complexLieAlgebra) := fun _ _ => rfl
  have hab : ∀ a b : H, ⁅(a : R.complexLieAlgebra), (b : R.complexLieAlgebra)⁆ = 0 :=
    fun a b => by
      have := hC.isLieAbelian.trivial a b
      exact congrArg Subtype.val this
  have hcomm : ∀ a b : H, Commute (ρ a) (ρ b) := fun a b => by
    have hπab : X.lieAction (a : R.complexLieAlgebra) * X.lieAction (b : R.complexLieAlgebra) =
        X.lieAction (b : R.complexLieAlgebra) * X.lieAction (a : R.complexLieAlgebra) := by
      have h := congrArg X.lieAction (hab a b)
      rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at h
      exact h
    refine LinearMap.ext fun m => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hρapp, hρapp, hρapp, hρapp,
      LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, hπab]
  have hσ : ∀ χ : H → ℂ, 0 < (χ Y).re → ∀ E ∈ LieModule.weightSpace R.complexLieAlgebra χ, ∀ h : H,
      σ E * ρ h - ρ h * σ E = χ h • σ E := by
    intro χ _ E hE h
    have hbr : ⁅(h : R.complexLieAlgebra), E⁆ = χ h • E := (mem_weightSpace χ E).mp hE h
    have hπ' : X.lieAction (h : R.complexLieAlgebra) * X.lieAction E -
        X.lieAction E * X.lieAction (h : R.complexLieAlgebra) = χ h • X.lieAction E := by
      rw [← Ring.lie_def, ← LieHom.map_lie, hbr, map_smul]
    refine LinearMap.ext fun m => ?_
    change (m ∘ₗ X.lieAction (h : R.complexLieAlgebra)) ∘ₗ X.lieAction E -
        (m ∘ₗ X.lieAction E) ∘ₗ X.lieAction (h : R.complexLieAlgebra) =
      χ h • (m ∘ₗ X.lieAction E)
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_sub,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hπ', LinearMap.comp_smul]
  let N := X.nilradicalPower P 1
  let A := (ρ D - c • (1 : Module.End ℂ (Module.Dual ℂ X.Space))).ker ⊓ N.dualAnnihilator
  have := finiteDimensional_dualAnnihilator_nilradicalPower P X 1
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_right
  have hmem (m : Module.Dual ℂ X.Space) : m ∈ A ↔ ρ D m = c • m ∧ ∀ x ∈ N, m x = 0 := by
    simp only [A, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, Submodule.mem_dualAnnihilator]
  have hannih (E : L) (hE : ∀ y ∈ P.complexNilradical, ⁅E, y⁆ ∈ P.complexNilradical)
      (he : Commute (ρ D) (σ E)) (m : Module.Dual ℂ X.Space) (hm : m ∈ A) : σ E m ∈ A := by
    rw [hmem] at hm ⊢
    constructor
    · rw [← Module.End.mul_apply, he.eq, Module.End.mul_apply, hm.1, map_smul]
    · exact fun x hx => hm.2 _ (lieAction_mem_nilradicalPower_of_normalizes P X hE 1 x hx)
  have hρA : ∀ h : H, ∀ m ∈ A, ρ h m ∈ A := fun h =>
    hannih h (normalizes P hC H₀ h₀ h) (hcomm D h)
  have hσA : ∀ E ∈ positiveRootSubmodule H Y, ∀ m ∈ A, σ E m ∈ A := by
    intro E hE m hm
    rw [positiveRootSubmodule_eq_span C.b (fun i => ⇑(C.w i)) C.mem] at hE
    induction hE using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact A.add_mem hx hy
    | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact A.smul_mem r hx
    | mem E hE =>
      obtain ⟨i, hi, rfl⟩ := hE
      have he : ⁅P.regularComplex, C.b i⁆ = C.w i H₀ • C.b i := by
        rw [← h₀]; exact (mem_weightSpace _ _).mp (C.mem i) H₀
      have hp := hdom _ (C.weightSpace_ne_bot i) hi
      rcases hp.eq_or_lt with hz | hp
      · have hr := P.regularComplexAdjoint_eigenvalue_isReal (C.b.ne_zero i) he
        rw [← hz, Complex.ofReal_zero] at hr
        rw [hr, zero_smul] at he
        have hd : C.w i D = 0 := by
          have h : ⁅(D : L), C.b i⁆ = C.w i D • C.b i := (mem_weightSpace _ _).mp (C.mem i) D
          rw [hD, ← lie_skew, split_commutes P a _ he, neg_zero] at h
          exact (smul_eq_zero.mp h.symm).resolve_right (C.b.ne_zero i)
        refine hannih _ (fun _ hy => P.lie_mem_complexNilradical_of_lie_eq_smul
          (c := 0) (by rwa [zero_smul]) le_rfl hy) ?_ m hm
        have h := hσ _ hi _ (C.mem i) D
        rw [hd, zero_smul, sub_eq_zero] at h
        exact h.symm
      · have hn := P.mem_complexNilradical_of_lie_eq_smul he hp
        have hz : σ (C.b i) m = 0 := by
          apply LinearMap.ext
          intro x
          exact ((hmem m).mp hm).2 _ (Submodule.subset_span ⟨C.b i, hn, x, Submodule.mem_top, rfl⟩)
        rw [hz]; exact zero_mem _
  have hfA : f ∈ A := by
    rw [hmem]
    refine ⟨LinearMap.ext fun x => ?_, fun _ hx => hk hx⟩
    rw [hρapp, LinearMap.comp_apply, hD]; exact hc x
  have hn : ¬ A ≤ ⊥ := fun h => hf (h hfA)
  obtain ⟨q, hq, hne, ν, hp, hν⟩ := exists_rootKernel_eigenvector ρ hcomm σ Y hσ hρA
    (fun _ _ hm => by rw [Submodule.mem_bot] at hm; simp [hm]) hσA
    (fun _ _ _ hm => by rw [Submodule.mem_bot] at hm; simp [hm]) hn
  simp only [Submodule.mem_bot, sub_eq_zero] at hne hp hν
  refine ⟨q, ν, hne, ?_, fun E hE v => LinearMap.congr_fun (hp E hE) v,
    fun h v => LinearMap.congr_fun (hν h) v⟩
  exact smul_left_injective ℂ hne ((hν D).symm.trans ((hmem q).mp hq).1)

open UniversalEnvelopingAlgebra LieAlgebra

/-- The first quotient supplies a transpose highest functional with shifted parameter
at the given scalar central character. -/
theorem exists_parameter (a : P.splitPart) (c : ℂ) (f : Module.Dual ℂ X.Space) (hf : f ≠ 0)
    (hk : X.nilradicalPower P 1 ≤ f.ker) (hc : ∀ x, f (X.lieAction (splitElement P a) x) = c * f x)
    (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hs : ∀ (z : R.envelopingCenter) (v : X.Space), lift ℂ X.lieAction z.val v = ψ z • v) :
    ∃ (H : LieSubalgebra ℂ L) (hC : IsSplitCartan H) (C : WeightBasis H) (Y D : H)
      (Λ : H →ₗ[ℂ] ℂ) (q : Module.Dual ℂ X.Space),
      IsRealRegular H Y ∧ P.complexNilradical.toSubmodule ≤ positiveRootSubmodule H Y ∧
      (D : L) = splitElement P a ∧ (∀ y ∈ P.complexNilradical, ⁅(D : L), y⁆ ∈ P.complexNilradical) ∧
      C.rho Y D = (P.rho a : ℂ) ∧ (Λ + C.rho Y) D = c ∧
      highestWeightParameterCharacter hC Λ = ψ ∧ q ≠ 0 ∧
      (∀ E ∈ positiveRootSubmodule H Y, ∀ v, q (X.lieAction E v) = 0) ∧
      ∀ h : H, ∀ v, q (X.lieAction h v) = (Λ + C.rho Y) h * q v := by
  obtain ⟨H, hHC, hmem⟩ := exists_isCartanSubalgebra_mem (K := ℂ) P.regularComplex
    P.regularComplex_lie_eq_zero_of_lie_lie
  have := R.hasCentralRadical_complexLieAlgebra
  have hC := splitCartanOfReductive L H hHC
  obtain ⟨C⟩ := hC.nonempty_weightBasis
  let H₀ : H := ⟨P.regularComplex, hmem⟩
  obtain ⟨Y, hY, hd⟩ := exists_isRealRegular_dominant hC H₀
  let D : H := ⟨splitElement P a, split_mem P hC H₀ rfl a⟩
  obtain ⟨q, ν, hq, hv, hp, hn⟩ := exists_functional P X hC C H₀ rfl hd a D rfl c f hf hk hc
  refine ⟨H, hC, C, Y, D, ν - C.rho Y, q, hY, nilradical_le_positive P hC C H₀ rfl hY hd,
    rfl, normalizes P hC H₀ rfl D, rho_split P hC C H₀ rfl hY hd a D rfl,
    by rwa [sub_add_cancel], ?_, hq, hp, by rwa [sub_add_cancel]⟩
  apply MirrorTensor.central_eq hC hY C X.lieAction ψ _ ν q hq hp hn
  intro v
  apply mem_generalizedEigenspace.mpr
  intro z
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
  exact hs z v

end Langlands.RealReductive.JacquetTranslation
