import Langlands.Representation.Archimedean.RealLeviDuality
import Langlands.Shimura.Unitary.HarrisUnitaryDefiniteCoordinate
import Langlands.Shimura.Unitary.UnitaryDefiniteDifferential
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! # Highest weights of the definite Harris unitary coefficient factors -/

noncomputable section

open Langlands.Archimedean Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary
set_option hygiene false in
local notation "Kc" => harrisFactorComplement n d
set_option hygiene false in
local notation "D" => (compactInvolution n).unitary
set_option hygiene false in
local notation "J" => {i : I // i ≠ d}

section Coordinates

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ G₀ W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

private theorem exists_complementCoordinate (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirr : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M) {w : W} (hw : w ≠ 0) :
    ∃ q : W →ₗ[ℂ] M.toSubmodule, q w ≠ 0 ∧
      ∀ (c : Kc) (v : W), q (ξK c.val v) = M.toRepresentation c (q v) := by
  let E := (TensorProduct.comm ℂ (harrisFactorMultiplicity M) M.toSubmodule).trans
    (harrisFactorEvaluationEquiv M hξ hirr hM)
  have hE_tmul (f : harrisFactorMultiplicity M) (m : M.toSubmodule) : E (f ⊗ₜ m) = f m := by
    change harrisFactorEvaluation M (TensorProduct.comm ℂ _ _ (f ⊗ₜ m)) = f m
    rw [TensorProduct.comm_tmul, harrisFactorEvaluation_tmul]
  have hE (c : Kc) (t : harrisFactorMultiplicity M ⊗[ℂ] M.toSubmodule) :
      E ((M.toRepresentation c).lTensor (harrisFactorMultiplicity M) t) = ξK c.val (E t) := by
    induction t using TensorProduct.inductionOn with
    | tmul f m =>
      rw [LinearMap.lTensor_tmul, hE_tmul, hE_tmul]
      exact Representation.IntertwiningMap.isIntertwining _ _ f c m
    | add x y hx hy =>
      simp only [map_add, hx, hy]
  obtain ⟨φ, hφ, hφ_nat⟩ :=
    exists_tensorCoordinate_ne_zero ((LinearEquiv.map_ne_zero_iff E.symm).mpr hw)
  refine ⟨φ ∘ₗ E.symm.toLinearMap, hφ, fun c v => ?_⟩
  change φ (E.symm (ξK c.val v)) = M.toRepresentation c (φ (E.symm v))
  rw [← hφ_nat]
  congr 1
  apply E.injective
  rw [LinearEquiv.apply_symm_apply, hE, LinearEquiv.apply_symm_apply]

variable {τ : J → FDRep ℂ D} {T : (⨂[ℂ] j, (τ j : Type)) ≃ₗ[ℂ] M.toSubmodule}

omit [Fintype I] [FiniteDimensional ℂ W] in
set_option maxHeartbeats 600000 in
private theorem exists_definiteTensorCoordinate
    (hT : ∀ c : Kc, T.conj (PiTensorProduct.map
      fun j => (τ j).ρ (harrisCompactCoordinates c j)) = M.toRepresentation c)
    (i : J) {m : M.toSubmodule} (hm : m ≠ 0) :
    ∃ p : M.toSubmodule →ₗ[ℂ] (τ i : Type), p m ≠ 0 ∧
      ∀ (u : D) (v : M.toSubmodule),
        p (M.toRepresentation (harrisDefiniteFactorInclusion i u) v) = (τ i).ρ u (p v) := by
  let A := ⨂[ℂ] j : ({i}ᶜ : Set J), (τ j : Type)
  let E : (⨂[ℂ] j, (τ j : Type)) ≃ₗ[ℂ] (A ⊗[ℂ] (τ i : Type)) :=
    PiTensorProduct.equivPiTensorComplSingletonTensor ℂ (fun j => (τ j : Type)) i
  let F (u : D) : Module.End ℂ (⨂[ℂ] j, (τ j : Type)) :=
    PiTensorProduct.map fun j => (τ j).ρ (Pi.mulSingle (M := fun _ : J => D) i u j)
  have hsplit (x : ∀ j, (τ j : Type)) : E (PiTensorProduct.tprod ℂ x) =
      (⨂ₜ[ℂ] j : ({i}ᶜ : Set J), x j) ⊗ₜ x i :=
    PiTensorProduct.equivPiTensorComplSingletonTensor_tprod ℂ (fun j => (τ j : Type)) i x
  have hT_symm (u : D) (v : M.toSubmodule) :
      T.symm (M.toRepresentation (harrisDefiniteFactorInclusion i u) v) = F u (T.symm v) := by
    apply T.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearMap.congr_fun (hT (harrisDefiniteFactorInclusion i u)) v
    rw [LinearEquiv.conj_apply_apply, harrisCompactCoordinates_definiteInclusion] at h
    exact h.symm
  have hE (u : D) :
      E.toLinearMap ∘ₗ F u = ((τ i).ρ u).lTensor A ∘ₗ E.toLinearMap := by
    apply PiTensorProduct.ext
    refine MultilinearMap.ext fun x => ?_
    change E (F u (PiTensorProduct.tprod ℂ x)) =
      ((τ i).ρ u).lTensor A (E (PiTensorProduct.tprod ℂ x))
    have hx : (fun j : ({i}ᶜ : Set J) =>
        (τ j).ρ (Pi.mulSingle (M := fun _ : J => D) i u (j : J)) (x j)) =
        (fun j : ({i}ᶜ : Set J) => x j) := by
      funext j
      have hj : (j : J) ≠ i := j.property
      rw [Pi.mulSingle_eq_of_ne hj, map_one, Module.End.one_apply]
    simp only [F, PiTensorProduct.map_tprod, hsplit, LinearMap.lTensor_tmul,
      Pi.mulSingle_eq_same, hx]
  obtain ⟨φ, hφ, hφ_nat⟩ := exists_tensorCoordinate_ne_zero
    ((LinearEquiv.map_ne_zero_iff E).mpr ((LinearEquiv.map_ne_zero_iff T.symm).mpr hm))
  refine ⟨φ ∘ₗ E.toLinearMap ∘ₗ T.symm.toLinearMap, hφ, fun u v => ?_⟩
  change φ (E (T.symm (M.toRepresentation (harrisDefiniteFactorInclusion i u) v))) =
    (τ i).ρ u (φ (E (T.symm v)))
  rw [hT_symm]
  have h := LinearMap.congr_fun (hE u) (T.symm v)
  change E (F u (T.symm v)) = ((τ i).ρ u).lTensor A (E (T.symm v)) at h
  rw [h, hφ_nat]

end Coordinates

section Differential

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {ρW : Representation ℂ D W} {ρV : Representation ℂ D V}
  {ξW : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W}

private theorem ker_lieStable_of_definiteIntertwiner
    (hξW : IsUnitaryDifferential (compactInvolution n) ρW ξW)
    (p : W →ₗ[ℂ] V)
    (hpK : ∀ (u : D) (w : W), p (ρW u w) = ρV u (p w)) :
    ∀ X : HarrisUnitaryLieAlgebra n Unit, p.ker ≤ p.ker.comap (ξW X) := by
  have hK (u : D) (w : W) (hw : w ∈ p.ker) : ρW u w ∈ p.ker := by
    rw [LinearMap.mem_ker, hpK, LinearMap.mem_ker.mp hw, map_zero]
  exact fun X _ hw => hξW.lie_mem hK X hw

/-- The Lie action transported to a quotient of a definite unitary group representation. -/
def definiteQuotientLie
    (hξW : IsUnitaryDifferential (compactInvolution n) ρW ξW)
    (p : W →ₗ[ℂ] V) (hp : Function.Surjective p)
    (hpK : ∀ (u : D) (w : W), p (ρW u w) = ρV u (p w)) :
    HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (p.quotKerEquivOfSurjective hp).lieConj.toLieHom.comp
    (RealLeviDuality.quotLie ξW p.ker (ker_lieStable_of_definiteIntertwiner hξW p hpK))

private theorem exists_definiteQuotientDifferential
    (hξW : IsUnitaryDifferential (compactInvolution n) ρW ξW)
    (p : W →ₗ[ℂ] V) (hp : Function.Surjective p)
    (hpK : ∀ (u : D) (w : W), p (ρW u w) = ρV u (p w)) :
    ∃ ξV : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V,
      IsUnitaryDifferential (compactInvolution n) ρV ξV ∧
      ∀ X w, p (ξW X w) = ξV X (p w) := by
  let hLie := ker_lieStable_of_definiteIntertwiner hξW p hpK
  let E := p.quotKerEquivOfSurjective hp
  let ξV := definiteQuotientLie hξW p hp hpK
  have hpLie (X : HarrisUnitaryLieAlgebra n Unit) (w : W) : p (ξW X w) = ξV X (p w) := by
    have h (v : W) : E (Submodule.Quotient.mk v) = p v :=
      p.quotKerEquivOfSurjective_apply_mk hp v
    change p (ξW X w) = E (RealLeviDuality.quotLie ξW p.ker hLie X (E.symm (p w)))
    rw [← h w, LinearEquiv.symm_apply_apply, RealLeviDuality.quotLie_mk, h]
  refine ⟨ξV, ?_, hpLie⟩
  intro γ X hγ v ℓ
  obtain ⟨w, rfl⟩ := hp v
  have h := hξW γ X hγ w (ℓ ∘ₗ p)
  simpa only [LinearMap.comp_apply, hpK, hpLie] using h

private theorem isIrreducibleLieRepresentation_of_definite
    [FiniteDimensional ℂ V] [ρV.IsIrreducible] [Nontrivial V]
    {ξV : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hξV : IsUnitaryDifferential (compactInvolution n) ρV ξV) :
    IsIrreducibleLieRepresentation ξV := by
  refine ⟨inferInstance, fun U hU => ?_⟩
  let U' : Subrepresentation ρV := ⟨U, fun u _ hv => hξV.group_mem hU u hv⟩
  rcases (inferInstance : ρV.IsIrreducible).eq_bot_or_eq_top U' with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

end Differential

section HighestWeight

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  {η : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ V}

private theorem isHarrisUnitaryHighestWeight_of_definiteQuotient (j : I)
    {κ : I → Fin n → ℤ} {w : W} (p : W →ₗ[ℂ] V) (hp : p w ≠ 0)
    (hpLie : ∀ X v, p (ξ (harrisFactorLieInclusion n j X) v) = η X (p v))
    (hup : ∀ X : HarrisUnitaryLieAlgebra n I,
      (∀ i a b, b ≤ a → X.matrices i a b = 0) → ξ X w = 0)
    (hdiag : ∀ X : HarrisUnitaryLieAlgebra n I,
      (∀ i a b, a ≠ b → X.matrices i a b = 0) →
        ξ X w = (∑ i, ∑ k, (κ i k : ℂ) * X.matrices i k k) • w) :
    IsHarrisUnitaryHighestWeight η (fun _ => κ j) := by
  have hincl_zero (X : HarrisUnitaryLieAlgebra n Unit) (i : I) (hi : i ≠ j) :
      (harrisFactorLieInclusion n j X).matrices i = 0 := by
    rw [harrisFactorLieInclusion_matrices, Pi.single_eq_of_ne hi]
  have hincl (X : HarrisUnitaryLieAlgebra n Unit) {P : Fin n → Fin n → Prop}
      (hX : ∀ (u : Unit) a b, P a b → X.matrices u a b = 0) :
      ∀ i a b, P a b → (harrisFactorLieInclusion n j X).matrices i a b = 0 := by
    intro i a b hab
    by_cases hi : i = j
    · subst i
      rw [harrisFactorLieInclusion_matrices, Pi.single_eq_same]
      exact hX () a b hab
    · rw [hincl_zero X i hi, Matrix.zero_apply]
  refine ⟨p w, hp, fun X hX => ?_, fun X hX => ?_⟩
  · rw [← hpLie, hup _ (hincl X (P := fun a b => b ≤ a) hX), map_zero]
  · rw [← hpLie, hdiag _ (hincl X (P := fun a b => a ≠ b) hX), map_smul]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hincl_zero X i hi])
      (fun h => absurd (Finset.mem_univ j) h)]
    simp [harrisFactorLieInclusion_matrices]

end HighestWeight

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ G₀ W}
  {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

set_option maxHeartbeats 600000 in
/-- Each irreducible definite tensor factor of a Harris coefficient type has an
irreducible differential of the corresponding ambient highest weight. -/
theorem exists_harrisDefiniteCoefficient
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (hirr : IsIrreducibleLieRepresentation ξ)
    (hM : IsAtom M) {κ : I → Fin n → ℤ} (hκ : IsHarrisUnitaryHighestWeight ξ κ)
    {τ : J → FDRep ℂ D} (hτ : ∀ i, Representation.IsIrreducible (τ i).ρ)
    {T : (⨂[ℂ] j, (τ j : Type)) ≃ₗ[ℂ] M.toSubmodule}
    (hT : ∀ c : Kc, T.conj (PiTensorProduct.map
      fun j => (τ j).ρ (harrisCompactCoordinates c j)) = M.toRepresentation c)
    (i : J) :
    ∃ η : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (τ i : Type),
      IsIrreducibleLieRepresentation η ∧ IsHarrisUnitaryHighestWeight η (fun _ => κ i) ∧
      IsUnitaryDifferential (compactInvolution n) (τ i).ρ η := by
  obtain ⟨w, hw, hup, hdiag⟩ := hκ
  obtain ⟨q, hq, hqK⟩ := exists_complementCoordinate M hξ hirr hM hw
  obtain ⟨r, hr, hrK⟩ := exists_definiteTensorCoordinate M hT i hq
  let p := r ∘ₗ q
  have hp : p w ≠ 0 := hr
  let ρW := ξK.comp ((harrisFactorComplement n d).subtype.comp (harrisDefiniteFactorInclusion i))
  have hpK (u : D) (v : W) : p (ρW u v) = (τ i).ρ u (p v) := by
    change r (q (ξK (harrisDefiniteFactorInclusion i u).val v)) = (τ i).ρ u (r (q v))
    rw [hqK, hrK]
  let p' := p.intertwiningMap_of_isIntertwiningMap ρW (τ i).ρ hpK
  let : Representation.IsIrreducible (τ i).ρ := hτ i
  have hsurj : Function.Surjective p := by
    rcases Representation.IsIrreducible.surjective_or_eq_zero p' with h | h
    · exact h
    · exact (hp (by
        change p' w = 0
        rw [h, Representation.IntertwiningMap.coe_zero, Pi.zero_apply])).elim
  obtain ⟨η, hη, hpLie⟩ := exists_definiteQuotientDifferential (hξ.definiteFactor i) p hsurj hpK
  have : Nontrivial (τ i : Type) := ⟨⟨p w, 0, hp⟩⟩
  exact ⟨η, isIrreducibleLieRepresentation_of_definite hη,
    isHarrisUnitaryHighestWeight_of_definiteQuotient (i : I) p hp hpLie hup hdiag, hη⟩

end Langlands.Shimura
