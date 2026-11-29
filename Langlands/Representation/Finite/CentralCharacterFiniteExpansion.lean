import Langlands.Representation.Category.NoetherianClosure
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Finite.CentralCharacterExpansion
import Langlands.Representation.Finite.CentralCharacterLevel
import Langlands.Representation.Twist.SmoothProof
import Langlands.Representation.Twist.SubquotientProof

/-! # Expansion at a finite level with prescribed central character -/

noncomputable section

namespace Langlands.FiniteRep

open CharacterCompleteness Classification VirtualCharacter

universe uA uG uW

variable {A : Type uA} {G : Type uG} [Group A] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- Finite expansion in bounded, locally constant traces of irreducible smooth
representations with a prescribed scalar character. -/
def HasFiniteCentralCharacterExpansion (i : A →* G) (ω : A →* ℂˣ) (f : G → ℂ) : Prop :=
  ∃ (J : Type (max 1 uG)) (_ : Fintype J) (B : J → SmoothRep.{0,uG,uW} ℂ G) (c : J → ℂ),
    (∀ j, FiniteDimensional ℂ (B j) ∧ (B j).representation.IsIrreducible ∧
      HasScalarCharacter (B j).representation i ω) ∧
    (∀ j, IsLocallyConstant (fun g => LinearMap.trace ℂ (B j) ((B j).representation g))) ∧
    (∀ j, ∃ M : ℝ, ∀ g, ‖LinearMap.trace ℂ (B j) ((B j).representation g)‖ ≤ M) ∧
    ∀ g, f g = ∑ j, c j * LinearMap.trace ℂ (B j) ((B j).representation g)

/-- Let `i : A →* G` have central image, and let `U` be open normal with `i.range ⊔ U` of
finite index. An `ω`-covariant class function invariant under right multiplication by `U`
has a finite character expansion if there is a locally constant unitary character `χ` of
`G` trivial on `U` for which `ω * χ.comp i` has finite image. All terms act by the original
scalar character and their traces are bounded and locally constant. -/
theorem exists_centralCharacterFiniteExpansion (i : A →* G)
    (hi : ∀ z, i z ∈ Subgroup.center G) (ω : A →* ℂˣ)
    (U : Subgroup G) [U.Normal] [(i.range ⊔ U).FiniteIndex] (hU : IsOpen (U : Set G))
    (f : G → ℂ) (hω : ∀ z g, f (i z * g) = (ω z : ℂ) * f g)
    (hconj : ∀ a g, f (a⁻¹ * g * a) = f g)
    (hcoset : ∀ g u, u ∈ U → f (g * u) = f g)
    (χ : G →* ℂˣ) (hχ : IsLocallyConstant χ) (hχU : ∀ u ∈ U, χ u = 1)
    (hχunit : ∀ g, ‖(χ g : ℂ)‖ = 1) (hfinite : (Set.range (ω * χ.comp i)).Finite) :
    HasFiniteCentralCharacterExpansion.{uA, uG, uW} i ω f := by
  classical
  let ω' := ω * χ.comp i
  let f' : G → ℂ := fun g => (χ g : ℂ) * f g
  have hf'ω : ∀ z g, f' (i z * g) = (ω' z : ℂ) * f' g := by
    intro z g
    simp only [f', ω', MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, Units.val_mul, hω]
    ring
  have hf'U : ∀ g u, u ∈ U → f' (g * u) = f' g := by
    intro g u hu
    simp [f', map_mul, hχU u hu, hcoset _ _ hu]
  have hf'conj (a g : G) : f' (a⁻¹ * g * a) = f' g := by
    have h : χ (a⁻¹ * g * a) = χ g := by simp [mul_comm]
    simp only [f', h, hconj]
  let K := centralCharacterLevel i ω' U
  let : K.Normal := centralCharacterLevel_normal i hi ω' U
  let : K.FiniteIndex := finiteIndex_centralCharacterLevel i hi ω' hfinite U
  have hK : IsOpen (K : Set G) := isOpen_centralCharacterLevel i ω' U hU
  let Q := G ⧸ K
  let : Fintype Q := Fintype.ofFinite Q
  let : DiscreteTopology Q := QuotientGroup.discreteTopology hK
  let q : G →* Q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  have hqcont : Continuous q := QuotientGroup.continuous_mk
  let fQ : Q → ℂ := descendCentralCovariantFunction i hi ω' U f' hf'ω hf'U
  have hfQ (g : G) : fQ (q g) = f' g := rfl
  have hcQ (g a : Q) : fQ (a * g * a⁻¹) = fQ g := by
    obtain ⟨g, rfl⟩ := hq g
    obtain ⟨a, rfl⟩ := hq a
    rw [← map_inv, ← map_mul, ← map_mul, hfQ, hfQ]
    simpa using hf'conj a⁻¹ g
  have hcen (z : A) : q (i z) ∈ Subgroup.center Q := by
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨g, rfl⟩ := hq g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hi z) g]
  have hcovQ : fQ ∈ centralCovariantFunctions (q.comp i) ω' := by
    intro z g
    obtain ⟨g, rfl⟩ := hq g
    change fQ (q (i z) * q g) = (ω' z : ℂ) * fQ (q g)
    rw [← map_mul, hfQ, hfQ, hf'ω]
  let : Finite (IrreducibleClass Q) := finite_irreducibleClass
  let : Fintype (IrreducibleClass Q) := Fintype.ofFinite _
  let cQ (a : IrreducibleClass Q) := pairing (character a.1) fQ
  let J := {a : IrreducibleClass Q // cQ a ≠ 0}
  let : Fintype J := Fintype.ofFinite J
  let ρ₀ (j : J) := (rep j.1).ρ.comp q
  let ρ₁ (j : J) := twist χ⁻¹ (ρ₀ j)
  let ρ (j : J) := universeLiftRepresentation.{uW} (ρ₁ j)
  have hρ₀ (j : J) : IsSmooth (ρ₀ j) := by
    intro v
    refine ⟨⟨K, hK⟩, fun k => ?_⟩
    change (rep j.1).ρ (q (k : G)) v = v
    have hk : q (k : G) = 1 := (QuotientGroup.eq_one_iff (k : G)).mpr k.property
    rw [hk, map_one, Module.End.one_apply]
  have hχinv : IsLocallyConstant (χ⁻¹ : G →* ℂˣ) := hχ.comp Inv.inv
  have hker : IsOpen (((χ⁻¹ : G →* ℂˣ).ker : Subgroup G) : Set G) := hχinv.isOpen_fiber 1
  have hs (j : J) : IsSmooth (ρ j) :=
    (isSmooth_universeLift_iff _).mpr ((isSmooth_twist_iff _ _ hker).mpr (hρ₀ j))
  let B (j : J) : SmoothRep.{0,uG,uW} ℂ G := SmoothRep.of (ρ j) (hs j)
  have hirr (j : J) : (ρ j).IsIrreducible := by
    apply (isIrreducible_universeLift_iff (ρ₁ j)).mpr
    apply (isIrreducible_twist_iff _ _).mpr
    rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
    apply (NoetherianRepresentation.compSubmoduleOrderIso (rep j.1).ρ q hq).isSimpleOrder_iff.mp
    rw [← isSimpleModule_iff, ← Representation.irreducible_iff_isSimpleModule_asModule]
    exact isIrreducible_rep j.1
  have hscalar (j : J) : HasScalarCharacter (ρ j) i ω := by
    have h₀ := hasScalarCharacter_of_pairing_ne_zero (q.comp i) hcen ω' fQ hcovQ j.1 j.2
    intro z v
    apply ULift.ext
    change ((χ (i z))⁻¹ : ℂˣ).val • (rep j.1).ρ (q (i z)) v.down = (ω z : ℂ) • v.down
    have hz := h₀ z v.down
    change (rep j.1).ρ (q (i z)) v.down = (ω' z : ℂ) • v.down at hz
    rw [hz, smul_smul]
    congr 1
    simp only [ω', MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
      Units.val_inv_eq_inv_val]
    rw [mul_comm (ω z : ℂ), inv_mul_cancel_left₀ (Units.ne_zero (χ (i z)))]
  have htrace (j : J) (g : G) : LinearMap.trace ℂ (B j) ((B j).representation g) =
      (χ g : ℂ)⁻¹ * (rep j.1).character (q g) := by
    let : FiniteDimensional ℂ (ULift.{uW} (rep j.1)) :=
      LinearEquiv.finiteDimensional (ULift.moduleEquiv.symm : (rep j.1) ≃ₗ[ℂ] _)
    have h := congrFun (Representation.char_iso (universeLiftEquiv.{uW} (ρ₁ j))) g
    change (ρ₁ j).character g = _ at h
    change (ρ j).character g = _
    rw [← h]
    change LinearMap.trace ℂ (rep j.1) (((χ g)⁻¹ : ℂˣ).val • (rep j.1).ρ (q g)) = _
    rw [map_smul, smul_eq_mul, Units.val_inv_eq_inv_val]
    rfl
  refine ⟨J, inferInstance, B, fun j => cQ j.1, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · exact ⟨LinearEquiv.finiteDimensional (ULift.moduleEquiv.symm : (rep j.1) ≃ₗ[ℂ] (B j)),
      hirr j, hscalar j⟩
  · have hloc := (IsLocallyConstant.of_discrete (rep j.1).character).comp_continuous hqcont
    rw [show (fun g => LinearMap.trace ℂ (B j) ((B j).representation g)) = _ from funext (htrace j)]
    exact (hχ.comp fun v : ℂˣ => (v : ℂ)⁻¹).comp₂ hloc (· * ·)
  · obtain ⟨M, hM⟩ := (Set.finite_range (fun g : Q => ‖(rep j.1).character g‖)).bddAbove
    refine ⟨M, fun g => ?_⟩
    rw [htrace, norm_mul, norm_inv, hχunit, inv_one, one_mul]
    exact hM ⟨q g, rfl⟩
  · intro g
    have he := congrFun (eq_sum_pairing_smul fQ hcQ) (q g)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    change (χ g : ℂ) * f g = ∑ a : IrreducibleClass Q, cQ a * character a.1 (q g) at he
    calc
      f g = (χ g : ℂ)⁻¹ * ((χ g : ℂ) * f g) :=
        (inv_mul_cancel_left₀ (Units.ne_zero (χ g)) _).symm
      _ = ∑ a : IrreducibleClass Q, (χ g : ℂ)⁻¹ * (cQ a * character a.1 (q g)) := by
        rw [he, Finset.mul_sum]
      _ = ∑ a ∈ Finset.univ.filter (fun a => cQ a ≠ 0),
          (χ g : ℂ)⁻¹ * (cQ a * character a.1 (q g)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a _ ha
        have hz : cQ a = 0 := by simpa using ha
        simp only [hz, zero_mul, mul_zero]
      _ = ∑ j : J, cQ j.1 * LinearMap.trace ℂ (B j) ((B j).representation g) := by
        rw [Finset.sum_subtype (p := fun a => cQ a ≠ 0) (Finset.univ.filter _) (by simp)]
        apply Finset.sum_congr rfl
        intro j _
        rw [htrace, character_val]
        ring

end Langlands.FiniteRep
