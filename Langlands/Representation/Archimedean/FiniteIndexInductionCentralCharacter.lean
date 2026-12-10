import Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition

/-! # Prescribing a central character in finite-index Hilbert induction -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (σ : G →* (E →L[ℂ] E)) (Z : Subgroup G) (ω : Z →* ℂˣ)

/-- The common eigenspace on which the subgroup `Z` acts by the character `ω`. -/
def centralCharacterEigenspace : Submodule ℂ E :=
  ⨅ z : Z, (σ z - (ω z : ℂ) • ContinuousLinearMap.id ℂ E).ker

theorem mem_centralCharacterEigenspace (x : E) :
    x ∈ centralCharacterEigenspace σ Z ω ↔ ∀ z : Z, σ z x = (ω z : ℂ) • x := by
  simp [centralCharacterEigenspace, sub_eq_zero]

theorem isClosed_centralCharacterEigenspace :
    IsClosed (centralCharacterEigenspace σ Z ω : Set E) := by
  rw [centralCharacterEigenspace, Submodule.coe_iInf]
  exact isClosed_iInter fun z => ContinuousLinearMap.isClosed_ker _

theorem mapsTo_centralCharacterEigenspace (hZ : Z ≤ Subgroup.center G) (g : G) :
    Set.MapsTo (σ g) (centralCharacterEigenspace σ Z ω) (centralCharacterEigenspace σ Z ω) := by
  intro x hx
  have hx' := (mem_centralCharacterEigenspace σ Z ω x).mp hx
  refine (mem_centralCharacterEigenspace σ Z ω _).mpr ?_
  intro z
  have hcomm : σ z * σ g = σ g * σ z := by
    rw [← map_mul, ← map_mul]
    exact congrArg σ (Subgroup.mem_center_iff.mp (hZ z.property) g).symm
  calc
    σ z (σ g x) = σ g (σ z x) := DFunLike.congr_fun hcomm x
    _ = (ω z : ℂ) • σ g x := by rw [hx', map_smul]

variable (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "σH" => finiteIndexInducedAction H π

/-- If the inducing action agrees with `ω` on `Z ∩ H`, induction contains a nonzero
vector with central character `ω`. Averaging a vector in the identity coordinate
over the image of `Z` in `G ⧸ H` preserves its identity coordinate. -/
theorem exists_ne_zero_mem_centralCharacterEigenspace_finiteIndexInducedAction
    [Nontrivial E] (hZ : Z ≤ Subgroup.center G)
    (hω : ∀ (z : Z) (hz : (z : G) ∈ H) (x : E),
      π ⟨z, hz⟩ x = (ω z : ℂ) • x) :
    ∃ x ∈ centralCharacterEigenspace σH Z ω, x ≠ 0 := by
  classical
  let ζ := (QuotientGroup.mk' H).comp Z.subtype
  let A : Z →* (P →L[ℂ] P) :=
    { toFun := fun z => (ω z : ℂ)⁻¹ • σH (z : G)
      map_one' := by simp
      map_mul' := fun a b => ContinuousLinearMap.ext fun x => by
        simp only [Subgroup.coe_mul, map_mul, Units.val_mul, mul_inv_rev,
          smul_apply, mul_apply_eq_comp, map_smul, smul_smul] }
  have hker : ζ.ker ≤ A.ker := by
    intro z hz
    have hz' : (z : G) ∈ H := (QuotientGroup.eq_one_iff (z : G)).mp hz
    have hπ (q : Q) : finiteIndexInductionCocycle H q (z : G) = ⟨z, hz'⟩ := by
      apply Subtype.ext
      rw [coe_finiteIndexInductionCocycle_subgroup H q (⟨z, hz'⟩ : H)]
      rw [Subgroup.mem_center_iff.mp (hZ z.property) q.out, mul_assoc, mul_inv_cancel, mul_one]
    rw [MonoidHom.mem_ker]
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro q
    change (ω z : ℂ)⁻¹ • σH (z : G) x q = x q
    rw [finiteIndexInducedAction_apply, hπ, show QuotientGroup.mk' H (z : G) = 1 from hz,
      mul_one, hω, smul_smul, inv_mul_cancel₀ (Units.ne_zero (ω z)), one_smul]
  let D := Z ⧸ ζ.ker
  let a := QuotientGroup.lift ζ.ker A hker
  let : Fintype D := Fintype.ofEquiv ζ.range (QuotientGroup.quotientKerEquivRange ζ).toEquiv.symm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let y : P := PiLp.single 2 (1 : Q) v
  let x : P := ∑ d : D, a d y
  have hxone : x 1 = v := by
    change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Q => E) 1) (∑ d : D, a d y) = v
    rw [map_sum]
    change (∑ d : D, (a d y) (1 : Q)) = v
    rw [Finset.sum_eq_single (1 : D)]
    · simp [y]
    · intro d _ hd
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective d
      have hz : (QuotientGroup.mk' H) (z : G) ≠ 1 :=
        fun h => hd ((QuotientGroup.eq_one_iff z).mpr h)
      change (A z y) (1 : Q) = 0
      change (ω z : ℂ)⁻¹ • σH (z : G) y (1 : Q) = 0
      rw [finiteIndexInducedAction_apply, one_mul, PiLp.single_eq_of_ne 2 hz, map_zero, smul_zero]
    · simp
  refine ⟨x, (mem_centralCharacterEigenspace σH Z ω x).mpr fun z => ?_,
    fun hx => hv (hxone.symm.trans (congrArg (fun p : P => p (1 : Q)) hx))⟩
  let d : D := QuotientGroup.mk z
  have hfix : a d x = x := by
    change a d (∑ j : D, a j y) = ∑ j : D, a j y
    rw [map_sum]
    simp only [← mul_apply_eq_comp, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft d) (fun j => a j y)
  change (ω z : ℂ)⁻¹ • σH (z : G) x = x at hfix
  have h := congrArg (fun u : P => (ω z : ℂ) • u) hfix
  rwa [smul_smul, mul_inv_cancel₀ (Units.ne_zero (ω z)), one_smul] at h

variable [CompleteSpace E]

/-- Some irreducible unitary constituent of the induction has central character `ω`
if the inducing action has this central character on `Z ∩ H`. -/
theorem exists_irreducible_finiteIndexInducedAction_of_centralCharacter
    (hunit : ∀ h x y, ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) (hZ : Z ≤ Subgroup.center G)
    (hω : ∀ (z : Z) (hz : (z : G) ∈ H) (x : E),
      π ⟨z, hz⟩ x = (ω z : ℂ) • x) :
    ∃ (M : Submodule ℂ P) (_ : IsClosed (M : Set P))
      (hM : ∀ (g : G) (x : M), σH g x ∈ M),
      IsTopologicallyIrreducible (invariantSubmoduleRepresentation σH M hM) ∧
      ∀ (z : Z) (x : M), σH z (x : P) = (ω z : ℂ) • (x : P) := by
  classical
  let : Nontrivial E := hirr.1
  let W := centralCharacterEigenspace σH Z ω
  obtain ⟨x, hx, hx0⟩ :=
    exists_ne_zero_mem_centralCharacterEigenspace_finiteIndexInducedAction Z ω H π hZ hω
  obtain ⟨s, hs, -, hsup⟩ := exists_finiteOrthogonalIrreducibleDecomposition_of_no_strictMono
    σH (inner_finiteIndexInducedAction H π hunit)
    (not_strictMono_finiteIndexInducedAction H π hunit hirr) W
    (isClosed_centralCharacterEigenspace σH Z ω)
    (fun g _ hx => mapsTo_centralCharacterEigenspace σH Z ω hZ g hx)
  have hne : s.Nonempty := by
    by_contra! h
    rw [h, Finset.sup_empty] at hsup
    have hxW : x ∈ W := hx
    rw [← hsup, Submodule.mem_bot] at hxW
    exact hx0 hxW
  obtain ⟨M, hMs⟩ := hne
  obtain ⟨hclosed, hM, hMirr⟩ := hs M hMs
  have hle : M ≤ W := hsup ▸ Finset.le_sup (f := id) hMs
  exact ⟨M, hclosed, hM, hMirr, fun z x =>
    (mem_centralCharacterEigenspace σH Z ω x).mp (hle x.property) z⟩

end Langlands.Archimedean
