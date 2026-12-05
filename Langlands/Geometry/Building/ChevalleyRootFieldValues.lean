import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.Geometry.Building.ChevalleyRootJumpsProof
import Langlands.GroupScheme.Rational.RootPartnerFields

/-! # Values in the root fields of a quasi-split group -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.SU3Root Langlands.FieldTheory

namespace Langlands.Geometry.Building

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hH : HenselianLocalRing v.valuationSubring)

local notation "b" => algebraBaseMap k K
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) j
local notation "Φ" => roots (T := T_K) (G := G_K) j_K
local notation "F" => rootOrbitField k K j
local notation "ω" => henselianSeparableAddValuation v hH K

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

attribute [local instance] rootsGaloisAction

omit [IsGalois k K] in
private theorem mem_fixingSubgroup_smul_iff (σ τ : K ≃ₐ[k] K) (β : Φ) :
    τ ∈ (F (σ • β)).fixingSubgroup ↔ σ⁻¹ * τ * σ ∈ (F β).fixingSubgroup := by
  simp only [RootPartnerFields.fixingSubgroup_rootOrbitField, MulAction.mem_stabilizer_iff,
    mul_smul]
  constructor
  · intro h
    rw [h, inv_smul_smul]
  · intro h
    simpa only [smul_inv_smul] using congrArg (fun r : Φ => σ • r) h

omit [FiniteDimensional k K] [IsGalois k K] in
private theorem galois_apply_conj (σ τ : K ≃ₐ[k] K) (x : K) :
    τ (σ x) = σ ((σ⁻¹ * τ * σ) x) := by
  change (τ * σ) x = (σ * (σ⁻¹ * τ * σ)) x
  rw [← mul_assoc, ← mul_assoc σ σ⁻¹ τ, mul_inv_cancel, one_mul]

private theorem galois_apply_mem_rootOrbitField (σ : K ≃ₐ[k] K) {β : Φ} {x : K}
    (hx : x ∈ F β) : σ x ∈ F (σ • β) := by
  rw [← IsGalois.fixedField_fixingSubgroup (F (σ • β)), IntermediateField.mem_fixedField_iff]
  intro τ hτ
  rw [galois_apply_conj σ τ,
    (IntermediateField.mem_fixingSubgroup_iff (F β) _).mp
      ((mem_fixingSubgroup_smul_iff j σ τ β).mp hτ) x hx]

omit [FiniteDimensional k K] in
private theorem henselianValuation_coe_rootOrbitField (β : Φ) (x : F β) :
    henselianSeparableAddValuation v hH (F β) x = ω (x : K) :=
  (henselianSeparableAddValuation_algHom v hH K (F β).val x).symm

private theorem henselianValueSet_rootOrbitField_smul (σ : K ≃ₐ[k] K) (β : Φ) :
    realValueSet (henselianSeparableAddValuation v hH (F (σ • β))) =
      realValueSet (henselianSeparableAddValuation v hH (F β)) := by
  have forward (τ : K ≃ₐ[k] K) (γ : Φ) {r : ℝ}
      (hr : r ∈ realValueSet (henselianSeparableAddValuation v hH (F γ))) :
      r ∈ realValueSet (henselianSeparableAddValuation v hH (F (τ • γ))) := by
    obtain ⟨x, hx⟩ := hr
    refine ⟨⟨τ x, galois_apply_mem_rootOrbitField j τ x.property⟩, ?_⟩
    rw [henselianValuation_coe_rootOrbitField, Subtype.coe_mk,
      henselianSeparableAddValuation_invariant, ← henselianValuation_coe_rootOrbitField j hH γ]
    exact hx
  refine Set.Subset.antisymm (fun r hr => ?_) (fun _ hr => forward σ β hr)
  have he : σ⁻¹ • (σ • β) = β := inv_smul_smul σ β
  exact he ▸ forward σ⁻¹ (σ • β) hr

private theorem le_of_pos_mem_valueLattice {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdc : d ∈ valueLattice c) : c ≤ d := by
  obtain ⟨n, rfl⟩ := hdc
  have hn : (0 : ℝ) < n := pos_of_mul_pos_left hd hc.le
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnZ
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnR hc.le

/-- The positive generator of the prolonged value group is constant on a Galois orbit. -/
theorem henselianValueStep_rootOrbitField_smul (hv : Function.Surjective v)
    (σ : K ≃ₐ[k] K) (β : Φ) :
    henselianValueStep hv hH (F (σ • β)) = henselianValueStep hv hH (F β) := by
  obtain ⟨hc, hLc⟩ := henselianValueStep_spec hv hH (F (σ • β))
  obtain ⟨hd, hLd⟩ := henselianValueStep_spec hv hH (F β)
  have hL := henselianValueSet_rootOrbitField_smul j hH σ β
  rw [hLc, hLd] at hL
  have hcc : henselianValueStep hv hH (F (σ • β)) ∈
      valueLattice (henselianValueStep hv hH (F (σ • β))) := ⟨1, by simp⟩
  have hdd : henselianValueStep hv hH (F β) ∈ valueLattice (henselianValueStep hv hH (F β)) :=
    ⟨1, by simp⟩
  exact le_antisymm (le_of_pos_mem_valueLattice hc hd (hL.symm ▸ hdd))
    (le_of_pos_mem_valueLattice hd hc (hL ▸ hcc))

private def rootFieldTraceOneValues (β γ : Φ) : Set ℝ :=
  {t | ∃ x : K, x ∈ F β ∧
    (∀ σ : K ≃ₐ[k] K, σ ∈ (F γ).fixingSubgroup → σ ∉ (F β).fixingSubgroup → x + σ x = 1) ∧
    ω x = (t : WithTop ℝ)}

/-- The trace-one correction computed in the splitting field using the two root stabilizers. -/
def rootFieldMu (β γ : Φ) : ℝ :=
  sSup (rootFieldTraceOneValues j hH β γ)

/-- Simultaneous Galois transport of the two roots preserves the trace-one correction. -/
theorem rootFieldMu_smul (σ : K ≃ₐ[k] K) (β γ : Φ) :
    rootFieldMu j hH (σ • β) (σ • γ) = rootFieldMu j hH β γ := by
  have forward (τ : K ≃ₐ[k] K) (β γ : Φ) :
      rootFieldTraceOneValues j hH β γ ⊆ rootFieldTraceOneValues j hH (τ • β) (τ • γ) := by
    rintro r ⟨x, hx, htrace, hval⟩
    refine ⟨τ x, galois_apply_mem_rootOrbitField j τ hx, ?_,
      (henselianSeparableAddValuation_invariant v hH K τ x).trans hval⟩
    intro ρ hργ hρβ
    rw [galois_apply_conj τ ρ, ← map_add,
      htrace _ ((mem_fixingSubgroup_smul_iff j τ ρ γ).mp hργ)
        ((mem_fixingSubgroup_smul_iff j τ ρ β).not.mp hρβ), map_one]
  have h : rootFieldTraceOneValues j hH (σ • β) (σ • γ) =
      rootFieldTraceOneValues j hH β γ := by
    refine Set.Subset.antisymm ?_ (forward σ β γ)
    simpa only [inv_smul_smul] using forward σ⁻¹ (σ • β) (σ • γ)
  exact congrArg sSup h

/-- For a quadratic root-field tower the ambient trace-one condition is precisely the
condition for quadratic conjugation inside the larger root field. -/
theorem rootFieldMu_eq_quadraticMu (β γ : Φ) [Algebra (F γ) (F β)]
    [IsScalarTower (F γ) (F β) K] [Algebra.IsQuadraticExtension (F γ) (F β)]
    [Algebra.IsSeparable (F γ) (F β)] :
    rootFieldMu j hH β γ =
      SU3Root.mu (F γ) (F β) (henselianSeparableAddValuation v hH (F β)) := by
  unfold rootFieldMu SU3Root.mu
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, htrace, hval⟩
    obtain ⟨σ, hσγ, hσβ⟩ := Langlands.Algebra.QuadraticFixedFields.exists_mem_not_mem (F γ) (F β)
      (Langlands.Algebra.QuadraticFixedFields.relIndex_eq_two (F γ) (F β))
    refine ⟨⟨x, hx⟩, Subtype.ext ?_, ?_⟩
    · change x + (conjugation (F γ) (F β) ⟨x, hx⟩ : K) = 1
      rw [Langlands.Algebra.QuadraticFixedFields.conjugation_apply (F γ) (F β) hσγ hσβ]
      exact htrace σ hσγ hσβ
    · rw [henselianValuation_coe_rootOrbitField]
      exact hval
  · rintro ⟨x, htrace, hval⟩
    refine ⟨x, x.property, ?_, (henselianValuation_coe_rootOrbitField j hH β x).symm.trans hval⟩
    intro σ hσγ hσβ
    rw [← Langlands.Algebra.QuadraticFixedFields.conjugation_apply (F γ) (F β) hσγ hσβ x]
    exact congrArg Subtype.val htrace

local notation "ω[" r "]" => henselianSeparableAddValuation v hH (F r)
local notation "step[" h "," r "]" => henselianValueStep h hH (F r)

/-- In a quadratic root-field tower, equality of value steps detects the index-one
case of the adjusted double-root jump formula. -/
theorem quadraticChevalleyJumps_rootOrbitFields (hv : Function.Surjective v) (β γ : Φ)
    [Algebra (F γ) (F β)] [IsScalarTower (F γ) (F β) K]
    [Algebra.IsQuadraticExtension (F γ) (F β)] [Algebra.IsSeparable (F γ) (F β)] :
    adjustedMultipliableJumpValues (E := F γ) ω[β] = valueLattice (step[hv, β] / 2) ∧
      adjustedQuotientJumpValues (E := F γ) ω[β] = valueLattice step[hv, β] ∧
      adjustedDoubleJumpValues (E := F γ) ω[β] =
        if step[hv, γ] = step[hv, β] then valueLattice step[hv, β]
        else Set.range (fun n : ℤ => (2 * n + 1) * step[hv, β]) := by
  let : IsScalarTower k (F γ) (F β) :=
    Langlands.Algebra.QuadraticFixedFields.isScalarTower_base (F γ) (F β)
  obtain ⟨e, he, hstep⟩ := exists_quadraticRootFieldRamificationIndex hv hH (F γ) (F β)
  have hβ := henselianValueStep_spec hv hH (F β)
  have hinv (x : F β) : ω[β] (conjugation (F γ) (F β) x) = ω[β] x :=
    henselianSeparableAddValuation_invariant v hH (F β)
      ((conjugation (F γ) (F β)).restrictScalars k) x
  have hbase : quadraticBaseValueSet (E := F γ) ω[β] =
      valueLattice ((e : ℝ) * step[hv, β]) := by
    rw [quadraticBaseValueSet_eq hv hH (F γ) (F β), ← hstep]
  obtain ⟨hfull, hquot, hdouble⟩ :=
    quadraticChevalleyJumps (F γ) (F β) ω[β] step[hv, β] e hβ.1 he hinv hβ.2 hbase
  refine ⟨hfull, hquot, ?_⟩
  rw [hdouble]
  rcases he with rfl | rfl
  · simp only [Nat.cast_one, one_mul] at hstep
    rw [hstep, ite_eq_left rfl, ite_eq_left rfl]
  · have hne : step[hv, γ] ≠ step[hv, β] := by
      norm_num only [Nat.cast_ofNat] at hstep
      linarith [hβ.1]
    rw [ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_right hne]

/-- The trace-one correction itself belongs to the prolonged value lattice of the
larger root field. -/
theorem rootFieldMu_mem_valueLattice (hv : Function.Surjective v) (β γ : Φ)
    [Algebra (F γ) (F β)] [IsScalarTower (F γ) (F β) K]
    [Algebra.IsQuadraticExtension (F γ) (F β)] [Algebra.IsSeparable (F γ) (F β)] :
    rootFieldMu j hH β γ ∈ valueLattice step[hv, β] := by
  have h0 : 0 ∈ adjustedMultipliableJumpValues (E := F γ) ω[β] := by
    rw [(quadraticChevalleyJumps_rootOrbitFields j hH hv β γ).1]
    exact ⟨0, by simp⟩
  obtain ⟨p, hp⟩ := h0
  change halfTop (ω[β] p.second) = ↑((0 : ℝ) + SU3Root.mu (F γ) (F β) ω[β] / 2) at hp
  rw [zero_add] at hp
  have hfin : ω[β] p.second ≠ ⊤ := by
    intro h
    rw [h, halfTop_top] at hp
    exact WithTop.top_ne_coe hp
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
  rw [← hr, halfTop_coe, WithTop.coe_eq_coe] at hp
  have hmu : r = SU3Root.mu (F γ) (F β) ω[β] := by linarith
  rw [rootFieldMu_eq_quadraticMu j hH β γ, ← hmu, ← (henselianValueStep_spec hv hH (F β)).2]
  exact ⟨p.second, hr.symm⟩

end Langlands.Geometry.Building
