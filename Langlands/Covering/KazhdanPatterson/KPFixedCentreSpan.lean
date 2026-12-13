import Langlands.Covering.KazhdanPatterson.KPFixedCentreGlobalLiftStatement
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Selecting the prescribed central character in a closed spectral span -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}

open scoped InnerProductSpace
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpL2RightAction ν hν
local notation "Z" => Subgroup.center D.cocycle.Extension

/-- The simultaneous eigenspace of the entire covered centre on the quotient. -/
def kpCentralEigenspace (hν : IsKPQuotientRightInvariant D σ ν) (Ω : Z →* ℂˣ) : Submodule ℂ H where
  carrier := {x | ∀ z : Z, kpL2RightAction ν hν z.val x = (Ω z : ℂ) • x}
  zero_mem' := fun z => by simp
  add_mem' := fun hx hy z => by rw [map_add, hx z, hy z, smul_add]
  smul_mem' := fun c x hx z => by rw [map_smul, hx z, smul_comm]

local notation "C" => kpCentralEigenspace hν Ω

variable (hν Ω) in
theorem kpCentralEigenspace_isClosed : IsClosed (C : Set H) := by
  change IsClosed {x | ∀ z : Z, R z.val x = (Ω z : ℂ) • x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq (kpL2RightTranslate ν hν z.val).continuous
    (continuous_id.const_smul (Ω z : ℂ))

variable (hν Ω) in
theorem kpCentralEigenspace_invariant (g : D.cocycle.Extension) (x : H) (hx : x ∈ C) :
    R g x ∈ C := by
  intro z
  have hz : z.val * g = g * z.val := (Subgroup.mem_center_iff.mp z.property g).symm
  change (R z.val * R g) x = _
  rw [← map_mul, hz, map_mul, Module.End.mul_apply, hx z, map_smul]

variable (hν Ω) in
theorem kpCentralEigenspace_orthogonal_invariant (g : D.cocycle.Extension) (x : H) (hx : x ∈ Cᗮ) :
    R g x ∈ Cᗮ := by
  intro y hy
  have h := (Submodule.mem_orthogonal _ _).mp hx _
    (kpCentralEigenspace_invariant hν Ω g⁻¹ y hy)
  have he : ⟪R g (R g⁻¹ y), R g x⟫_ℂ = ⟪R g⁻¹ y, x⟫_ℂ :=
    (kpL2RightTranslate ν hν g).inner_map_map _ _
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
  exact he.trans h

/-- A discrete subspace is either entirely in the prescribed sector or
orthogonal to it. This uses no prior choice of a central character on it. -/
theorem IsKPDiscreteAutomorphicRepresentation.central_dichotomy (Ω : Z →* ℂˣ)
    {V : Submodule ℂ H} (hv : IsKPDiscreteAutomorphicRepresentation ν hν ε V) :
    HasKPCentralAction ν hν Ω V ∨ V ≤ (kpCentralEigenspace hν Ω)ᗮ := by
  let M := kpCentralEigenspace hν Ω
  have hc : IsClosed ((V ⊓ Mᗮ : Submodule ℂ H) : Set H) := hv.2.1.inter M.isClosed_orthogonal
  have hinv : ∀ g, ∀ x ∈ V ⊓ Mᗮ, R g x ∈ V ⊓ Mᗮ := fun g x hx =>
    ⟨hv.2.2.2.1 g x hx.1, kpCentralEigenspace_orthogonal_invariant hν Ω g x hx.2⟩
  rcases hv.2.2.2.2 _ inf_le_left hc hinv with hzero | hall
  · left
    intro z x hx
    let : CompleteSpace M := (kpCentralEigenspace_isClosed hν Ω).completeSpace_coe
    have hdiff : R z.val x - (Ω z : ℂ) • x ∈ V ⊓ Mᗮ := by
      refine ⟨V.sub_mem (hv.2.2.2.1 _ _ hx) (V.smul_mem _ hx), ?_⟩
      have hp : R z.val (M.starProjection x) = (Ω z : ℂ) • M.starProjection x :=
        M.starProjection_apply_mem x z
      have hd := M.sub_starProjection_mem_orthogonal x
      have he := Mᗮ.sub_mem (kpCentralEigenspace_orthogonal_invariant hν Ω z.val _ hd)
        (Mᗮ.smul_mem (Ω z : ℂ) hd)
      rw [map_sub, hp, smul_sub, sub_sub_sub_cancel_right] at he
      exact he
    rw [hzero, Submodule.mem_bot, sub_eq_zero] at hdiff
    exact hdiff
  · exact Or.inr (hall ▸ (inf_le_right : V ⊓ Mᗮ ≤ Mᗮ))

/-- Filtering the spanning family by the prescribed character preserves
coverage of each subspace with that central action. -/
theorem HasKPCentralAction.le_closedSpan_sector {ι : Type*} {X : ι → Submodule ℂ H}
    {Y : Submodule ℂ H} (hy : HasKPCentralAction ν hν Ω Y)
    (hx : ∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i))
    (hs : Y ≤ (⨆ i, X i).topologicalClosure) :
    Y ≤ (⨆ i : {i // HasKPCentralAction ν hν Ω (X i)}, X i.val).topologicalClosure := by
  let M := kpCentralEigenspace hν Ω
  let : CompleteSpace M := (kpCentralEigenspace_isClosed hν Ω).completeSpace_coe
  let L := (⨆ i : {i // HasKPCentralAction ν hν Ω (X i)}, X i.val).topologicalClosure
  have hle : (⨆ i, X i) ≤ L.comap M.starProjection.toLinearMap := by
    refine iSup_le fun i x hxi => ?_
    change M.starProjection x ∈ L
    rcases (hx i).central_dichotomy Ω with hi | hi
    · have hxm : x ∈ M := fun z => hi z x hxi
      rw [Submodule.starProjection_eq_self_iff.mpr hxm]
      apply Submodule.le_topologicalClosure
      exact le_iSup (fun j : {i // HasKPCentralAction ν hν Ω (X i)} => X j.val) ⟨i, hi⟩ hxi
    · rw [(Submodule.starProjection_apply_eq_zero_iff M).mpr (hi hxi)]
      exact L.zero_mem
  have hcl : IsClosed (L : Set H) := Submodule.isClosed_topologicalClosure _
  have h := hs.trans (Submodule.topologicalClosure_minimal _ hle
    (hcl.preimage M.starProjection.continuous))
  intro x hxY
  have hm : x ∈ M := fun z => hy z x hxY
  have h' : M.starProjection x ∈ L := h hxY
  rwa [Submodule.starProjection_eq_self_iff.mpr hm] at h'

end Langlands.KazhdanPatterson
