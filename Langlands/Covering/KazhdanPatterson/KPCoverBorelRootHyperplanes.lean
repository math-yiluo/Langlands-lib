import Langlands.Covering.KazhdanPatterson.KPCoverBorelRegularity
import Langlands.Global.AdelicRootHyperplaneStatement

/-! # Root hyperplane bounds in diagonal Borel parameters -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "A" => StandardParabolicFamily.A (family K r) (kpBorelIndex K r)
local notation "Rpr" => StandardParabolicFamily.rootPresentation (family K r) (kpBorelIndex K r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelMonoFactor (I : StandardIndex K (kpLinearScheme K r)
    (family K r).i (family K r).ν) :
    Mono (CommGroupScheme.groupHom ((family K r).f I)).hom.hom.left :=
  ((family K r).rootPresentation I).mono_groupHom_f

omit [NumberField K] in
private theorem kpBorelSplitComponent : IsSplitTorus (A).toGrp :=
  ((family K r).isCompatible J).splitComponent.isCentralSplitTorus.1.1

omit [NumberField K] in
private theorem kpBorelDiagonalSplit : IsSplitTorus (family K r).T.toGrp :=
  (family K r).maximalSplit.isSplitSubtorus.1

variable [Fintype (relativeWeylGroup (family K r).i)] {Y : Type v}

local notation "e" => kpBorelParameterEquiv K r
local notation "rootForm" => ParabolicRootPresentation.rootFunctional Rpr (kpBorelSplitComponent K r)
  (kpBorelDiagonalSplit K r)

/-- Local boundedness by the standard Borel root forms in the diagonal chart. -/
def IsKPBorelCharacterRootHyperplaneBounded
    (Φ : ComplexCharacterParameter K P → Y → ℂ) (D : Set (ComplexCharacterParameter K P)) : Prop :=
  ∀ ν₀ : Fin r → ℂ, ∃ (S : Finset (characterLattice A)) (m : ℕ) (W : Set (Fin r → ℂ)),
    (S : Set (characterLattice A)) ⊆ (Rpr).unipotentRoots ∧ IsOpen W ∧ ν₀ ∈ W ∧
      ∀ y : Y, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
        ∀ ν ∈ W, e ν ∈ D →
          h ν = (∏ β ∈ S, rootForm β (e ν - e ν₀)) ^ m * Φ (e ν) y

set_option synthInstance.maxHeartbeats 100000 in
/-- The Borel root forms and the coordinate differences give the same local hyperplane
bounds, since each root form is a nonzero constant times the corresponding difference. -/
theorem isKPRootHyperplaneBounded_of_character
    {Φ : ComplexCharacterParameter K P → Y → ℂ} {D : Set (ComplexCharacterParameter K P)}
    (hΦ : IsKPBorelCharacterRootHyperplaneBounded K r Φ D) :
    IsKPRootHyperplaneBounded (fun ν => Φ (e ν)) (e ⁻¹' D) := by
  classical
  intro ν₀
  obtain ⟨S, m, W, hS, hW, hν₀, hg⟩ := hΦ ν₀
  choose i j hlt hb using fun β : S =>
    (kpBorel_mem_unipotentRoots_iff K r β.val).mp (hS β.property)
  let pair : S ↪ Fin r × Fin r :=
    ⟨fun β => (i β, j β), fun a b hab => Subtype.ext (by
      rw [hb a, hb b]
      exact congrArg (kpBorelRoot K r) (Subtype.ext hab))⟩
  let Q : Finset (Fin r × Fin r) := S.attach.map pair
  let c (β : S) : ℂ := kpBorelRootScale K r ⟨pair β, ne_of_lt (hlt β)⟩
  let C : ℂ := (∏ β ∈ S.attach, c β) ^ m
  have hC : C ≠ 0 := pow_ne_zero m (Finset.prod_ne_zero_iff.mpr fun β _ =>
    Complex.ofReal_ne_zero.mpr (kpBorelRootScale_pos K r _).ne')
  let diff (ν : Fin r → ℂ) (q : Fin r × Fin r) :=
    (ν q.1 - ν q.2) - (ν₀ q.1 - ν₀ q.2)
  have hroot (ν : Fin r → ℂ) (β : S) :
      rootForm β.val (e ν - e ν₀) = c β * diff ν (pair β) := by
    rw [← map_sub e ν ν₀, kpBorelParameterEquiv_apply, hb β, kpBorel_rootFunctional]
    change c β * ((ν (i β) - ν₀ (i β)) - (ν (j β) - ν₀ (j β))) = _
    dsimp [diff, pair]
    ring
  have hprod (ν : Fin r → ℂ) :
      (∏ β ∈ S, rootForm β (e ν - e ν₀)) ^ m =
        C * (∏ q ∈ Q, diff ν q) ^ m := by
    rw [← Finset.prod_attach S (fun β => rootForm β (e ν - e ν₀))]
    calc
      _ = (∏ β ∈ S.attach, c β * diff ν (pair β)) ^ m := by
        rw [show (∏ β ∈ S.attach, rootForm β.val (e ν - e ν₀)) =
          ∏ β ∈ S.attach, c β * diff ν (pair β) from Finset.prod_congr rfl fun β _ => hroot ν β]
      _ = _ := by simp only [Finset.prod_mul_distrib, mul_pow, C, Q, Finset.prod_map]
  refine ⟨Q, m, W, ?_, hW, hν₀, ?_⟩
  · intro q hq
    obtain ⟨β, _, rfl⟩ := Finset.mem_map.mp hq
    exact hlt β
  · intro y
    obtain ⟨h, hd, heq⟩ := hg y
    refine ⟨fun ν => C⁻¹ * h ν, hd.const_mul _, fun ν hν hD => ?_⟩
    change C⁻¹ * h ν = (∏ q ∈ Q, diff ν q) ^ m * Φ (e ν) y
    rw [heq ν hν hD, hprod ν, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

end Langlands.KazhdanPatterson
