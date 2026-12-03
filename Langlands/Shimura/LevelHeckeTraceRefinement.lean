import Langlands.Shimura.LevelHeckeCompose

/-! # The trace factorization of a double coset through a refinement -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open CompactOpenLevel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (K L : CompactOpenLevel G) (g : G)

local notation "J" => heckeLevel K L g

private theorem level_le_conj : (J).subgroup ≤ (conjLevel g L).subgroup := by
  intro x hx
  exact mem_conjLevel.mpr (mem_heckeLevel.mp hx).2

/-- In the Hecke correspondence, the pullback is right translation to the
intersection level, and the pushforward is its trace to the output level. -/
theorem heckeOperator_eq_trace_comp_right :
    heckeOperator ρ K L g =
      (heckeOperator ρ K (J) 1).comp (heckeOperator ρ (J) L g) := by
  have hK : (J).subgroup ≤ K.subgroup := fun _ hx => (mem_heckeLevel.mp hx).1
  have hJ : (heckeLevel K (J) 1).subgroup = (J).subgroup := by
    ext x
    rw [mem_heckeLevel (K := K) (L := J) (g := 1), inv_one, one_mul, mul_one]
    exact ⟨And.right, fun hx => ⟨hK hx, hx⟩⟩
  let e : HeckeCosets K (J) 1 ≃ HeckeCosets K L g :=
    Subgroup.quotientEquivOfEq (congrArg (fun H => H.subgroupOf K.subgroup) hJ)
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ∑ q, cosetTerm ρ K L g v q =
    ∑ q, cosetTerm ρ K (J) 1 (heckeOperator ρ (J) L g v) q
  symm
  refine Fintype.sum_equiv e _ _ fun q => ?_
  induction q using QuotientGroup.induction_on with
  | H k =>
    change ρ ((k : G) * 1) (heckeOperator ρ (J) L g v : V) = ρ ((k : G) * g) v
    rw [mul_one, heckeOperator_eq_comp_translateFixed ρ (J) L g, LinearMap.comp_apply,
      heckeOperator_one_of_le ρ (level_le_conj K L g), translateFixed_apply_coe,
      ← Module.End.mul_apply, ← map_mul]

/-- Pulling to a refinement of the intersection, then tracing to `K`, gives the
double-coset operator multiplied by the degree over the intersection. -/
theorem heckeOperator_trace_comp_refinement (W : CompactOpenLevel G)
    (hW : W.subgroup ≤ (J).subgroup) :
    (heckeOperator ρ K W 1).comp (heckeOperator ρ W L g) =
      W.subgroup.relIndex (J).subgroup • heckeOperator ρ K L g := by
  have hK : (J).subgroup ≤ K.subgroup := fun _ hx => (mem_heckeLevel.mp hx).1
  have hright : heckeOperator ρ W L g =
      (heckeOperator ρ W (J) 1).comp (heckeOperator ρ (J) L g) := by
    rw [heckeOperator_eq_comp_translateFixed ρ W L g,
      heckeOperator_eq_comp_translateFixed ρ (J) L g, ← LinearMap.comp_assoc,
      heckeOperator_comp_of_le_of_le ρ hW (level_le_conj K L g)]
  calc
    _ = (heckeOperator ρ K (J) 1).comp
        (((heckeOperator ρ (J) W 1).comp (heckeOperator ρ W (J) 1)).comp
          (heckeOperator ρ (J) L g)) := by
      rw [hright, ← heckeOperator_comp_of_ge_of_ge ρ hW hK]
      simp only [LinearMap.comp_assoc]
    _ = _ := by
      rw [heckeOperator_trace_comp_inclusion ρ hW, LinearMap.smul_comp, LinearMap.id_comp,
        LinearMap.comp_smul, ← heckeOperator_eq_trace_comp_right]

end Langlands.Shimura.LevelHecke
