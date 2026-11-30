import Langlands.Geometry.Analytic.FixedFieldSiteCoveringComparison
import Langlands.Geometry.Analytic.SemilinearCompactProbeSheaves

/-! # Local lifts on compact semilinear quasi-étale tests -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement)
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v z

namespace Langlands.Analytic.SpaceOverField

variable {X : SpaceOverField.{u, v}} {G : Type z} [Group G] [TopologicalSpace G]
  (ρ : G →* Aut X)

/-- A continuous semilinear action lifts to compact Hausdorff quasi-étale
tests on open subgroups, with uniqueness after restriction. -/
def SemilinearCompactQuasiEtaleActionLiftStatement [IsTopologicalGroup G] : Prop :=
  T2Space (underlyingSpaceFunctor.obj X) → IsContinuousSemilinearAction ρ →
    ∀ U : VaryingFieldQuasiEtaleSite X, IsCompactHausdorff U.left →
      Nonempty (SemilinearActionLift ρ U.hom) ∧
        ∀ a b : SemilinearActionLift ρ U.hom, ∃ N : OpenSubgroup G, a.AgreeOn b N

/-- Triangles between compact Hausdorff quasi-étale tests intertwine any
two such lifts after restricting to a common open subgroup. -/
def SemilinearCompactQuasiEtaleLiftCompatibilityStatement [IsTopologicalGroup G] : Prop :=
  T2Space (underlyingSpaceFunctor.obj X) → IsContinuousSemilinearAction ρ →
    ∀ {U V : VaryingFieldQuasiEtaleSite X},
      IsCompactHausdorff U.left → IsCompactHausdorff V.left → ∀ (f : V ⟶ U)
        (a : SemilinearActionLift ρ U.hom) (b : SemilinearActionLift ρ V.hom),
      ∃ (N : OpenSubgroup G) (ha : N ≤ a.subgroup) (hb : N ≤ b.subgroup),
        ∀ g : (N : Subgroup G),
          (b.action ⟨g, hb g.2⟩).asIso.hom ≫ f.left =
            f.left ≫ (a.action ⟨g, ha g.2⟩).asIso.hom

/-- Equip the members of a finite compact refinement with local semilinear
lifts and shrink the acting groups so that its arrows are equivariant. -/
theorem semilinearCompactLiftSystem_hasFiniteEquivariantRefinements [IsTopologicalGroup G]
    (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    (hLift : SemilinearCompactQuasiEtaleActionLiftStatement ρ)
    (hComp : SemilinearCompactQuasiEtaleLiftCompatibilityStatement ρ)
    (hX : T2Space (underlyingSpaceFunctor.obj X)) (hρ : IsContinuousSemilinearAction ρ) :
    (semilinearCompactLiftSystem ρ).HasFiniteEquivariantRefinements
      (varyingFieldTwistedQuasiEtaleTopology ρ) := by
  classical
  constructor
  rintro U H a ⟨hU, l, hH, rfl⟩ S hS
  change S.functorPullback (ι varyingFieldQuasiEtale ρ) ∈
    varyingFieldQuasiEtaleTopology X U.obj at hS
  obtain ⟨n, V, f, hV, hf, hcover⟩ :=
    varyingFieldQuasiEtaleCompactRefinements X hE hU hS
  let lift (i : Fin n) := ((hLift hX hρ (V i) (hV i)).1).some
  refine ⟨n, fun i => (ι varyingFieldQuasiEtale ρ).obj (V i), fun i => (lift i).subgroup,
    fun i => (lift i).toTwistedAction, fun i => (ι varyingFieldQuasiEtale ρ).map (f i),
    fun i => ⟨hV i, lift i, le_rfl, MonoidHom.ext fun _ => rfl⟩, hf, fun i => ?_, ?_⟩
  · obtain ⟨N, hNl, hNi, heq⟩ := hComp hX hρ hU (hV i) (f i) l (lift i)
    refine isLocallyEquivariant_of_intertwines (N ⊓ H) inf_le_right
      (inf_le_left.trans hNi) fun g hg => ?_
    exact hom_ext ((one_mul _).trans (mul_one _).symm) (heq ⟨g⁻¹, inv_mem hg.1⟩)
  · change Sieve.functorPullback (ι varyingFieldQuasiEtale ρ) _ ∈
      varyingFieldQuasiEtaleTopology X U.obj
    refine (varyingFieldQuasiEtaleTopology X).superset_covering ?_ hcover
    rintro W g ⟨Y, e, _, ⟨i⟩, rfl⟩
    exact ⟨_, (ι varyingFieldQuasiEtale ρ).map e, (ι varyingFieldQuasiEtale ρ).map (f i),
      ⟨i⟩, ((ι varyingFieldQuasiEtale ρ).map_comp e (f i)).symm⟩

end Langlands.Analytic.SpaceOverField
