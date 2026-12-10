import Langlands.AbelianScheme.FiniteEtaleQuotientPropertyDescent
import Langlands.AlgebraicGeometry.FiniteFreeQuasiProjectiveQuotientProof
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionRepresentability

/-! # Finite free quotients using affine neighborhoods -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme.FiniteEtaleQuotientPropertyDescent
  (isSeparated_of_comp_of_surjective_of_universallyClosed)

universe u

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.FiniteFreeSchemeAction

variable {G : Type u} [Group G] {X : Scheme.{u}} (A : FiniteFreeSchemeAction G X)

/-- Every finite orbit in a separated scheme with affine neighborhoods of finite sets is
contained in an invariant affine open, so a free action has an effective scheme quotient. -/
def effectiveQuotientOfHasFiniteAffineNeighborhoods [Finite G] [X.IsSeparated]
    (hX : PointTopology.HasFiniteAffineNeighborhoods X) :
    A.EffectiveQuotient := by
  refine Classical.choice (A.nonempty_effectiveQuotient_of_invariant_affine ?_)
  intro x
  obtain ⟨U, hU⟩ := hX (Set.range fun g => (A.act g).hom x) (Set.finite_range _)
  let V : X.Opens := ⨅ g : G, (A.act g).hom ⁻¹ᵁ U.val
  have hV {y : X} : y ∈ V ↔ ∀ g, (A.act g).hom y ∈ U.val := by
    change y ∈ (⨅ g : G, (A.act g).hom ⁻¹ᵁ U.val) ↔ _
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    rfl
  refine ⟨V, IsAffineOpen.iInf (fun g => U.property.preimage_of_isIso (A.act g).hom),
    hV.mpr (fun g => hU ⟨g, rfl⟩), fun k => ?_⟩
  ext y
  change (A.act k).hom y ∈ V ↔ y ∈ V
  rw [hV, hV]
  have hcomp (g : G) : (A.act g).hom ((A.act k).hom y) = (A.act (k * g)).hom y := by
    rw [← Scheme.Hom.comp_apply, A.mul]
  simp only [hcomp]
  exact ⟨fun h g => by simpa only [mul_inv_cancel_left] using h (k⁻¹ * g),
    fun h g => h (k * g)⟩

namespace EffectiveQuotient

variable {A} (Q : A.EffectiveQuotient)

/-- A separated finite type invariant morphism descends to a separated finite type
morphism on the effective quotient. -/
theorem desc_properties {S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    (hf : ∀ g : G, (A.act g).hom ≫ f = f)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    IsSeparated (Q.desc f hf) ∧ LocallyOfFiniteType (Q.desc f hf) ∧
      QuasiCompact (Q.desc f hf) := by
  let t := Q.desc f hf
  have ht : Q.map ≫ t = f := Q.map_desc f hf
  have : IsSeparated (Q.map ≫ t) := by
    rw [ht]
    infer_instance
  have : LocallyOfFiniteType (Q.map ≫ t) := by
    rw [ht]
    infer_instance
  have : QuasiCompact (Q.map ≫ t) := by
    rw [ht]
    infer_instance
  refine ⟨isSeparated_of_comp_of_surjective_of_universallyClosed Q.map t,
    FiniteFlatSourceDescent.locallyOfFiniteType_of_comp_of_isFinite_of_flat_of_surjective Q.map t,
    ⟨fun U ho hc => ?_⟩⟩
  have himage : Q.map '' ((Q.map ≫ t) ⁻¹' U) = t ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hx
    · intro hy
      obtain ⟨x, rfl⟩ := Q.map.surjective y
      exact ⟨x, by simpa only [Set.mem_preimage, Scheme.Hom.comp_apply] using hy, rfl⟩
  rw [← himage]
  exact (QuasiCompact.isCompact_preimage U ho hc).image Q.map.continuous

end EffectiveQuotient

#print axioms effectiveQuotientOfHasFiniteAffineNeighborhoods
#print axioms EffectiveQuotient.desc_properties

end Langlands.AlgebraicGeometry.FiniteFreeSchemeAction
