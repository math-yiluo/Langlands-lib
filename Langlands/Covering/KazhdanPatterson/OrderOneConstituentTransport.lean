import Langlands.Covering.KazhdanPatterson.OrderOneCover
import Langlands.Representation.Classification.Segments
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Strong constituent relations across group isomorphisms -/

noncomputable section

namespace Langlands.Classification

universe uG uH uV

variable {G : Type uG} [Group G] {H : Type uH} [Group H]
  {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {π : Representation ℂ G W}

private theorem comp_mulEquiv_symm (ρ : Representation ℂ G V) (e : H ≃* G) :
    (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := by
  ext g v
  exact congrArg (fun x => ρ x v) (e.apply_symm_apply g)

private theorem socle_pullback (e : H ≃* G) (h : IsIrreducibleSocle ρ π) :
    IsIrreducibleSocle (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) := by
  obtain ⟨hi, j, hj, hu⟩ := h
  let jθ : Representation.IntertwiningMap (π.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) :=
    ⟨j.toLinearMap, fun g => j.isIntertwining' (e g)⟩
  refine ⟨(CuspidalSupport.isIrreducible_comp_mulEquiv_iff π e).2 hi, jθ, hj, ?_⟩
  intro W' _ _ π' hi' j' hj'
  let j₀ : Representation.IntertwiningMap (π'.comp e.symm.toMonoidHom) ρ :=
    ⟨j'.toLinearMap, fun g => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        using j'.isIntertwining' (e.symm g)⟩
  exact hu W' _ ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff π' e.symm).2 hi') j₀ hj'

private theorem head_pullback (e : H ≃* G) (h : IsIrreducibleHead ρ π) :
    IsIrreducibleHead (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) := by
  obtain ⟨hi, q, hq, hu⟩ := h
  let qθ : Representation.IntertwiningMap (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) :=
    ⟨q.toLinearMap, fun g => q.isIntertwining' (e g)⟩
  refine ⟨(CuspidalSupport.isIrreducible_comp_mulEquiv_iff π e).2 hi, qθ, hq, ?_⟩
  intro W' _ _ π' hi' q' hq'
  let q₀ : ρ.IntertwiningMap (π'.comp e.symm.toMonoidHom) :=
    ⟨q'.toLinearMap, fun g => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        using q'.isIntertwining' (e.symm g)⟩
  exact hu W' _ ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff π' e.symm).2 hi') q₀ hq'

/-- Pullback across a group equivalence preserves and reflects the strong socle relation. -/
theorem isIrreducibleSocle_comp_groupEquiv_iff (e : H ≃* G) :
    IsIrreducibleSocle (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) ↔ IsIrreducibleSocle ρ π :=
  ⟨fun h => by simpa only [comp_mulEquiv_symm] using socle_pullback e.symm h, socle_pullback e⟩

/-- Pullback across a group equivalence preserves and reflects the strong head relation. -/
theorem isIrreducibleHead_comp_groupEquiv_iff (e : H ≃* G) :
    IsIrreducibleHead (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) ↔ IsIrreducibleHead ρ π :=
  ⟨fun h => by simpa only [comp_mulEquiv_symm] using head_pullback e.symm h, head_pullback e⟩

end Langlands.Classification

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear Classification
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

set_option backward.isDefEq.respectTransparency.types false in
/-- The projections and an isomorphism of ordinary products identify both strong
constituent relations on the covered and ordinary objects. -/
theorem orderOneConstituents_iff
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F))
    (P X : KPGenuineSmoothRep.{v, u} σ D.topology ε)
    (Y : SmoothRep.{0, u, v} ℂ (GeneralLinear r F)) (j : (orderOneToLinear σ D ε).obj P ≅ Y) :
    letI := D.topology
    let X₀ := (orderOneToLinear σ D ε).obj X
    (IsIrreducibleSocle P.obj.representation X.obj.representation ↔
      IsIrreducibleSocle Y.representation X₀.representation) ∧
    (IsIrreducibleHead P.obj.representation X.obj.representation ↔
      IsIrreducibleHead Y.representation X₀.representation) := by
  let := D.topology
  let e := (orderOneCoverEquiv σ D).symm.toMulEquiv
  let j' := SmoothRep.equivOfIso j
  refine ⟨?_, ?_⟩
  · exact (isIrreducibleSocle_comp_groupEquiv_iff (ρ := P.obj.representation)
      (π := X.obj.representation) e).symm.trans (isIrreducibleSocle_iff_of_equiv j')
  · exact (isIrreducibleHead_comp_groupEquiv_iff (ρ := P.obj.representation)
      (π := X.obj.representation) e).symm.trans (isIrreducibleHead_iff_of_equiv j')

end Langlands.KazhdanPatterson
