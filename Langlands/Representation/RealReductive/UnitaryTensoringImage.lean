import Langlands.Representation.RealReductive.GlobalizationExistence
import Langlands.Representation.RealReductive.HarishChandraHilbertIrreducibility
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Unitary globalization of an irreducible tensoring image -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

namespace IsUnitaryGlobalization

variable {b : Langlands.InvariantPositiveForm ρ}
  {H : HilbertRepresentation.{v, w} G} {e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet}
  (h : IsUnitaryGlobalization R ρ d b H e)

/-- The compact intertwining map underlying a unitary globalization equivalence. -/
def kIntertwiningMap : ρ.IntertwiningMap (harishChandraKAction R H.toFrechet) :=
  ⟨e.toLinearMap, fun k => LinearMap.ext fun x => Subtype.ext (h.2.1 k x)⟩

include h in
/-- A unitary globalization equivalence intertwines the canonical compact action. -/
theorem map_k (k : R.maximalCompact) (x : V) :
    e (ρ k x) = harishChandraKAction R H.toFrechet k (e x) :=
  Representation.IntertwiningMap.isIntertwining _ _ (kIntertwiningMap h) k x

include h in
/-- A unitary globalization equivalence intertwines the canonical complex Lie action. -/
theorem map_lie (X : R.complexLieAlgebra) (x : V) :
    e (d X x) = harishChandraLieAction R H.toFrechet X (e x) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul]
    congr 1
    exact Subtype.ext ((h.2.2.1 X x).trans
      ((isHarishChandraModuleOf_harishChandra R H.toFrechet).2.1 X (e x)).symm)
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

include h in
/-- A unitary globalization of an irreducible Harish-Chandra module is irreducible. -/
theorem isIrreducible (hirr : IsIrreducibleGKModule ρ d) : H.IsIrreducible := by
  apply HilbertRepresentation.isIrreducible_of_harishChandra R h.1
  let : Nontrivial V := hirr.1
  refine ⟨e.injective.nontrivial, fun W hK hD => ?_⟩
  let U := W.comap e.toLinearMap
  have hU : U = ⊥ ∨ U = ⊤ := by
    apply hirr.2
    · intro k x hx
      change e (ρ k x) ∈ W
      rw [h.map_k]
      exact hK k _ hx
    · intro X x hx
      change e (d X x) ∈ W
      rw [h.map_lie]
      exact hD X _ hx
  rcases hU with hbot | htop
  · left
    apply Submodule.comap_injective_of_surjective e.surjective
    rw [show W.comap e.toLinearMap = ⊥ from hbot, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr e.injective]
  · right
    exact Submodule.comap_injective_of_surjective e.surjective htop

variable {X F : Type w} [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]
  {ρX : Representation ℂ R.maximalCompact X} {dX : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X}
  {ρF : Representation ℂ R.maximalCompact F} {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
  {χ : R.envelopingCenter → ℂ}

include h in
/-- An algebraic tensoring image remains the full generalized central eigenspace
on the Harish-Chandra module of its unitary globalization. -/
theorem isTensoringImage (hT : IsTensoringImage ρ d ρX dX ρF dF χ) :
    IsTensoringImage (harishChandraKAction R H.toFrechet) (harishChandraLieAction R H.toFrechet)
      ρX dX ρF dF χ := by
  obtain ⟨T, hi, hK, hD, hr⟩ := hT
  refine ⟨T.comp e.symm.toLinearMap, hi.comp e.symm.injective, ?_, ?_, ?_⟩
  · intro k x
    have he := h.map_k k (e.symm x)
    rw [e.apply_symm_apply] at he
    change T (e.symm (harishChandraKAction R H.toFrechet k x)) =
      tensorKRepresentation ρX ρF k (T (e.symm x))
    rw [← he, e.symm_apply_apply, hK]
  · intro X x
    have he := h.map_lie X (e.symm x)
    rw [e.apply_symm_apply] at he
    change T (e.symm (harishChandraLieAction R H.toFrechet X x)) =
      tensorLieAction dX dF X (T (e.symm x))
    rw [← he, e.symm_apply_apply, hD]
  · rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective, Submodule.map_top, hr]

end IsUnitaryGlobalization

/-- An admissible, irreducible, unitarizable algebraic tensoring image has an
irreducible unitary Hilbert model with the same tensoring image. -/
theorem RealReductiveGroup.exists_unitaryHilbertTensoringImage
    {X F : Type w} [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]
    {ρX : Representation ℂ R.maximalCompact X} {dX : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X}
    {ρF : Representation ℂ R.maximalCompact F} {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
    {χ : R.envelopingCenter → ℂ}
    (hGK : R.IsGKModule ρ d) (hadm : IsAdmissibleGKModule ρ) (hirr : IsIrreducibleGKModule ρ d)
    (hunit : R.harishChandraPair.IsUnitarizable ρ d)
    (hT : IsTensoringImage ρ d ρX dX ρF dF χ) :
    ∃ H : HilbertRepresentation.{v, w} G, H.IsIrreducible ∧ H.IsUnitary ∧
      IsTensoringImage (harishChandraKAction R H.toFrechet) (harishChandraLieAction R H.toFrechet)
        ρX dX ρF dF χ := by
  obtain ⟨b, hb⟩ := hunit
  obtain ⟨H, e, h⟩ := UnitaryCompletion.exists_isUnitaryGlobalization b hGK hadm
    (fun Y => hb ((1 : ℂ) ⊗ₜ[ℝ] Y) ⟨Y, rfl⟩)
  exact ⟨H, h.isIrreducible hirr, h.1, h.isTensoringImage hT⟩

end Langlands.RealReductive
