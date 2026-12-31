import Langlands.Endoscopy.Weighted.FacetToralDetectionInputs
import Langlands.Endoscopy.Weighted.FacetOrbitDepthProof
import Langlands.Endoscopy.Weighted.FacetBoundSeparation

/-! # Toral and root components of a transported split bound -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard SubsystemMotion
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section
variable {D : BasedDatum.{i,x,y}} {R : Set D.I}
variable {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K
variable {C : Chart R P} {v : ToralPoint D ℚ} {d : ℚ}

open FixesRational in
/-- The integral toral inclusion at zero extends to every depth by
expansion in the dual basis of the character lattice. -/
private theorem map_toral_bound {z : GeometricLie.Points K C.G}
    (ht : ∀ T : ToralPoint D K, (∀ χ, 0 ≤ ν (T χ)) →
      C.splitBound v 0 (adjoint C.G K z (C.expand (T, 0))))
    (X : ToralPoint D K) (hX : ∀ χ, ((d : ℝ) : WithTop ℝ) ≤ ν (X χ)) :
    C.splitBound v d (adjoint C.G K z (C.expand (X, 0))) := by
  classical
  let b := Module.finBasis ℤ D.X
  let δ : Fin (Module.finrank ℤ D.X) → ToralPoint D K :=
    fun j => (Algebra.linearMap ℤ K).comp (b.coord j)
  have he : (X, (0 : R → K)) = ∑ j, X (b j) • (δ j, (0 : R → K)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine b.ext fun j => ?_
      rw [LinearMap.sum_apply]
      simp only [Prod.smul_fst, LinearMap.smul_apply, δ, LinearMap.comp_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Algebra.linearMap_apply, smul_eq_mul]
      simp [Finsupp.single_apply]
    · simp [Prod.snd_sum]
  rw [he, map_sum, map_sum]
  refine splitBound_sum C v _ fun j _ => ?_
  rw [map_smul, map_smul]
  apply splitBound_smul C v _ (by simpa using hX (b j)) (ht _ ?_)
  intro χ
  simp only [δ, LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast]
  exact addValuation_intCast_nonneg _

end

/-- Transport by the adjoint action preserves the toral bound under integral
containment, and the resulting filtration separates all the root coordinates. -/
theorem facetToralComponents : FacetToralComponentsStatement.{i,x,y,r,u} := by
  intro D R U k _ _ N hp hr F _ _ _ _ A B P C W hC v z ht d Y
  have h : Compatible C (fun e X => C.splitBound v e (adjoint C.G (SeparableClosure F) z X)) := by
    constructor
    · intro e X X' hx hx'
      rw [map_add]
      exact FixesRational.splitBound_add C v hx hx'
    · intro e X c hc hx
      rw [map_smul]
      exact FixesRational.splitBound_smul C v c (by simpa using hc) hx
    · intro e e' X X' hx hx'
      rw [Lie.adjoint_lie]
      exact splitBound_lie hp hr hC v hx hx'
    · intro e T
      exact ⟨orbitDepth hp hr hC v e T z, map_toral_bound ht T⟩
  constructor
  · intro hy
    have ha := h.root_projection hp hr hy
    refine ⟨(h.toral d _).mp ?_, fun a => ?_⟩
    · have he := h.sub hy (h.root_sum (C.expand.symm Y).2 ha)
      nth_rw 1 [decompose C Y] at he
      rwa [add_sub_cancel_right] at he
    · simpa only [map_smul] using ha a
  · rintro ⟨ht', ha⟩
    rw [decompose C Y]
    refine h.add ((h.toral d _).mpr ht') (h.root_sum _ fun a => ?_)
    simpa only [map_smul] using ha a

end Langlands.Endoscopy.Weighted.Facet
