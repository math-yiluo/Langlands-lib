import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLConjugation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLTranspose
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviBlockParameters

/-! # Temperedness of the changed general linear blocks -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open MeasureTheory ClassicalForm
open scoped Matrix.Norms.Operator _root_.InnerProductSpace Manifold

universe w

variable {F : Type} [RCLike F] {n : ℕ}

namespace BlockChange

variable (D : BlockChange F n) (hD : Function.Involutive D.α)
  (π : HilbertRepresentation.{0,w} (GeneralLinear n F))

include hD in
theorem finite_of_change {v : π.Space}
    (hv : v ∈ kFiniteVectors (linearRepresentation (D.change π).action) (unitaryCompact F n)) :
    v ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact F n) := by
  erw [mem_kFiniteVectors_iff] at hv ⊢
  have he : (Set.range fun k : unitaryCompact F n =>
      linearRepresentation (D.change π).action (k : GeneralLinear n F) v) =
      Set.range fun k : unitaryCompact F n =>
        linearRepresentation π.action (k : GeneralLinear n F) v := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨D.α k, D.compact k.2⟩, ?_⟩
      change π.action (D.α k) v = D.χ k • π.action (D.α k) v
      rw [D.trivial k.2, one_smul]
    · rintro ⟨k, rfl⟩
      refine ⟨⟨D.α k, D.compact k.2⟩, ?_⟩
      change D.χ (D.α k) • π.action (D.α (D.α k)) v = π.action k v
      rw [D.trivial (D.compact k.2), one_smul, hD k]
  erw [← he]
  exact hv

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
    (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F))

/-- The group substitution restricts to a topological involution of the zero group. -/
def onZero (h : Function.Involutive D.α) : R.zeroGroup ≃ₜ* R.zeroGroup where
  toFun g := ⟨D.α g, map_mem_zeroGroup R R D.α D.smooth.continuous g.2⟩
  invFun g := ⟨D.α g, map_mem_zeroGroup R R D.α D.smooth.continuous g.2⟩
  left_inv g := Subtype.ext (h g)
  right_inv g := Subtype.ext (h g)
  map_mul' g k := Subtype.ext (map_mul D.α g.val k.val)
  continuous_toFun := (D.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (D.smooth.continuous.comp continuous_subtype_val).subtype_mk _

include hD in
theorem tempered (hK : R.maximalCompact = unitaryCompact F n)
    (hπ : IsIrreducibleUnitaryTempered R π) :
    IsIrreducibleUnitaryTempered R (D.change π) := by
  have hu := D.unitary π hπ.1
  refine ⟨hu, D.irreducible π hπ.2.1, ?_⟩
  intro _ _ μ hμ
  let e := D.onZero R hD
  have ht := hπ.2.2 (μ.map e) inferInstance
  refine ⟨fun g => hu g, fun p hp v hv w hw => ?_⟩
  have hfin (x : π.Space)
      (hx : x ∈ kFiniteVectors (linearRepresentation (D.change π).action) R.maximalCompact) :
      x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact := by
    rw [hK] at hx ⊢
    exact D.finite_of_change hD π hx
  have hm := (ht.2 p hp v (hfin v hv) w (hfin w hw)).comp_of_map
    e.continuous.aemeasurable
  refine hm.of_le (continuous_coefficient R (D.change π) v w).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  change ‖⟪v, D.χ g.val • π.action (D.α g.val) w⟫_ℂ‖ ≤ ‖⟪v, π.action (D.α g.val) w⟫_ℂ‖
  rw [inner_smul_right, norm_mul, D.norm, one_mul]

end BlockChange

variable {π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ)}
    {τ : HilbertRepresentation.{0,w} (GeneralLinear n ℂ)}

theorem realTwist_tempered (h : IsIrreducibleUnitaryTempered (glReal n) π)
    (s : ℂ) (hs : s.re = 0) :
    IsIrreducibleUnitaryTempered (glReal n) ((realTwist n s hs).change π) :=
  (realTwist n s hs).tempered (fun _ => rfl) π (glReal n) (glReal_maximalCompact n) h

theorem complexTwist_tempered (h : IsIrreducibleUnitaryTempered (glComplex n) τ)
    (s : ℂ) (hs : s.re = 0) :
    IsIrreducibleUnitaryTempered (glComplex n) ((complexTwist n s hs).change τ) :=
  (complexTwist n s hs).tempered (fun _ => rfl) τ (glComplex n) (glComplex_maximalCompact n) h

theorem realTranspose_tempered (h : IsIrreducibleUnitaryTempered (glReal n) π) :
    IsIrreducibleUnitaryTempered (glReal n) ((realTranspose n).change π) :=
  (realTranspose n).tempered RealReverseTwist.conjAut_conjAut π (glReal n)
    (glReal_maximalCompact n) h

theorem complexTranspose_tempered (h : IsIrreducibleUnitaryTempered (glComplex n) τ) :
    IsIrreducibleUnitaryTempered (glComplex n) ((complexTranspose n).change τ) :=
  (complexTranspose n).tempered ComplexReverseTwist.conjAut_conjAut τ (glComplex n)
    (glComplex_maximalCompact n) h

theorem fieldConjugation_tempered (h : IsIrreducibleUnitaryTempered (glComplex n) τ) :
    IsIrreducibleUnitaryTempered (glComplex n) ((fieldConjugation n).change τ) :=
  (fieldConjugation n).tempered ComplexConjugation.glConj_glConj τ (glComplex n)
    (glComplex_maximalCompact n) h

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
