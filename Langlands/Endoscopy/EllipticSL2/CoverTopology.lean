import Langlands.Endoscopy.EllipticSL2.ExtensionTopology
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The topology of the elliptic root cover -/

noncomputable section

namespace Langlands.Endoscopy.EllipticSL2

open Topology

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)

omit [ProperSpace F] [CharZero F] in
theorem rootProjection_continuous (d : F) : Continuous (rootProjection d) :=
  continuous_subtype_val.fst

omit [CharZero F] in
theorem rootSection_continuous (d : F) : Continuous (rootSection d) :=
  (continuous_id.prodMk (QuotientGroup.continuous_mk.comp (torus_val_continuous d))).subtype_mk
    (fun z => hilbertMap_torus z)

omit [ProperSpace F] in
@[simp] theorem rootSplit_section (z : Torus d) :
    rootSplit hl (rootSection d z) = (z, 1) := by
  apply Prod.ext
  · exact rootSplit_fst hl _
  · apply Units.ext
    have h : (((rootSplit hl (rootSection d z)).2 : ℤ) : ℂ) = 1 := by
      simpa using rootSplit_snd hl z 1
    change ((rootSplit hl (rootSection d z)).2 : ℤ) = 1
    exact_mod_cast h

omit [ProperSpace F] in
theorem rootSplit_symm_apply (z : Torus d) (a : ℤˣ) :
    (rootSplit hl).symm (z, a) = rootSection d z * (rootSplit hl).symm (1, a) := by
  apply (rootSplit hl).injective
  simp [Prod.mk_mul_mk]

theorem rootSplit_symm_continuous : Continuous (rootSplit hl).symm := by
  have h : Continuous (fun a : ℤˣ => (rootSplit hl).symm (1, a)) :=
    continuous_of_discreteTopology
  exact ((rootSection_continuous d).comp continuous_fst |>.mul (h.comp continuous_snd)).congr
    (fun p => (rootSplit_symm_apply hl p.1 p.2).symm)

include hl in
theorem rootCover_t2 : T2Space (rootCover d) := by
  have := scalarNorms_isClosed hl
  infer_instance

/-- The canonical splitting for the pullback topology with the quotient topology
on the second factor. -/
def rootSplitHomeomorph : rootCover d ≃ₜ Torus d × ℤˣ where
  toEquiv := (rootSplit hl).toEquiv
  continuous_invFun := rootSplit_symm_continuous hl
  continuous_toFun := by
    have := rootCover_t2 hl
    rw [((rootSplit_symm_continuous hl).isClosedEmbedding
      (rootSplit hl).symm.injective).isInducing.continuous_iff]
    change Continuous ((rootSplit hl).symm ∘ rootSplit hl)
    exact continuous_id.congr (fun p => ((rootSplit hl).symm_apply_apply p).symm)

include hl in
theorem rootCover_compact : CompactSpace (rootCover d) :=
  (rootSplitHomeomorph hl).symm.compactSpace

theorem liftSign_isLocallyConstant : IsLocallyConstant (liftSign hl) := by
  have h := (IsLocallyConstant.iff_continuous _).mpr (rootSplitHomeomorph hl).continuous.snd
  exact h.comp (Units.map (Int.castRingHom ℂ).toMonoidHom)

theorem liftSign_continuous : Continuous (liftSign hl) :=
  (liftSign_isLocallyConstant hl).continuous

omit [ProperSpace F] in
theorem genuineEquiv_section (f : Torus d → ℂ) :
    (genuineEquiv hl f).val ∘ rootSection d = f := by
  funext z
  simp [genuineEquiv_apply]

theorem genuineEquiv_continuous_iff (f : Torus d → ℂ) :
    Continuous (genuineEquiv hl f).val ↔ Continuous f := by
  constructor
  · intro h
    rw [← genuineEquiv_section hl f]
    exact h.comp (rootSection_continuous d)
  · intro h
    exact (h.comp (rootProjection_continuous d)).mul
      (Units.continuous_val.comp (liftSign_continuous hl))

theorem genuineEquiv_isLocallyConstant_iff (f : Torus d → ℂ) :
    IsLocallyConstant (genuineEquiv hl f).val ↔ IsLocallyConstant f := by
  constructor
  · intro h
    rw [← genuineEquiv_section hl f]
    exact h.comp_continuous (rootSection_continuous d)
  · intro h
    exact (h.comp_continuous (rootProjection_continuous d)).comp₂
      (liftSign_isLocallyConstant hl) (fun x y => x * (y : ℂ))

end Langlands.Endoscopy.EllipticSL2
