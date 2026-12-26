import Langlands.Stabilization.Global.HeckeMultiplicity

/-! # Multiplicity spaces and traces in an ordinary Hecke fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global

universe r

section Congr

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Compressions to equal complete subspaces have the same trace-class property and
the same trace. -/
theorem summandCompression_congr {W W' : Submodule ℂ H} [CompleteSpace W] [CompleteSpace W']
    (h : W = W') (B : H →L[ℂ] H) :
    (IsTraceClass (summandCompression W B) ↔ IsTraceClass (summandCompression W' B)) ∧
      operatorTrace (summandCompression W B) = operatorTrace (summandCompression W' B) := by
  subst h
  exact ⟨Iff.rfl, rfl⟩

end Congr

section Multiplicity

variable {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (P : PointedIrreducible ρ)

/-- The unit vector of an irreducible copy lies in its multiplicity space: it is the
image of the unit vector under the inclusion of the copy, which intertwines. -/
theorem point_mem_multiplicity : P.point.val ∈ multiplicity hρ P :=
  ⟨⟨P.space.subtypeL, L2Factorization.subtype_mem_intertwiners _ _ _ _ le_top⟩, rfl⟩

/-- The multiplicity space of an irreducible copy is nonzero. -/
theorem nontrivial_multiplicity_of_pointed : Nontrivial (multiplicity hρ P) := by
  refine ⟨⟨⟨P.point.val, point_mem_multiplicity hρ P⟩, 0, fun e => ?_⟩⟩
  have hz : P.point = 0 :=
    Subtype.ext (congrArg (fun m : multiplicity hρ P => m.val) e)
  simpa [hz] using P.norm_point

end Multiplicity

namespace HeckeDiscrete
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X)

/-- The multiplicity space of an isotypic part is nonzero. -/
theorem nontrivial_multSpace (a : D.Parts) : Nontrivial (D.multSpace a) :=
  nontrivial_multiplicity_of_pointed D.regular.isometry (D.copyOf a)

/-- A finite-dimensional multiplicity space has positive dimension. -/
theorem mult_pos_of_finiteDimensional (a : D.Parts) (h : FiniteDimensional ℂ (D.multSpace a)) :
    0 < D.mult a := by
  have := D.nontrivial_multSpace a
  exact Module.finrank_pos

/-- If the compression of the integrated canonical action to an isotypic part is trace
class, so is its compression to the chosen copy, and the trace on the part is the
multiplicity times the single-copy character. -/
theorem copy_trace (a : D.Parts) (f : X.D.space) (ht : IsTraceClass (D.partOp a f)) :
    IsTraceClass (D.copyOp a f) ∧
      operatorTrace (D.partOp a f) = (D.mult a : ℂ) * D.character a f := by
  let B : (D.regular.model a).E →L[ℂ] (D.regular.model a).E :=
    canonicalIntegratedAction F X.G D.reductive f.val (D.test f)
  have hB : IsInBicommutant (D.regular.model a).ρ B :=
    canonicalIntegratedAction_mem_bicommutant D.reductive f.val (D.test f)
  have hpart : isotypicPart (D.regular.model a).ρ (D.regular.model a).isometry
      (D.copyOf a).space = (a.val : Submodule ℂ (D.regular.model a).E) :=
    D.regular.part_model a
  have hcongr := @summandCompression_congr (D.regular.model a).E _ _ _ _ _
    (completeSpace_isotypicParts _ D.regular.isometry a) hpart B
  have hcomp : B ∘L (LinearIsometryEquiv.refl ℂ (D.regular.model a).E).toContinuousLinearEquiv.toContinuousLinearMap
      = B := by
    ext x
    rfl
  have hcompP : summandCompression (D.copyOf a).space B ∘L
      (LinearIsometryEquiv.refl ℂ (D.copyOf a).space).toContinuousLinearEquiv.toContinuousLinearMap =
        summandCompression (D.copyOf a).space B := by
    ext x
    rfl
  have ht' : IsTraceClass (summandCompression (isotypicPart (D.regular.model a).ρ
      (D.regular.model a).isometry (D.copyOf a).space)
      (B ∘L (LinearIsometryEquiv.refl ℂ (D.regular.model a).E).toContinuousLinearEquiv.toContinuousLinearMap)) := by
    rw [hcomp]
    exact hcongr.1.mpr ht
  obtain ⟨h1, -, h3⟩ := fixedIsotypicTrace (D.regular.model a).ρ (D.regular.model a).isometry
    (MulEquiv.refl _) 1 (LinearIsometryEquiv.refl ℂ _) (twistCovariant_refl _) B hB
    (D.copyOf a) (LinearIsometryEquiv.refl ℂ _) (isTwistedSelfIntertwiner_refl _ _) ht'
  rw [hcompP] at h1
  rw [hcomp, hcompP, twistedMultiplicityOperator_refl, operatorTrace_id_eq_finrank] at h3
  refine ⟨h1, ?_⟩
  exact hcongr.2.symm.trans (h3.trans (mul_comm _ _))

variable {Q : Type r} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

/-- The traces of the compressions to the parts of the fibre sum to the trace of the
compression to their closed span. -/
theorem hasSum_partTrace (f : X.D.space) (ht : IsTraceClass (D.operator q t c f)) :
    (∀ a : D.parts q t c, IsTraceClass (D.partOp a.val f)) ∧
      HasSum (fun a : D.parts q t c => operatorTrace (D.partOp a.val f))
        (operatorTrace (D.operator q t c f)) :=
  hasSum_trace_summandCompression_of_closure_iSup (SelectedTrace.space (D.parts q t c))
    (fun a : D.parts q t c => (a.val : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F X.G))))
    (fun _ _ h => D.regular.pairwise (Subtype.val_injective.ne h)) rfl _ ht

/-- The trace of the fibre operator is the sum over the parts of the fibre of the
multiplicity times the single-copy character, with all compressions trace class. -/
theorem fibreTrace (f : X.D.space) (ht : IsTraceClass (D.operator q t c f)) :
    (∀ a : D.parts q t c, IsTraceClass (D.partOp a.val f) ∧
        IsTraceClass (D.copyOp a.val f) ∧
        operatorTrace (D.partOp a.val f) = (D.mult a.val : ℂ) * D.character a.val f) ∧
      HasSum (fun a : D.parts q t c => (D.mult a.val : ℂ) * D.character a.val f)
        (operatorTrace (D.operator q t c f)) := by
  obtain ⟨hpart, hsum⟩ := D.hasSum_partTrace q t c f ht
  refine ⟨fun a => ⟨hpart a, (D.copy_trace a.val f (hpart a)).1,
    (D.copy_trace a.val f (hpart a)).2⟩, ?_⟩
  have he : (fun a : D.parts q t c => (D.mult a.val : ℂ) * D.character a.val f) =
      fun a : D.parts q t c => operatorTrace (D.partOp a.val f) :=
    funext fun a => (D.copy_trace a.val f (hpart a)).2.symm
  rw [he]
  exact hsum

end HeckeDiscrete

end Langlands.Stabilization.Global
