import Langlands.Endoscopy.CoTempered.FlagEquation
import Langlands.Endoscopy.CoTempered.PacketOutput
import Langlands.Endoscopy.CoTempered.MarkedMixedProof

/-! # The normalization unit on the selected packet summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open GenericIntertwining PairedExtension Langlands.Endoscopy.LocalFactor
open scoped Classical
universe u g r i o t v k a l
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false

open private even_surjective from Langlands.Endoscopy.CoTempered.MarkedMixedProof

namespace RefinedCompact
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {K : StarKeyData X (L.table G.extension) p} {paired : X.I.act.IntertwiningMap X.I.act}
    {Y : Index (Quadratic V)} {ψ₁ : Y.Param}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
    {middle : StarMiddle H} {Q : Parabolic X.G} {C : middle.model.Refined Q}
    (E : RefinedCompact L K paired Y ψ₁ C)

/-- The maximal identification is the extension in the packet coordinates.
This identity holds on the entire maximal induction. -/
theorem paired_image (f) : E.image (E.maps.paired f) = E.identification.paired (E.image f) := by
  apply E.maximal.source.injective
  exact (E.paired_eq f).trans (E.F.paired E.maximal E.translated E.maxZero _).symm

local notation "Z" => E.F.compact.fiber 0
variable {B : ∀ s, (E.F.compact.fiber s).Bottom}
  (h : E.F.UnitEquation B X.factors.ratio E.identification)

/-- The inverse on the actual packet induction in binary coordinates. -/
def pairedEquiv (h : E.F.UnitEquation B X.factors.ratio E.identification) : X.I.act.Equiv X.I.act :=
  let q := E.identification.paired
  let e := Representation.Equiv.mk (LinearEquiv.ofBijective q.toLinearMap h.2.2.1)
    (fun x => q.isIntertwining' x)
  E.image.trans (e.trans E.image.symm)

theorem pairedEquiv_apply (f) : E.pairedEquiv h f = paired f := by
  exact (congrArg E.image.symm (E.paired_image f).symm).trans
    (E.image.toLinearEquiv.symm_apply_apply _)

include h in
theorem paired_bijective : Function.Bijective paired := by
  have he : (fun f => paired f) = fun f => E.pairedEquiv h f :=
    funext fun f => (E.pairedEquiv_apply h f).symm
  exact (congrArg Function.Bijective he).mpr (E.pairedEquiv h).toLinearEquiv.bijective

/-- The image condition and the top action in the selected standard module
supply the nonzero test for the normalization ratio. -/
theorem selected_test (spec : E.maps.Specialization) :
    ∃ f, (Z).left.vertical (E.identification.top (E.source (E.maps.into f))) ≠ 0 := by
  obtain ⟨f,hf⟩ := PacketSeries.selected_nonzero spec
  refine ⟨f,?_⟩
  change (E.F.left.column 0).vertical (E.identification.top (E.source (E.maps.into f))) ≠ 0
  rw [← E.top, ← E.vertical]
  exact fun h₀ => hf (E.image.injective (h₀.trans (map_zero E.image).symm))

include h in
theorem selected_equation (spec : E.maps.Specialization) :
    (E.maps.Acts ↔ X.Equation) ∧ (X.Equation → StarTest E.maps) ∧
    ClassicalConclusion E.maps E.F.compact.charts B E.identification := by
  obtain ⟨f,hf⟩ := E.selected_test spec
  obtain ⟨c,⟨hc,unit,img,path,inv⟩,_⟩ := h.2.2.2 ⟨_,hf⟩
  have full : ∀ x, E.maps.paired (E.maps.vertical x) = c • E.maps.vertical (E.maps.top x) := by
    intro x
    apply E.image.injective
    change E.image (E.maps.paired (E.maps.vertical x)) = E.image (c • E.maps.vertical (E.maps.top x))
    rw [E.paired_image, map_smul, E.vertical, E.vertical, E.top]
    exact path (E.source x)
  refine ⟨starScalar E.maps spec c hc full, fun eq => ⟨spec, eq, c, hc, full⟩,
    ⟨c,hc,unit,full⟩,h.1,c,hc,unit,img,full,inv,fun x => ?_,fun hb x => ?_⟩
  · rw [full, spec.2, map_smul]
  · have onto : Function.Surjective E.maps.into := even_surjective middle.model (middle.even hb)
    obtain ⟨y,rfl⟩ := onto x
    have top : E.maps.top (E.maps.into y) = E.maps.into y := by
      rw [spec.2, ite_eq_left hb, one_smul]
    exact ⟨top,by rw [full,top]⟩

include h in
/-- The marked packet comparison with the same bottom continuation as the
rational diagram, without an additional reordering model for naturality. -/
theorem selected (image : E.maps.SelectedImageInputs E.column)
    (trivial : ∀ p ∈ E.decomp.pieces, p.op.selfMap = 1)
    (even : Even X.b → E.decomp.mid = 1)
    (odd : ¬ Even X.b → ∀ x, E.decomp.mid (middle.ι x) = X.residualValue • middle.ι x) :
    Function.Bijective paired ∧ E.maps.Specialization ∧ (E.maps.Acts ↔ X.Equation) ∧
      (X.Equation → StarTest E.maps) ∧ ClassicalConclusion E.maps E.F.compact.charts B E.identification := by
  obtain ⟨head,nz,mult,compl,same⟩ := image
  have spec := selectedStandard X E.maps E.column rfl head nz mult compl same
    (E.decomp.stages E.column paired trivial) rfl even odd
  exact ⟨E.paired_bijective h,spec,E.selected_equation h spec⟩

end RefinedCompact
end Langlands.Endoscopy.CoTempered.MainDiagram
