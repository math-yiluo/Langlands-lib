import Langlands.Ngo.PicardWeight
import Langlands.Ngo.Counting.TransporterClassProof

/-! # Matching the Frobenius character on transporters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit
open GroupTheory

universe u w t l

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

namespace Nonstandard.ReductiveLieOrbit.PicardData
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
variable {J : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left]
  {d : ReductiveLieOrbit J}
  {𝓙 : IntegralModel ↥𝒪[k] k J.toGrp} (P : PicardData.{u,w,t,l} d 𝓙)

local notation "B" => d.G.affinePoints (CommAlgCat.of k d.L)
local notation "X" => (cover k d.L ⟶ d.lie.X)
local notation "Γ" => (d.L ≃ₐ[k] d.L)
local notation "x" => (fixedSection d.L d.point)

private local instance : IsAffine d.G.X.left := by
  have := d.reductive.isAffineHom
  exact isAffine_of_isAffineHom d.G.X.hom
private local instance : LocallyOfFiniteType d.G.X.hom := by
  have := d.reductive.smooth
  infer_instance
private local instance : MulAction Γ X := galoisOnSections d.L d.lie.X
private local instance : MulAction B X := actionOnSections d.L d.lie.adjointAction
private local instance : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction

attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ groupH actionY
  topQ groupTopQ measQ borelQ actionM skeleton

private local instance : IsSepClosure k d.L := ⟨d.closedL, inferInstance⟩
local notation "A" => affinePoints J.toGrp (CommAlgCat.of k d.L)
local notation "s" => picardAut 𝓙 P.Ω P.ρ P.hρ
local notation "Y" => torusAction k d.L J

private theorem comparison (c : TwistCoinvariants s ≃* Multiplicative (Y).Coinvariants)
    (h : P.HasWeightCoordinates c) : P.WeightComparison c := by
  obtain ⟨I, Fr, i, j, e, hI, hFr, hact, hcoord, he, hdual⟩ := h
  let E := coefficientStabilizerEquiv d.L d.lie.adjointAction d.point d.centralizer
  have hι : ∀ (σ : Γ) a, E.symm (σ • a) = σ • E.symm a := by
    intro σ a
    apply E.injective
    rw [E.apply_symm_apply]
    apply Subtype.ext
    rw [coefficientStabilizerEquiv_conjugate]
    exact (congrArg (fun b : isotropy B x => σ • b.val) (E.apply_symm_apply a)).symm
  have ht := Counting.transporterClass Γ I Fr B X x
    (GaloisPoint.conjugate_isLocallyConstant k d.L d.G) A E.symm hι hI P.H P.σ i hFr
    P.Y (fun p => (P.f p).val) hact _ j _ s (picardClass 𝓙 P.Ω) (picardProjection 𝓙 P.Ω P.c)
    (picardProjection_aut 𝓙 P.Ω P.ρ P.hρ P.σ P.c P.conjugate) (by
      intro a u v hu ha
      refine ⟨P.c (j a), (hcoord a u ?_).symm, picardProjection_apply 𝓙 P.Ω P.c _⟩
      change u.val = (E a.val).val
      rw [ha, E.apply_symm_apply, hu]) e he
  let w := fun ξ : fixedDual Y => ((onCoinvariants Y ξ).comp c.toMonoidHom).comp
    (CommGroup.torsion (TwistCoinvariants s)).subtype
  have hm (ξ : fixedDual Y) (χ : TorusH1 k d.L J →* ℂˣ)
      (hw : w ξ⁻¹ = χ.comp e.symm.toMonoidHom) : P.MatchesWeight χ (P.picardWeight c ξ) := by
    intro b g hg a ha
    let z := mapContinuousH1 E.symm.toMonoidHom hι
      (invariant B x (GaloisPoint.conjugate_isLocallyConstant k d.L d.G) b)
    have hz := DFunLike.congr_fun hw (e z)
    change onCoinvariants Y ξ⁻¹ (c (e z).val) = χ (e.symm (e z)) at hz
    have hb : (e z).val = twistClass s (picardProjection 𝓙 P.Ω P.c a) := ht b g hg a ha
    rw [hb, e.symm_apply_apply] at hz
    exact congrArg Units.val hz.symm
  refine ⟨?_, ?_, ?_⟩
  · intro ξ a
    exact congrArg ((onCoinvariants Y ξ⁻¹).comp c.toMonoidHom) (Counting.twistClass_apply s a)
  · intro ξ χ hχ
    obtain ⟨d', hd, _, hw⟩ := hdual.1.exists
    apply hm
    have eq : (torsionRestriction Y ξ).comp d'.toMonoidHom = χ := by
      ext z : 1
      exact (hd ξ z (χ z)).2 ((hχ z _).1 rfl)
    exact (hw ξ).trans (congrArg (fun f => MonoidHom.comp f e.symm.toMonoidHom) eq)
  · intro χ
    obtain ⟨ξ, hw⟩ := hdual.2 χ
    exact ⟨ξ, hm ξ χ hw⟩

end Nonstandard.ReductiveLieOrbit.PicardData

/-- Pullback of the inverse parameter matches the orbital weights. -/
theorem picardWeight : PicardWeightStatement.{u,w,t,l} := by
  intro k _ _ _ _ J _ d 𝓙 P
  exact P.comparison

end Langlands.Ngo
