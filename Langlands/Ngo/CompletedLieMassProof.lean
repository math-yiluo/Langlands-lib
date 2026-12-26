import Langlands.Ngo.CompletedLieMass
import Langlands.Ngo.Counting.CompletedOrbitDescentProof
import Langlands.Ngo.Counting.CompletedOrbitModelProof
import Langlands.Ngo.KappaPicardMassProof

/-! # Assembling the local mass in completed coefficients -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.ActionStabilizer Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting TwistedCoset GroupoidCardinality Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
open GroupTheory

universe u v

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L RelativeVector.affine

open Endoscopy.TwistedConjugacy

namespace CompletedLieMass

private def continuousEquiv {B H : Type*} [Group B] [Group H] [TopologicalSpace B] (E : B ≃* H) :
    letI := TopologicalSpace.induced E.symm (inferInstance : TopologicalSpace B)
    B ≃ₜ* H := by
  let := TopologicalSpace.induced E.symm (inferInstance : TopologicalSpace B)
  exact { E, (E.symm.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩).symm with }

private theorem weight {Γ B X A : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group B] [MulDistribMulAction Γ B] [MulAction Γ X] [MulAction B X]
    [SMulDistribClass Γ B X] [CommGroup A] [MulDistribMulAction Γ A]
    {x : fixedPoints Γ X} (c : A ≃* isotropy B x)
    (hc : ∀ (σ : Γ) a, c.symm (σ • a) = σ • c.symm a)
    (χ : LocallyConstantH1 Γ A →* ℂˣ) (h : ∀ b : B, IsLocallyConstant (fun σ : Γ => σ • b))
    (p : Transporter B x) (z : Cocycle Γ A) (hz : IsLocallyConstant z.val)
    (he : ∀ σ, (c (z.val σ)).val = p.val⁻¹ * (σ • p.val)) :
    orbitWeight c.symm hc χ (invariant B x h p) = (χ (lcClass z hz) : ℂ) := by
  have eq : mapCocycle c.symm.toMonoidHom hc (transporterCocycle B x p) = z := by
    apply Subtype.ext
    funext σ
    apply c.injective
    change c (c.symm _) = _
    rw [c.apply_symm_apply]
    exact Subtype.ext (he σ).symm
  have ht : mapContinuousH1 c.symm.toMonoidHom hc (invariant B x h p) = lcClass z hz := by
    apply Subtype.ext
    exact congrArg (fun a : Cocycle Γ A => (Quotient.mk _ a : H1 Γ A)) eq
  unfold orbitWeight
  rw [ht]

private theorem twist {H : Type*} [Group H] (σ : H ≃* H) (U : Subgroup H)
    (hU : ∀ a ∈ U, σ a ∈ U) (q r : H ⧸ U)
    (h : ∀ g : H, q = QuotientGroup.mk g → r = QuotientGroup.mk (σ g)) :
    r = TwistedCoset.twist σ U hU 1 q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change r = QuotientGroup.mk (1 * σ g)
  rw [one_mul]
  exact h g rfl

private def relabel {α : Type*} {S T : Set α} (e : S = T) : S ≃ T where
  toFun a := ⟨a.val, e ▸ a.property⟩
  invFun a := ⟨a.val, e.symm ▸ a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  {J : CommGroupScheme (Spec (.of k))} (d : ReductiveLieOrbit J)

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

set_option maxHeartbeats 1100000 in
private theorem lieWeight (χ : TorusH1 k d.L J →* ℂˣ) (p : Transporter B x)
    (z : Cocycle Γ (affinePoints J.toGrp (CommAlgCat.of k d.L))) (hz : IsLocallyConstant z.val)
    (he : ∀ σ, (coefficientStabilizerEquiv d.L d.lie.adjointAction d.point d.centralizer
      (z.val σ)).val = p.val⁻¹ * (σ • p.val)) :
    lieOrbitWeight d χ (invariant B x (GaloisPoint.conjugate_isLocallyConstant k d.L d.G) p) =
      (χ (lcClass z hz) : ℂ) := by
  let b := coefficientStabilizerEquiv d.L d.lie.adjointAction d.point d.centralizer
  have hb (σ : Γ) (r : isotropy B x) : b.symm (σ • r) = σ • b.symm r := by
    apply b.injective
    rw [b.apply_symm_apply]
    apply Subtype.ext
    rw [coefficientStabilizerEquiv_conjugate]
    exact (congrArg (fun u : isotropy B x => σ • u.val) (b.apply_symm_apply r)).symm
  exact weight b hb χ (GaloisPoint.conjugate_isLocallyConstant k d.L d.G) p z hz he

end
end CompletedLieMass

set_option maxHeartbeats 12000000 in
/-- Apply the fixed group, integral model and stabilizer comparisons in the
completed action, then identify its twist weights by the transporter formula. -/
theorem completedLieMass : CompletedLieMassStatement.{u,v} := by
  intro k _ _ _ _ Fr hFr L ρ
  have hmodel := (completedOrbitModel k Fr hFr).2
  have hρ := (completedOrbitModel k Fr hFr).1
  refine ⟨hρ, ?_⟩
  intro J _ _ hJ d 𝓙 _ _ _ _ H σ U
  let : IsAffine d.G.X.left := by
    have := d.reductive.isAffineHom
    exact isAffine_of_isAffineHom d.G.X.hom
  let : LocallyOfFiniteType d.G.X.hom := by
    have := d.reductive.smooth
    infer_instance
  let B := d.G.affinePoints (CommAlgCat.of k d.L)
  let Γ := Gal(d.L/k)
  let X := cover k d.L ⟶ d.lie.X
  let Y := cover k L ⟶ d.lie.X
  let := galoisOnSections d.L d.lie.X
  let := actionOnSections d.L d.lie.adjointAction
  let := galoisOnSections L d.lie.X
  let := actionOnSections L d.lie.adjointAction
  let : SMulDistribClass Γ B X := galoisOnSections_distrib d.L d.lie.adjointAction
  intro y c s V hV htest M _ τ hτ _ D hD ha
  let x := fixedSection d.L d.point
  have horbit := completedOrbitDescent k Fr hFr d.L d.G
  let E := horbit.choose
  have hE := horbit.choose_spec.1
  have hf := horbit.choose_spec.2 d.lie.X d.lie.adjointAction
  have hθ := hf.1
  let f := hf.2.choose
  have hext := hf.2.choose_spec.1
  have heq := hf.2.choose_spec.2.1
  have ho := hf.2.choose_spec.2.2 d.point J hJ d.centralizer
  have horb := ho.1
  have htr := ho.2
  have hx : (f x).val = y := hext d.point
  have hu := hmodel d.L d.inducing d.G d.model E hE
  have hU := hu.1
  have hlang := hu.2.1
  have hint := hu.2.2.1
  have hc := hu.2.2.2 d.lie.X d.lie.adjointAction d.point (f x).val hx J d.centralizer 𝓙
  have hlJ := hc.1
  let C := hc.2.choose
  have hC := hc.2.choose_spec.1
  have hσ := hc.2.choose_spec.2.1
  have hmap := hc.2.choose_spec.2.2
  have hK := (completedSections k Fr hFr d.L d.lie.X).1
  have test (p : fixedPoints Γ X) : (f p).val ∈ V ↔ p.val ∈ lieUnitSet d.model d.integralLie d.lie d.L := by
    obtain ⟨z, rfl⟩ := hK.2 p
    rw [hext, htest]
    exact (mem_lieUnitSet d.model d.integralLie d.lie d.L z).symm
  let D' : M ≃ ↥(locus U (f x).val V) :=
    D.trans (CompletedLieMass.relabel (congrArg (fun a => locus U a V) hx.symm))
  have action (a : rationalPoints (baseChanged k L J.toGrp)) (m : M) : (D' (picardClass 𝓙 L a • m)).val = (C a).val • (D' m).val := by
    rw [hC]
    change (D (picardClass 𝓙 L a • m)).val = (c a).val • (D m).val
    exact ha a m
  let : TopologicalSpace B := d.G.affinePointsTopologicalSpace _
  let : IsTopologicalGroup B := d.G.affinePointsIsTopologicalGroup _
  let : TopologicalSpace (rational σ) := TopologicalSpace.induced E.symm inferInstance
  let : IsTopologicalGroup (rational σ) := isTopologicalGroup_induced E.symm
  let : MeasurableSpace (rational σ) := borel _
  let : BorelSpace (rational σ) := ⟨rfl⟩
  let P : PicardData.{u,u,u,v} d 𝓙 := {
    Ω := L
    ρ := ρ
    hρ := hρ
    H := H
    σ := σ
    Y := Y
    θ := MulAction.toPerm ρ
    compatY := hθ
    E := CompletedLieMass.continuousEquiv E
    f := f
    equivariant := heq
    orbit_iff := horb
    U := U
    V := V
    stableU := hU
    langU := hlang
    stableV := hV
    integral_iff := hint
    test_iff := test
    c := C
    conjugate := hσ
    langJ := hlJ
    M := M
    τ := τ
    compatM := hτ
    D := D'
    twistD := fun m => CompletedLieMass.twist σ U hU (D m).val (D (τ m)).val (hD m)
    actionD := action
    extension := hmap
    transport := htr }
  have hfin : GroupoidCardinality.IsFinite (TwistedGroupoid s τ hτ) := by
    with_reducible_and_instances exact P.finite
  refine ⟨hfin, ?_⟩
  let : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
  let : MeasurableSpace (rationalPoints J.toGrp) := borel _
  intro dt _ vol
  refine ⟨?_, ?_⟩
  · have h := P.count_eq dt
    unfold PicardData.count at h
    with_reducible_and_instances exact h
  intro e hclass χ ω hω he
  suffices hm : P.MatchesWeight χ ω by
    have h := kappaPicardMass P dt χ ω hω hm
    unfold PicardData.weightedCount at h
    with_reducible_and_instances exact h
  intro p g hg j hj
  let q : fixedPoints Γ X := ⟨p.val • x.val, p.property⟩
  have hchi := hclass d.G d.lie.X d.lie.adjointAction d.point d.centralizer p
  let z := hchi.choose
  have hz := hchi.choose_spec.choose
  have hcoc := hchi.choose_spec.choose_spec.1
  have htrans := hchi.choose_spec.choose_spec.2
  let w := (hK.2 q).choose
  have hw := (hK.2 q).choose_spec
  have hp : d.lie.adjointAction.act p.val x.val = (fixedSection d.L w).val := congrArg Subtype.val hw.symm
  have hg' : d.lie.adjointAction.act g y = (fixedSection L w).val := by
    change (g : H) • (f x).val = (f q).val at hg
    rw [hx, ← hw, hext] at hg
    exact hg
  let a := C.symm j
  have hj' : (g : H)⁻¹ * σ g = (c a).val := by
    change (g : H)⁻¹ * σ g = (j : stabilizer H (f x).val).val at hj
    exact hj.trans ((congrArg Subtype.val (C.apply_symm_apply j)).symm.trans (hC a))
  have hwgt := he _ _ (htrans w g hp hg' a hj')
  refine Eq.trans ?_ (congrArg (fun u : ℂˣ => (u : ℂ)) hwgt)
  exact CompletedLieMass.lieWeight d χ p z hz hcoc

end Langlands.Ngo
