import Langlands.GroupScheme.BaseChangeReflection
import Langlands.Stabilization.Geometric.Descent.BoundedParts
import Langlands.Stabilization.Geometric.Descent.FibreSlice
import Langlands.Stabilization.Geometric.RecursiveCentralSources

/-! # Bounded central origins and the choice of centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {k : Type u} [Field k] [CharZero k] {G : MultipleGroup k}

/-- Equality in one component of points presented by two centres propagates
through the frames to every component. -/
theorem Centre.onPoints_eq_of_eq {C D : Centre G} {z : rationalPoints C.Z.toGrp}
    {w : rationalPoints D.Z.toGrp} {i : G.Index} (h : C.onPoints i z = D.onPoints i w)
    (j : G.Index) : C.onPoints j z = D.onPoints j w := by
  let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (barSpec k).hom
  have hfpqc := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Surjective (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.1
  have : Flat (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap k (AlgebraicClosure k))
  have : Epi a := Over.epi_of_epi_left _
  obtain ⟨f,hf,_⟩ := G.isClass
  have he (B : Centre G) (b : rationalPoints B.Z.toGrp) :
      (f.ψ j i).toFun (𝟙 (barSpec k)) (a ≫ B.onPoints i b) = a ≫ B.onPoints j b := by
    simp only [Centre.onPoints, rationalPoints.map_apply, ← Category.assoc]
    exact B.compatible f hf j i _ _
  apply (cancel_epi a).mp
  rw [← he C z,h,he D w]

end Field

section Global

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)}

/-- Re-present a bounded rational point in a prescribed centre. The
comparison holds even at local components outside the chosen tuple. -/
theorem GlobalCentre.exists_bounded_eq (C D : GlobalCentre G) (i : G.Index)
    (z : C.boundedOutside S) : ∃ w : D.boundedOutside S,
      D.onPoints i w.val = C.onPoints i z.val ∧
      ∀ v j, D.atComponent v j w.val = C.atComponent v j z.val := by
  have hm : C.onPoints i z.val ∈ (Langlands.GroupScheme.center (G.component i).G).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [← (C.represents i).2]
    exact ⟨_,rfl⟩
  rw [← (D.represents i).2] at hm
  obtain ⟨w,hw⟩ := hm
  change D.onPoints i w = C.onPoints i z.val at hw
  have he (v : Place F) (j : (G.localGroup v).Index) :
      D.atComponent v j w = C.atComponent v j z.val := by
    have hi : D.atComponent v ((G.localization v).index i) w =
        C.atComponent v ((G.localization v).index i) z.val := by
      rw [D.atComponent_index,C.atComponent_index,hw]
    exact Centre.onPoints_eq_of_eq (C := D.localCentre v) (D := C.localCentre v)
      (z := D.rationalAt v w) (w := C.rationalAt v z.val) (i := (G.localization v).index i) hi j
  refine ⟨⟨w,?_⟩,hw,he⟩
  intro v hv j
  rw [he]
  exact z.property v hv j

end Global

namespace Descent

variable {F : Type} [Field F] [NumberField F] {G Gq : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Gq} {ζ : q.globalKernel.Character}

/-- Pass from the localized quotient class of the origin to actual
membership in the semisimple class modulo the central torus. -/
theorem CentralOrigin.mem {c : ζ.SS S} (O : CentralOrigin q c) (Q : GlobalCentre G)
    (hS : ∀ v : NumberField.InfinitePlace F, Sum.inl v ∈ S) :
    ∃ z : Q.boundedOutside S,
      (⟨G.indices S O.i,Q.atIndices S (G.indices S O.i) z.val⟩ : G.Points S) ∈ c.val := by
  obtain ⟨z,hz,_⟩ := O.centre.exists_bounded_eq Q O.i O.z
  refine ⟨z,?_⟩
  rw [Q.atIndices_indices,hz,← projectClass_eq_quotientClass_iff hS]
  refine Eq.trans ?_ O.localizes
  exact congrArg (fun a : Gq.Points S =>
    (⟨a.1, ConjClasses.mk a.2⟩ : LocalComponentClasses Gq S))
      (q.quotientAt_eq S O.i (O.centre.onPoints O.i O.z.val))

variable {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {C : CoefficientFamilies.{0,0,0,0} D} {M : CoefficientSystem.{0,0,0,0} F}

/-- The arithmetic lifting condition on bounded parts suffices for all
extended elliptic labels, in any centre used for translation. -/
theorem RealizesCentralParts.origins (hr : RealizesCentralParts q ζ S)
    (X : M.Resolved) (ht : ∀ A ∈ X.cases, ∀ e, PreservesBoundedParts (A.C.proper.aux e))
    (ha : (⟨G,q.globalKernel,ζ,S,T,D,C⟩ : CoefficientCase F) ∈ X.cases)
    (Q : GlobalCentre G) : BoundedOrigins q C Q := by
  intro a he _ hc
  have hb := (boundedParts X ht _ ha).2 a he
  obtain ⟨O⟩ := hr a.1 hb (D.semisimple a) (D.liesOver a) hc
  obtain ⟨z,hz⟩ := O.mem Q T.arch
  exact ⟨z,_,hz⟩

/-- The quotient required for descent, specified using the arithmetic
lifting property of parts independently of the choice of centre. -/
inductive RationalQuotientInputs :
    {Z : GlobalCentralTorus G} → {χ : Z.Character} → {U : GeometricTests χ S} →
    {B : DistributionBasis χ S U} → CoefficientFamilies.{0,0,0,0} B → Prop where
  | ofExtension {H : GlobalKGroup F} (p : GlobalCentralExtension G H)
      {χ : p.globalKernel.Character} {U : GeometricTests χ S} {B : DistributionBasis χ S U}
      {L : CoefficientFamilies.{0,0,0,0} B} (hr : RealizesCentralParts p χ S)
      (hn : NoncentralComparison p L) : RationalQuotientInputs L

theorem RationalQuotientInputs.quotient {Z : GlobalCentralTorus G} {χ : Z.Character}
    {U : GeometricTests χ S} {B : DistributionBasis χ S U} {L : CoefficientFamilies.{0,0,0,0} B}
    (R : RationalQuotientInputs L) (X : M.Resolved)
    (ht : ∀ A ∈ X.cases, ∀ e, PreservesBoundedParts (A.C.proper.aux e))
    (ha : (⟨G,Z,χ,S,U,B,L⟩ : CoefficientCase F) ∈ X.cases)
    (Q : GlobalCentre G) : QuotientInputs Q L := by
  cases R with
  | ofExtension p hr hn => exact .ofExtension p (hr.origins X ht ha Q) hn

end Descent

namespace CoefficientSystem.Resolved

open Descent

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {X : M.Resolved} {A : CoefficientCase.{0,0,0,0} F}

/-- Inputs specified before choosing the centres of the simultaneous action. -/
structure RationalCaseInputs (A : CoefficientCase.{0,0,0,0} F) where
  unramified : A.ζ.TrivialOnBoundedOutside A.V
  normalization : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularNormalization
  basis : A.G.toMultipleGroup.IsQuasiSplit → A.D.RegularStableBasis
  transfer : A.C.proper.Matches
  preserves : ∀ e, PreservesBoundedParts (A.C.proper.aux e)
  quotient : RationalQuotientInputs A.C

def rationalCaseInputs (U : M.CentralActions)
    (J : ∀ B ∈ X.cases, RationalCaseInputs B) (ha : A ∈ X.cases) : X.CaseInputs U ha where
  unramified := (J A ha).unramified
  normalization := (J A ha).normalization
  basis := (J A ha).basis
  transfer := (J A ha).transfer
  quotient := (J A ha).quotient.quotient X (fun B hb => (J B hb).preserves) ha _

end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
