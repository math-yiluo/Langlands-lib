import Langlands.Endoscopy.CoTempered.MixedSourceMatching
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PrincipalCuts PrincipalCuts.Rational
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
universe u v z
set_option maxHeartbeats 2400000

namespace MixedSourceMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

variable [CharZero F]

private theorem collect {Y : Tests.{u,u}} {rel : Y.Index → Y.Index → Prop}
    (y : Y.Test) (hy : ∀ i j, rel i j → Y.orbital i y = Y.orbital j y)
    {w : Y.Index →₀ ℂ} {i : Y.Index}
    (hw : Finsupp.mapDomain (Quot.mk rel) w = Finsupp.single (Quot.mk rel i) 1) :
    Finsupp.linearCombination ℂ Y.orbital w y = Y.orbital i y := by
  let ev : Quot rel → ℂ := Quot.lift (fun j => Y.orbital j y) hy
  have h := congrArg (Finsupp.linearCombination ℂ ev) hw
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single, one_smul] at h
  change Finsupp.linearCombination ℂ (fun j => Y.orbital j y) w = Y.orbital i y at h
  rw [← h]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem reverseGerms {X : SourceSpace F} {Y : StableSpace F} {A : LocalMatching X Y}
    {T : Type z} [TopologicalSpace T] (C : A.Parameters T) {τ : Equiv.Perm (A.N.rows Y.E)}
    (rev : Reverse.{u,v,z} C τ) (y : Y.tests.Test)
    (hy : ∀ p, Y.tests.orbital (τ p).val y = Y.tests.orbital p.val y)
    (t : T) : ∃ U : Set T, t ∈ U ∧ IsOpen U ∧ ∃ f : X.tests.Test,
      ∀ p : A.N.rows Y.E, C.value p ∈ U → A.rows.row p f = Y.tests.orbital p.val y := by
  obtain ⟨U,ht,ho,D,descent,coeff⟩ := rev t
  obtain ⟨f,hf⟩ := D.existsMatches descent y
  refine ⟨U,ht,ho,f,?_⟩
  intro p hp
  obtain ⟨q,hq,hc⟩ := coeff p hp
  have eq := D.rows.composite_apply A.rows q y f hf
  have e : (⟨q.val,q.property.choose⟩ : A.rows.regular) = p := Subtype.ext hq
  rw [e] at eq
  refine eq.symm.trans (collect (Y := Y.tests) y ?_ hc)
  intro i j hij
  rcases hij with hij | ⟨b,rfl,rfl⟩
  · have h := stableCovariance Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.s i j 1
      (by rw [map_one, one_mul]; exact hij) (Y.S.representatives i) (Y.S.representatives j)
    simp only [map_one, inv_one, Units.val_one, one_smul] at h
    exact (DFunLike.congr_fun h y).symm
  · exact hy b

end MixedSourceMatching
open MixedSourceMatching

theorem mixedSourceMatching : MixedSourceMatchingStatement.{u,v,z} := by
  intro F _ _ _ _ _ G H _ _ _ _ _ _ α P E S N M coh cen tor τ marked T _ _ C rev fwd
  let A := localData M coh cen tor
  have row (p : N.rows E) :
      (M.factors.matching M.sourceConverges M.targetConverges M.reps).row p = A.rows.row p := by
    have h := matchingCovariance orbitalCharacter G H H α (Iso.refl H) (Iso.refl H)
      N P E S M.factors M.compatible M.sourceConverges M.targetConverges
      (fun d => NormData.consistent (M.reps d)) M.reps p p 1 (by
        rw [map_one, one_mul]
        exact ⟨1, by rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]⟩)
    simp only [map_one, inv_one, Units.val_one, one_smul] at h
    exact h
  refine ⟨T, inferInstance, inferInstance, C.source, C.target, C.matching, ?_, ?_⟩
  · intro y hy t
    obtain ⟨U,ht,ho,f,h⟩ := reverseGerms C rev y hy t
    refine ⟨U,ht,ho,f,fun p hp => ?_⟩
    rw [row p]
    exact h p hp
  · intro yes f t
    obtain ⟨U,ht,ho,y,h⟩ := C.germs_of_covered (fwd yes) stableLocal f t
    refine ⟨U,ht,ho,y,fun p hp => ?_⟩
    rw [row p]
    exact h p hp

end Langlands.Endoscopy.CoTempered
