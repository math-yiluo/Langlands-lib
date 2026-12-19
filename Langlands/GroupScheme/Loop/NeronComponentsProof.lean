import Langlands.GroupScheme.Loop.NeronComponents
import Langlands.GroupScheme.Loop.NeutralComponentsProof
import Langlands.GroupScheme.Loop.PositiveImageProof
import Langlands.AlgebraicGeometry.IndSchemeTopologyProof

/-! # Discreteness of the connected model and the component comparison -/

noncomputable section

universe u v w

open CategoryTheory Opposite _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] [IsAlgClosed K] {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)

/-- Geometric points of finite type presentations are closed. -/
theorem geometricT1 (hP : P.FiniteType) : @T1Space _ P.geometricTopology := by
  let A := CommAlgCat.of (CommRingCat.of K) K
  let _ := P.geometricTopology
  have hbase : ((algSpec (CommRingCat.of K)).obj (op A)).hom = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  constructor
  intro x
  apply isOpen_compl_iff.mp
  apply ((geometricTopology_spec P).1 _).mpr
  intro n
  have : LocallyOfFiniteType (P.X n).hom := (hP n).1
  by_cases h : x ∈ Set.range (P.points n A)
  · obtain ⟨y, rfl⟩ := h
    have he : IsClosedImmersion y.left :=
      isClosedImmersion_of_comp_eq_id (P.X n).hom y.left ((Over.w y).trans hbase)
    refine ⟨(Set.range y.left)ᶜ, y.left.isClosedEmbedding.isClosed_range.isOpen_compl, ?_⟩
    ext z
    change (P.stageValue n z ∉ Set.range y.left) ↔ P.points n A z ≠ P.points n A y
    apply not_congr
    constructor
    · rintro ⟨w, hw⟩
      apply congrArg (P.points n A)
      apply Over.OverMorphism.ext
      apply ext_of_apply_closedPoint_eq (P.X n).hom ((Over.w z).trans hbase) ((Over.w y).trans hbase)
      have ew : w = IsLocalRing.closedPoint K :=
        @Subsingleton.elim (PrimeSpectrum K) inferInstance _ _
      subst w
      exact hw.symm
    · intro eq
      rw [P.injective n A eq]
      exact ⟨_, rfl⟩
  · refine ⟨Set.univ, isOpen_univ, ?_⟩
    ext y
    exact iff_of_true (Set.mem_univ _) (fun e => h ⟨y, e⟩)

end Langlands.IndSchemePresentation

namespace Langlands.GroupScheme.Loop

open FppfTorsor Langlands.Topology RelativeIdentityComponent

private theorem discrete_of_finite_kernel {X : Type v} [Group X] [TopologicalSpace X]
    [SeparatelyContinuousMul X] [T1Space X] {Y : Type w} [Group Y] [TopologicalSpace Y]
    [DiscreteTopology Y] (f : X →* Y) (hf : Continuous f) (h : (f.ker : Set X).Finite) :
    DiscreteTopology X := by
  have ho : IsOpen (f.ker : Set X) := (isOpen_discrete ({1} : Set Y)).preimage hf
  apply discreteTopology_of_isOpen_singleton_one
  have hc : IsClosed ((f.ker : Set X) \ {1}) := h.sdiff.isClosed
  rw [← Set.sdiff_sdiff_cancel_left (show ({1} : Set X) ⊆ f.ker from Set.singleton_subset_iff.mpr f.ker.one_mem)]
  exact ho.sdiff hc

private theorem neutral_discrete {K : Type u} [Field K] [IsAlgClosed K]
    (ht : TwistedTorsorStatement.{u})
    (N G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj N.X] [IsCommMonObj G.X] [Smooth N.X.hom] [Smooth G.X.hom]
    [IsAffineHom N.X.hom] [IsAffineHom G.X.hom]
    (j : N ⟶ G) (hj : IsRelativeIdentityComponent G j)
    (hc : ConnectedSpace ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G).X.left)
    (Q : IndSchemePresentation (grassmannian N)) (R : IndSchemePresentation (grassmannian G))
    (hQ : Q.FiniteType) (hR : @DiscreteTopology _ R.geometricTopology) :
    @DiscreteTopology _ Q.geometricTopology := by
  let A := CommAlgCat.of (CommRingCat.of K) K
  let X := (Picard.functorOfTwists ht N).obj A
  let Y := (Picard.functorOfTwists ht G).obj A
  let : TopologicalSpace X := Q.geometricTopology
  let : TopologicalSpace Y := R.geometricTopology
  have : T1Space X := Q.geometricT1 hQ
  have : SeparatelyContinuousMul X := picardTranslations ht N Q
  have : DiscreteTopology Y := hR
  obtain ⟨hfin, _, _, δ, p, _, he, _, hk, _⟩ := neutralCosets ht G N j hj hc
  have hp : Continuous p := by
    rw [show ⇑p = ⇑((mapGroupOfTwists ht j).app A) from funext he]
    exact (IndSchemePresentation.geometricContinuity Q).1 R _
  apply discrete_of_finite_kernel p hp
  rw [← hk]
  exact Set.finite_range δ

set_option maxHeartbeats 1200000 in
/-- The kernel is open by discreteness of the connected model and preirreducible
by positive loop interpolation. This identifies the actual component group. -/
theorem neronComponents : NeronComponentsStatement.{u} := by
  intro K _ _ ht J N G _ _ _ _ _ _ _ _ _ i j hj hc hi P Q R hQ A hR p Z
  let X := (Picard.functorOfTwists ht J).obj A
  let Y := (Picard.functorOfTwists ht N).obj A
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := Q.geometricTopology
  have hd : DiscreteTopology Y := neutral_discrete ht N G j hj hc Q R hQ hR
  have hloop : IsLoopMap i (mapGroupOfTwists ht i) :=
    fun B g => extendClass_ofLoop ht i (A := B) g
  have hs : Function.Surjective p := hloop.surjective hi fieldCosetComparison K
  have hp : Continuous p := (IndSchemePresentation.geometricContinuity P).1 Q (mapGroupOfTwists ht i)
  have ho : IsOpen Z := (isOpen_discrete ({1} : Set Y)).preimage hp
  have hirr : IsPreirreducible Z := by
    let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
    have hsp := smoothBaseChange _ G inferInstance N j hj _ (Spec.algebraMap (PowerSeries K) K)
    exact positiveImage J N i _ P hi hloop (connectedSpace_of_isRelativeIdentityComponent hsp)
  have hmul : SeparatelyContinuousMul X := picardTranslations ht J P
  have hcl : IsClopen Z := ⟨p.ker.isClosed_of_isOpen ho, ho⟩
  refine ⟨hd, hs, ho, hirr, ?_, hmul, ?_⟩
  · exact Set.Subset.antisymm (hirr.isPreconnected.subset_connectedComponent p.ker.one_mem)
      (hcl.connectedComponent_subset p.ker.one_mem)
  · exact (componentGroup_spec X).2.2.2 Y p hs ho hirr.isPreconnected

end Langlands.GroupScheme.Loop
