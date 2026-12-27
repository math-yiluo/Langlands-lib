import Langlands.Stabilization.Geometric.Descent.DerivedOrbit

/-! # Identifying the derived coordinate on the identity fibre -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient CentralPeriod GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {P : DerivedSystem M}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {h : G.toMultipleGroup.IsQuasiSplit} {J : DerivedPair P A h}

namespace StableBase.Term

variable {d : B.Fibre} {p : B.Representative d} {Y : Term W p}

/-- Transport of plain tests at the identity. The induced pullback preserves
 the derived image, and the two comparisons of derived germs can be made
 simultaneously with Jordan descent. -/
structure IdentityTransport (K : Y.Pair P) (J : DerivedPair P A h) where
  E : EllipticTransport M K.basis J.basis
  identity : ∀ p, (globalCharacter Y.H).IsUnipotentPart S p →
    (globalCharacter G).IsUnipotentPart S (E.basis.part p)
  image : ∀ v ∈ J.plain.image, v.comp E.basis.test.toLinearMap ∈ K.plain.image
  germs : ∀ u : Y.slice.U.space, ∃ f g,
    K.fixed.sameGerm K.matching.plain f u ∧
    J.fixed.sameGerm J.matching.plain (E.basis.test f) g ∧
    Y.slice.J.ambientGerm A .stable g = Y.slice.J.descendantGerm Y.slice.D .stable u

namespace IdentityTransport

variable {K : Y.Pair P} (L : IdentityTransport K J) (a : ↥J.plain.labels)

def pullback : K.plain.image :=
  ⟨(J.plain.vector a).val.comp L.E.basis.test.toLinearMap, L.image _ (J.plain.vector a).property⟩

theorem pulled (ha : (J.bijection a).val.val = e) :
    (K.matching.equiv (L.pullback a)).val = Y.slice.D.stableUnip Y.a := by
  apply LinearMap.ext
  intro u
  obtain ⟨f, g, hf, hg, hu⟩ := L.germs u
  rw [K.matching.equiv_apply _ hf]
  change J.basis.stableUnip a.val (L.E.basis.test f) = _
  rw [(J.matching.labels_iff J.aligned a (J.bijection a)).mp rfl _ g hg]
  change A.endoscopic (J.bijection a).val.val g = _
  rw [ha, Y.decomposition]
  exact Y.slice.R.transport_eval (E := Y.slice.D.endoscopic Y.a.val)
    (show Y.slice.D.endoscopic Y.a.val ∈ Set.range Y.slice.D.stableUnip from ⟨Y.a, rfl⟩) hu

set_option maxHeartbeats 800000 in
/-- The corresponding coordinate occurs among the selected labels. No
 nonvanishing hypothesis on its coefficient is needed. -/
theorem occurs (ha : (J.bijection a).val.val = e) :
    ∃ b : ↥(Y.derivedOrbit K).labels,
      L.E.basis.onUnipotents L.identity b.val = a.val := by
  have hp := L.pulled a ha
  have hy : Y.a ∈ K.fixed.labels := by
    change Y.slice.D.stableUnip Y.a ∈ K.fixed.image
    rw [← hp]
    exact (K.matching.equiv (L.pullback a)).property
  let c : ↥K.fixed.labels := ⟨Y.a, hy⟩
  let b := K.bijection.symm c
  have hb : K.bijection b = c := K.bijection.apply_symm_apply _
  have hm : b.val ∈ K.selected Y.indices := by
    refine (K.mem_selected _ _).mpr ⟨b.property, ?_⟩
    change (K.bijection b).val ∈ Y.indices
    rw [hb]
    apply (Set.Finite.mem_toFinset _).mpr
    exact ⟨1, congrArg (fun t : Equiv.Perm ↥Y.slice.D.Δunip => t Y.a)
      (map_one (Y.slice.compatible.globalAction Y.slice.surjective (q.index B.i) p.image
        (q.quotientAt_eq S B.i p.s)))⟩
  have he : K.plain.vector b = L.pullback a := by
    apply K.matching.equiv.injective
    exact (K.matching.vector_labels K.aligned b).symm.trans
      ((congrArg K.fixed.vector hb).trans (Subtype.ext hp.symm))
  refine ⟨⟨b.val, hm⟩, ?_⟩
  apply J.basis.stableUnip.injective
  apply LinearMap.ext
  intro f
  obtain ⟨u, rfl⟩ := L.E.basis.test.surjective f
  exact (L.E.basis.onUnipotents_apply L.identity b.val u).trans
    (congrArg (fun v : K.plain.image => v.val u) he)

end IdentityTransport
end StableBase.Term

namespace CharacterReduction.Partition

variable {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {X : CharacterReduction M V J.basis A} {Y : StableSum W (X.fixed W.b) B}
    {D : Y.DerivedPairs P} {R : QuotientChoices Q}
    {f : normOne q.globalKernel S → J.tests.space} {g : T.space}
    {L : (Y.derivedOrbits D).Test V g} (N : X.Partition R f L)
    {I : Set (EllipticCase.{0,0,0,0} F)}

/-- Comparison (2.14) at the canonical pair of derived labels. -/
theorem derived_compare (hM : M.Inputs) (ih : InductionHypothesis G I)
    (hc : X.aux.Covered W.b I) (hI : X.aux.InvariantPeriods m W.b)
    (hp : Projects V (f 1) g) (hg : g ∈ T.adm) (hf : ∀ z, f z ∈ J.tests.adm)
    (ht : ∀ z x, (f z).val x = (f 1).val (shift z x))
    (hn : N.Cancels) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hne : A.endoscopic e g ≠ 0) (a : ↥J.plain.labels) (ha : (J.bijection a).val.val = e)
    (he : e ∈ A.Δunip)
    (E : StableBase.Term.IdentityTransport (D (B.unipotentOrigin he).fibre
      (by rw [(B.unipotentOrigin he).indicator Y]; exact one_ne_zero)) J)
    (hform : ∀ u ∈ ((Y.derivedOrbits D).atOne he).tests.adm,
      (E.E.left W.b).invariantForm elliptic u =
        (E.E.right W.b).invariantForm elliptic (E.E.basis.test u)) :
    (J.plainC W).bEll h a.val.val = (J.fixedC W).bEll h (J.bijection a).val.val := by
  obtain ⟨b, hb⟩ := E.occurs a ha
  have hv := N.unipotent_compare hM ih hc hI hp hg hf ht hn hsc hne he E.E E.identity hform b
  rw [ha]
  exact (congrArg (fun t : ↥J.basis.Δunip => (J.plainC W).bEll h t.val) hb.symm).trans hv

end CharacterReduction.Partition
end Langlands.Stabilization.Geometric.Descent
