import Langlands.Stabilization.Geometric.Descent.StableCentralShift
import Langlands.Stabilization.Geometric.Descent.StablePeriodExtraction
import Langlands.Stabilization.Geometric.Descent.StableOrbitTransport
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit

/-! # Unipotent coefficient comparison from the identity fibre -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod GeometricRange TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE}

namespace StableBase

variable (B : StableBase A e) (he : e ∈ A.Δunip)

include he in
theorem projects_one : B.x = 1 := by
  obtain ⟨c, hc, h⟩ := B.block
  have hy : (⟨G.indices S B.i, B.y.val⟩ : G.Points S) ∈ c.val := by
    rw [h]
    exact ⟨1, 1, by simp⟩
  have hid := (GlobalCentralTorus.Character.isUnipotentPart_iff hc).mp
    ((A.mem_ΔEunipSupport_iff_part _).mp he.1)
  have hk := (GlobalCentralTorus.isIdentityClass_iff_mem_range hy).mp hid
  have hp : q.pointsAt S (G.indices S B.i) B.y.val = 1 := by
    rw [← MonoidHom.mem_ker, q.pointsAt_ker]
    exact hk
  exact Eq.mp (congrArg (fun u : Q.Points S => u.2 = 1) B.projects) hp

/-- The identity of the quotient gives a bounded stable lift at any unipotent label. -/
def unipotentOrigin (he : e ∈ A.Δunip) : B.CentralOrigin where
  x := 1
  central := (center _).carrier _ |>.one_mem
  bounded := (Q.boundedOutside_one (q.index B.i) T.arch).descent
  localizes := by
    constructor
    · intro n ρ
      unfold Lie.IsGeometricallySemisimpleMatrix
      rw [map_one, Matrix.GeneralLinearGroup.coe_one, Matrix.map_one, Matrix.toLin'_one]
      · exact Module.End.isSemisimple_id
      · exact map_zero _
      · exact map_one _
    · intro v
      rw [B.projects_one he, map_one]
      exact stableConjugate_of_isConj _ (IsConj.refl _)

end StableBase

variable {B : StableBase A e}

namespace StableSum.PlainOrbits

variable {C : CoefficientFamilies.{0,0,0,0} A} {Y : StableSum W C B}
    (O : Y.PlainOrbits) (he : e ∈ A.Δunip)

/-- The orbit selected by the identity, with its actual trivial-datum basis. -/
abbrev atOne := O.orbit (B.unipotentOrigin he).fibre
  (by rw [(B.unipotentOrigin he).indicator Y]; exact one_ne_zero)

theorem subsingleton_atOne : Subsingleton ↥(O.atOne he).labels := by
  have := (B.unipotentOrigin he).subsingleton_indices Y (B.unipotentOrigin he).fibre
    (by rw [(B.unipotentOrigin he).indicator Y]; exact one_ne_zero)
  exact (O.atOne he).matchLabel.injective.subsingleton

theorem sum_atOne (R : QuotientChoices Q) :
    ∑ᶠ d, O.summand R d = ∑ a : ↥(O.atOne he).labels, (O.atOne he).coefficient a := by
  let Z := B.unipotentOrigin he
  let d := Z.fibre
  have hd : (Y.rep d).indicator ≠ 0 := by rw [Z.indicator Y]; exact one_ne_zero
  have := Z.unique
  have hc := Z.connected Y d
  have : Subsingleton (StableComponents (Q.component (q.index B.i)).reductive (Y.rep d).image) :=
    (Components.model _).subsingleton_of_connected
  rw [finsum_eq_single _ d (fun i hi => (hi (Subsingleton.elim i d)).elim), summand,
    dite_eq_left hd, Z.ratio Y R d]
  simp only [Z.indicator Y d, Nat.card_unique, Nat.cast_one, inv_one, one_mul]
  rfl

end StableSum.PlainOrbits

namespace CharacterReduction.Partition

variable {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume} {V : LiftVolume m}
    {X : CharacterReduction M V D A} {Y : StableSum W (X.fixed W.b) B}
    {O : Y.PlainOrbits} {R : QuotientChoices Q}
    {f : normOne q.globalKernel S → U.space} {g : T.space} {L : O.Test V g}
    (N : X.Partition R f L)
    {I : Set (EllipticCase.{0,0,0,0} F)} (hM : M.Inputs)
    (ih : InductionHypothesis G I) (hc : X.aux.Covered W.b I)
    (hI : X.aux.InvariantPeriods m W.b)
    (hp : Projects V (f 1) g) (hg : g ∈ T.adm) (hf : ∀ z, f z ∈ U.adm)
    (ht : ∀ z x, (f z).val x = (f 1).val (shift z x))
    (hn : N.Cancels) (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hne : A.endoscopic e g ≠ 0) (he : e ∈ A.Δunip)

include hM ih hc hI hp hg hf ht hn hsc hne in
/-- At the identity the period is a sum on a subsingleton. In particular it
vanishes if the plain expansion contains no label on this orbit. -/
theorem unipotent_sum : (X.fixed W.b).bEll ⟨B.i, B.ambient⟩ e =
    ∑ a : ↥(O.atOne he).labels, (O.atOne he).coefficient a :=
  (N.plain hM ih hc hI hp hg hf ht hn hsc hne).2.trans (O.sum_atOne he R)

include hM ih hc hI hp hg hf ht hn hsc hne in
theorem unipotent_support (h : (X.fixed W.b).bEll ⟨B.i, B.ambient⟩ e ≠ 0) :
    Nonempty ↥(O.atOne he).labels := by
  by_contra! hempty
  rw [N.unipotent_sum hM ih hc hI hp hg hf ht hn hsc hne he, Fintype.sum_empty] at h
  exact h rfl

variable (P : EllipticTransport M (O.atOne he).basis D)
    (hid : ∀ p, (globalCharacter _).IsUnipotentPart S p →
      (globalCharacter G).IsUnipotentPart S (P.basis.part p))
    (hform : ∀ u ∈ (O.atOne he).tests.adm, (P.left W.b).invariantForm elliptic u =
      (P.right W.b).invariantForm elliptic (P.basis.test u))

include hM ih hc hI hp hg hf ht hn hsc hne hform in
/-- Form of (2.14) on a contributing label, identified in the ambient
trivial-datum basis by the transport of its stable distribution. -/
theorem unipotent_compare (a : ↥(O.atOne he).labels) :
    (X.plain W.b).bEll ⟨B.i, B.ambient⟩ (P.basis.onUnipotents hid a.val).val =
      (X.fixed W.b).bEll ⟨B.i, B.ambient⟩ e := by
  have := O.subsingleton_atOne he
  rw [N.unipotent_sum hM ih hc hI hp hg hf ht hn hsc hne he,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun b _ h => (h (Subsingleton.elim b a)).elim)]
  unfold StableBase.Term.PlainOrbit.coefficient
  rw [families_of_mem (O.atOne he).mem P.src]
  exact (P.stable W.solves hform _ a.val.val
    ((O.atOne he).basis.admissibleΔE_of_identity _
      (((O.atOne he).basis.mem_ΔEunipSupport_iff_part _).mp a.val.property.1))).symm

end CharacterReduction.Partition
end Langlands.Stabilization.Geometric.Descent
