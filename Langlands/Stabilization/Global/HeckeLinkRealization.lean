import Langlands.Stabilization.Global.HeckeOrdinaryRows
import Langlands.Stabilization.Global.HeckeLinkEvaluation

/-! # Realizing an adelic transfer at a common ordinary level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Global.HeckeLinkRealization
open HeckeAuxiliaryRead HeckeOrdinaryRows
universe w u

section
variable {ι : Type} {A B : OrbitalFamily.{0,0,0} ι} {M : MatchingFamily A B} {E : Finset ι}

private theorem extend_class (C : OrbitalFamily.{0,0,0} ι) {S U : Index E}
    (h : S ≤ U) (x : C.At S.val) :
    C.classAt U.val (transition C.unit h x) = transition C.unitQ h (C.classAt S.val x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, transition_tprod, OrbitalFamily.classAt, PiTensorProduct.map_tprod]
    congr 2
    funext i
    by_cases hi : i.val ∈ S.val <;> simp [RestrictedTensor.extend, hi, OrbitalFamily.unitQ]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The given source representative can be kept, up to adjoining units.
No injectivity of the transition maps on stable classes is needed. -/
theorem above (H : M.Inputs E) (S : Index E) (a : A.At S.val) (g : B.Test E)
    (hm : M.Matches (A.includeAt S a) g) :
    ∃ U : Index E, ∀ V : Index E, U ≤ V → ∃ (h : S ≤ V) (b : B.At V.val),
      B.includeAt V b = g ∧ M.MatchesAt V.val (transition A.unit h a) b := by
  obtain ⟨T, y, rfl⟩ := exists_of E B.unit g
  change M.Matches (A.includeAt S a) (B.includeAt T y) at hm
  rw [H.matches_iff, OrbitalFamily.classOf_includeAt, OrbitalFamily.classOf_includeAt,
    H.transfer_includeAtQ, OrbitalFamily.includeAtQ, OrbitalFamily.includeAtQ, of_eq_iff] at hm
  obtain ⟨U, hT, hS, he⟩ := hm
  have hu : M.MatchesAt U.val (transition A.unit hS a) (transition B.unit hT y) := by
    rw [H.matchesAt_iff, extend_class B hT, extend_class A hS, H.transferAt_transition hS, he]
  refine ⟨U, fun V hv => ⟨hS.trans hv, transition B.unit hv (transition B.unit hT y), ?_, ?_⟩⟩
  · exact (of_transition E B.unit hv _).trans (of_transition E B.unit hT _)
  · have hw := H.matchesAt_transition hv hu
    rw [← LinearMap.comp_apply, transition_comp] at hw
    exact hw

end

variable {F : Type} [Field F] [NumberField F] {X Y : Site.{w} F} {c : ProperClass X.S}
    (P : Link X c Y) {Z : HeckeStage F}

/-- The designated levels allow arbitrarily large finite sets of blocks. -/
def Cofinal : Prop :=
  ∀ U : Index P.transfer.indices, ∃ j, U ≤ P.transfer.stage (P.levels.outside j)

/-- No representative is changed in the restricted tensor product, even on
the target side. Both projections are the required ordinary tests. -/
theorem common (cof : Cofinal P) (B : Chart P.transfer Z) (C : HeckeComponent Y Z)
    (hb : Compatible P B C) {x : X.Test} {f : Source P} {g : Target P}
    (hf : Represents P x f) (hg : IsTransfer P.transfer f g) :
    ∃ (k : P.levels.I) (a : P.setup.source.At (P.levels.places k))
      (b : P.setup.target.At (P.levels.places k)),
      (P.levels.source k).adelic a = x ∧ (P.levels.target k).adelic b = C.extend (B.read g) ∧
      P.transfer.ordinary.family.includeAt (P.transfer.stage (P.levels.outside k)) a = f ∧
      P.transfer.stable.family.includeAt (P.transfer.stage (P.levels.outside k)) b = g ∧
      IsTransferAt P.transfer (P.levels.places k) a b := by
  obtain ⟨j, a, rfl, rfl⟩ := hf
  obtain ⟨U, hu⟩ := above (P.transfer.inputs P.valid.transfer)
    (P.transfer.stage (P.levels.outside j)) a g hg
  obtain ⟨l, hl⟩ := cof U
  obtain ⟨k, hj, hk⟩ := P.valid.directed j l
  let V := P.transfer.stage (P.levels.outside k)
  have hv : U ≤ V := hl.trans (show P.transfer.stage (P.levels.outside l) ≤ V from
    blocks_mono hk.subset)
  obtain ⟨h, b, hg', hm⟩ := hu V hv
  refine ⟨k, transition P.setup.source.unit h a, b, hj.source a, ?_,
    of_transition _ _ h a, hg', P.levels.outside k, hm⟩
  rw [← project_link P B C hb k b, hg']

variable {Idx : Type u} {A : Diagram.{w,u} F Idx} (D : HeckeDiagram A)
  (i : Idx) (e : ProperClass (A.site i).S)

/-- Source representatives and the target chart read their orbital values on
the same tuples of local strongly regular rows. -/
structure Readings where
  cofinal : Cofinal (A.link i e)
  chart : Chart (A.link i e).transfer (D.X (A.next i e))
  compatible : Compatible (A.link i e) chart (D.C (A.next i e))
  points : Points (A.link i e).transfer.matrix.family (D.X (A.next i e)).Regular
  enough : points.Realizes (A.link i e).transfer.indices
  ordinary : ∀ x, ∃ f, Represents (A.link i e) ((D.C i).extend x) f ∧
    (D.M i e).orbital x = points.source
      ((A.link i e).transfer.inputs (A.link i e).valid.transfer) f
  stable : ∀ g, (D.X (A.next i e)).stable (chart.read g) =
    points.target (A.link i e).transfer.indices g

variable {D i e}

theorem Readings.realizes (r : Readings D i e) : D.Realizes i e := by
  intro x y hm
  obtain ⟨f, hf, hx⟩ := r.ordinary x
  obtain ⟨g, rfl⟩ := r.chart.surjective y
  have hg : IsTransfer (A.link i e).transfer f g :=
    (r.points.matches_iff ((A.link i e).transfer.inputs (A.link i e).valid.transfer)
      r.enough f g).mpr (hx.symm.trans (hm.trans (r.stable g)))
  obtain ⟨k, a, b, ha, hb, _, _, hab⟩ := common (A.link i e) r.cofinal r.chart _ r.compatible hf hg
  exact ⟨k, a, b, ha, hb, hab⟩

end Langlands.Stabilization.Global.HeckeLinkRealization

namespace Langlands.Stabilization.Global
open HeckeLinkRealization HeckeAuxiliaryRead HeckeOrdinaryRows
universe w u

/-- Common finite levels for prescribed adelic representatives, and realization
of Hecke matching by the ordinary transfer relation in a diagram. -/
def HeckeLinkRealizationStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {X Y : Site.{w} F} {c : ProperClass X.S}
    (P : Link X c Y) {Z : HeckeStage F}, Cofinal P →
    ∀ (B : Chart P.transfer Z) (C : HeckeComponent Y Z), Compatible P B C →
    ∀ {x : X.Test} {f : Source P} {g : Target P}, Represents P x f → IsTransfer P.transfer f g →
    ∃ (k : P.levels.I) (a : P.setup.source.At (P.levels.places k))
      (b : P.setup.target.At (P.levels.places k)),
      (P.levels.source k).adelic a = x ∧ (P.levels.target k).adelic b = C.extend (B.read g) ∧
      P.transfer.ordinary.family.includeAt (P.transfer.stage (P.levels.outside k)) a = f ∧
      P.transfer.stable.family.includeAt (P.transfer.stage (P.levels.outside k)) b = g ∧
      IsTransferAt P.transfer (P.levels.places k) a b) ∧
  (∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{w,u} F Idx}
    (D : HeckeDiagram A) (i : Idx) (e : ProperClass (A.site i).S),
    Readings D i e → D.Realizes i e)

end Langlands.Stabilization.Global
