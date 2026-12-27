import Langlands.Stabilization.Ordinary.HeightTuple
import Langlands.Stabilization.Ordinary.HeightHecke

/-! # Projected transfer for all components at common levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral Langlands.Stabilization.Ordinary.RealizedLevels
open Langlands.Stabilization.Ordinary.ProjectedTransfer

namespace Langlands.Stabilization.Ordinary.HeightRows.Projected

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character} {T : TransferSetup R ζ}
  {A : ∀ i : S.G.Index, CentralDatum F (S.G.component i).G}
  {B : CentralDatum F (T.aux.H.component T.aux.index).G} {D : TransferData T}

/-- A level of every source component and one on the designated target component,
with the same places and matching outside subgroups. -/
structure Pair (D : TransferData T) (A : ∀ i : S.G.Index, CentralDatum F (S.G.component i).G)
    (B : CentralDatum F (T.aux.H.component T.aux.index).G) where
  tgt : B.Level
  src : TupleLevel T.sourceLevels ζ A tgt.V
  good : D.exceptional ⊆ tgt.V
  outside : OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index tgt

variable (C : ∀ i, Comparison T.sourceLevels ζ i (A i))
  (C' : Comparison T.targetLevels T.targetCharacter T.aux.index B)

include C C' in
theorem pair_at (D : TransferData T) (V : Finset (Place F)) (hv : D.exceptional ⊆ V) :
    ∃ P : Pair D A B, P.tgt.V = V := by
  have ha := D.good.admissible.infinite_mem
  obtain ⟨M, rfl, hm⟩ := C'.levels D.exceptional ha D.good.targetIntegral
    (fun p hp => (Target.good_iff T p).mpr (D.targetGood p hp).1) T.aux.index B C'.datum V hv
  choose L hl ho using fun i => (C i).levels D.exceptional ha D.good.sourceIntegral
    (fun p hp => (D.sourceGood p hp).1) i (A i) (C i).datum M.V hv
  exact ⟨⟨M, ⟨fun w => hv (ha w), L, hl, ho⟩, hv, hm⟩, rfl⟩

variable (P : Pair D A B)

/-- Realize on the full tuple of projected source tests. -/
def source : T.source.At P.tgt.V →ₗ[ℂ] (∀ i, (A i).project.range) :=
  TupleLevel.project C P.src

/-- Restriction to the projected target level of the designated component. -/
def target : T.target.At P.tgt.V →ₗ[ℂ] P.tgt.space :=
  Target.realize T C'.fits C'.datum C'.arch P.tgt P.src.arch

/-- Return a projected target test to the geometric height domain by the component
identification and extension by zero. -/
def geometric : P.tgt.space →ₗ[ℂ] (T.central.torus.Domain P.tgt.V → ℂ) :=
  LinearMap.pi fun x =>
    if h : x.1 = T.aux.H.indices P.tgt.V T.aux.index then
      { toFun := fun f => f.val (domainEquiv C'.datum P.src.arch (h ▸ x.2))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0

theorem geometric_target (g : T.target.At P.tgt.V) :
    geometric C' P (target C' P g) = targetRealize T P.tgt.V P.src.arch g := by
  funext x
  rcases x with ⟨j, y⟩
  by_cases h : j = T.aux.H.indices P.tgt.V T.aux.index
  · subst j
    simp only [geometric, LinearMap.pi_apply]
    exact Target.realize_domainEquiv T C'.fits C'.datum C'.arch P.tgt P.src.arch g y
  · rw [targetRealize_onTarget T P.tgt.V P.src.arch g _ h]
    simp only [geometric, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]

/-- Target Hecke data with the comparison of normalized stable orbital integrals. -/
structure Model (P : Pair D A B) where
  test : HeckeModel T.central.torus T.targetCharacter T.targetLevels P.tgt.V P.src.arch
  basis : DistributionBasis T.targetCharacter P.tgt.V test.tests
  regular : basis.RegularNormalization
  normalization : StableNormalization T P.tgt.V D.stable regular

/-- The projected stably null subspace at a level, obtained by taking the inverse
image of the geometric stably null tests as functions. -/
def stablyNull (M : Model P) : Submodule ℂ P.tgt.space :=
  (M.basis.stablyNull.map M.test.tests.space.subtype).comap (geometric C' P)

theorem mem_stablyNull_iff (M : Model P) (g : T.target.At P.tgt.V) :
    target C' P g ∈ stablyNull C' P M ↔ HeckeModel.target T M.test g ∈ M.basis.stablyNull := by
  change geometric C' P (target C' P g) ∈ M.basis.stablyNull.map _ ↔ _
  rw [geometric_target, ← HeckeModel.target_apply M.test]
  constructor
  · rintro ⟨φ, hφ, he⟩
    exact (Subtype.ext he : φ = HeckeModel.target T M.test g) ▸ hφ
  · intro h
    exact ⟨_, h, rfl⟩

/-- Orbital input for the height comparisons at all levels. -/
structure OrbitalData (D : TransferData T) : Prop where
  sourceRows : SourceRowStatement
  targetRows : TargetRowStatement
  detection : StableDetectionStatement
  elliptic : d.datum.IsElliptic
  image : ImageCompatible T
  dense : ∀ v, TorusDensity T v
  sigmaSource : ∀ v, SigmaFiniteQuotients (D.ordinary.atPlace v).measures
  sigmaTarget : ∀ v, SigmaFiniteQuotients (D.stable.atPlace v).measures
  coherent : ∀ v, TorusCoherent (D.stable.atPlace v).measures

variable (O : OrbitalData D)

include O in
theorem source_zero {f : T.source.At P.tgt.V} (hf : source C P f = 0) :
    ∀ j ∈ relevant D P.tgt.V, sourceRow D P.tgt.V j f = 0 := by
  apply sourceRow_eq_zero D P.tgt.V P.src.arch O.sourceRows O.image (fun v => O.sigmaSource v.val)
  rw [← geometric_source]
  exact TupleLevel.geometric_zero C P.src hf

include O in
theorem target_null (M : Model P) {g : T.target.At P.tgt.V}
    (hg : ∀ j ∈ relevant D P.tgt.V, targetRow D P.tgt.V j g = 0) :
    target C' P g ∈ stablyNull C' P M := by
  apply (mem_stablyNull_iff C' P M g).mpr
  exact mem_stablyNull D P.tgt.V P.src.arch O.targetRows O.detection M.regular O.elliptic
    (fun v => O.dense v.val) (fun v => O.coherent v.val) (fun v => O.sigmaTarget v.val)
    M.normalization (HeckeModel.target_apply M.test g) hg

include O in
theorem compatible_quotient (M : Model P) :
    Compatible (relevant D P.tgt.V) (source C P) ((stablyNull C' P M).mkQ.comp (target C' P)) where
  source _ hf := source_zero C P O hf
  target _ hg := (Submodule.Quotient.mk_eq_zero _).mpr (target_null C' P O M hg)

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (e : B.D.normOne →ₗ[ℂ] Y)

/-- Stability of an evaluation on the common section at each level. -/
def Stable (M : ∀ P : Pair D A B, Model P) : Prop :=
  ∀ P, stablyNull C' P (M P) ≤ LinearMap.ker (e.comp P.tgt.lift)

variable (M : ∀ P : Pair D A B, Model P) (he : Stable C' e M)

include O he in
theorem compatible_evaluation :
    Compatible (relevant D P.tgt.V) (source C P) ((e.comp P.tgt.lift).comp (target C' P)) where
  source _ hf := source_zero C P O hf
  target _ hg := he P (target_null C' P O (M P) hg)

/-- The family on all common levels with the height-domain rows. -/
def family (O : OrbitalData D) (he : Stable C' e M) :
    Family D (Pair D A B) (∀ i, (A i).project.range) Y where
  places P := P.tgt.V
  outside P := P.good
  realize := source C
  evaluate P := (e.comp P.tgt.lift).comp (target C' P)
  rows P := relevant D P.tgt.V
  compatible P := compatible_evaluation C C' P O e M he

theorem enlarges {P Q : Pair D A B} (h : P.tgt.V ⊆ Q.tgt.V) :
    (family C C' e M O he).Enlarges P Q where
  subset := h
  source f := TupleLevel.project_transition C P.src Q.src h
    (fun p _ hn => (D.sourceGood p (fun hp => hn (P.good hp))).1) f
  target g := congrArg e (Target.lift_transition T C'.fits C'.datum C'.arch C'.enlargement h
    P.src.arch P.outside Q.outside (fun p _ hn => (D.targetGood p (fun hp => hn (P.good hp))).1) g)

theorem directed : (family C C' e M O he).Directed := by
  intro P Q
  obtain ⟨U, hu⟩ := pair_at C C' D (P.tgt.V ∪ Q.tgt.V) (P.good.trans Finset.subset_union_left)
  refine ⟨U, enlarges C C' O e M he ?_, enlarges C C' O e M he ?_⟩
  · rw [hu]
    exact Finset.subset_union_left
  · rw [hu]
    exact Finset.subset_union_right

theorem covers : (family C C' e M O he).Covers := by
  intro x
  obtain ⟨P, _⟩ := pair_at C C' D D.exceptional (Finset.Subset.refl _)
  obtain ⟨E, hE⟩ := TupleLevel.threshold C P.src x
  obtain ⟨Q, hQ⟩ := pair_at C C' D (D.exceptional ∪ E) Finset.subset_union_left
  exact ⟨Q, hE Q.tgt.V (by rw [hQ]; exact Finset.subset_union_right) Q.src⟩

variable (H : D.Hypotheses)

/-- The induced evaluation on every tuple of projected tests. -/
def evaluate (O : OrbitalData D) (he : Stable C' e M) (H : D.Hypotheses) :
    (∀ i, (A i).project.range) →ₗ[ℂ] Y :=
  (family C C' e M O he).glue H (directed C C' O e M he) (covers C C' O e M he)

/-- Computation with a match at any common level. -/
theorem evaluate_match {P : Pair D A B} {f : T.source.At P.tgt.V} {g : T.target.At P.tgt.V}
    (h : IsTransferAt D P.tgt.V f g) :
    evaluate C C' e M O he H (source C P f) = e (P.tgt.lift (target C' P g)) :=
  (family C C' e M O he).glue_match H (directed C C' O e M he) (covers C C' O e M he)
    (i := P) h

/-- At each level the glued evaluation restricts to the descent to the image. -/
theorem evaluate_onRange (x : LinearMap.range (source C P)) :
    evaluate C C' e M O he H x.val =
      (compatible_evaluation C C' P O e M he).onRange H P.good x := by
  obtain ⟨x, f, rfl⟩ := x
  obtain ⟨g, hg⟩ := D.existsAt H P.good f
  exact (evaluate_match C C' O e M he H (P := P) hg).trans
    ((compatible_evaluation C C' P O e M he).onRange_match H P.good hg).symm

include O he H in
/-- Different finite matches of the same projected tuple have the same evaluation. -/
theorem independent {P Q : Pair D A B} {f : T.source.At P.tgt.V} {g : T.target.At P.tgt.V}
    {f' : T.source.At Q.tgt.V} {g' : T.target.At Q.tgt.V}
    (h : IsTransferAt D P.tgt.V f g) (h' : IsTransferAt D Q.tgt.V f' g')
    (hx : source C P f = source C Q f') :
    e (P.tgt.lift (target C' P g)) = e (Q.tgt.lift (target C' Q g')) := by
  rw [← evaluate_match C C' O e M he H (P := P) h, hx,
    evaluate_match C C' O e M he H (P := Q) h']

theorem evaluate_unique (w : (∀ i, (A i).project.range) →ₗ[ℂ] Y)
    (hw : ∀ P : Pair D A B, ∀ f g, IsTransferAt D P.tgt.V f g →
      w (source C P f) = e (P.tgt.lift (target C' P g))) : w = evaluate C C' e M O he H :=
  (family C C' e M O he).glue_unique H (directed C C' O e M he) (covers C C' O e M he) w hw

/-- Changing the geometric models used to justify descent leaves the map unchanged. -/
theorem evaluate_eq (M' : ∀ P : Pair D A B, Model P) (he' : Stable C' e M') :
    evaluate C C' e M O he H = evaluate C C' e M' O he' H :=
  evaluate_unique C C' O e M' he' H _ fun P _ _ h => evaluate_match C C' O e M he H (P := P) h

end Langlands.Stabilization.Ordinary.HeightRows.Projected
