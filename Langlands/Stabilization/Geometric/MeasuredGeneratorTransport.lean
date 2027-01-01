import Langlands.Stabilization.Geometric.WeylGeneratorRows

/-! # Quotient changes of variables for finite product generators -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula
open Langlands.QuotientIntegration MeasureTheory
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {W V : Finset (Place F)} {A B : CoefficientCase.{0,0,0,0} F}
    {Y : A.Enlargement W} {Z : B.Enlargement W}

namespace StableLeviLabel.Presentation.PairFamily

variable {a : StableLeviLabel.Presentation V W} {I : Type} {d : Option Y.D.ΔE}

def FiniteTargets (P : a.PairFamily Y d I) : Prop :=
  ∀ j, (P.target j).val ∈ finiteHecke a.ζ (W \ V)

theorem move_finite {V' : Finset (Place F)} {b : StableLeviLabel.{0,0,0,0} F W}
    (t : b.OriginalTest V) (e : V = V') {c : StableLeviLabel.Presentation V' W}
    (h : (t.move e).data = c) (P : t.data.PairFamily Y d I) (hp : P.FiniteTargets) :
    (P.move t e h).FiniteTargets := by
  subst V' c
  exact hp

end StableLeviLabel.Presentation.PairFamily

namespace CoefficientCase.Enlargement

def LinearRows.PairData.FiniteTests {α : Type} {a : α → StableLeviLabel.{0,0,0,0} F W}
    {image : α → Option Y.D.ΔE} {h : Y.Coverage} {U : LinearRows h a image} (T : U.PairData) : Prop :=
  (∀ j, (T.source j).val ∈ finiteHecke A.ζ (W \ A.V)) ∧ ∀ i, (T.pairs i).FiniteTargets

theorem ProperLift.finiteTests {E : AuxiliaryTransfer Y.D}
    {L : CoefficientFamilies.{0,0,0,0} E.basis} (D : ProperLift Y E L) (ho : Y.Coverage)
    (m : Y.Measures) (hi : LinearIndependent ℂ (heckeOrbital Y.P m.inclusion))
    {p : E.character.Part W} (hp : E.character.IsUnipotentPart W p) :
    (D.pairs ho m hi hp).FiniteTests := by
  cases D with
  | level d =>
    have hw (w) (h : Sum.inl w ∈ W \ d.V) := (Finset.mem_sdiff.mp h).2 (d.T.arch w)
    constructor
    · intro a
      exact LocalLabels.inserted_mem d.R.setup.sourceLevels d.ζ hw a
    · intro i a
      exact LocalLabels.inserted_mem d.R.setup.targetLevels d.R.setup.targetCharacter hw
        (fun j => TargetLevels.block d.R.setup j (d.R.local_exists d.localTransfer j (a j)).choose)

end CoefficientCase.Enlargement

namespace CoefficientCase.StableLevel.Sources.ProductLift

variable {p : A.ζ.Part A.V} {R : StableLevel A p W} {M : CoefficientSystem.{0,0,0,0} F}
    {X : M.Resolved} {L : R.Sources} {z : R.Position} (T : L.ProductLift z) (P : L.ProductData X z)

theorem finiteTests (m : (R.X.atLevi z.1).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi z.1).P m.inclusion)) :
    (T.pairs P m hi).FiniteTests := by
  cases T with
  | direct hs => exact ⟨fun j => j.property,fun _ j => j.property⟩
  | proper D => exact D.finiteTests _ m hi P.identity

end CoefficientCase.StableLevel.Sources.ProductLift

namespace MeasuredClass

variable {G H : GlobalKGroup F} {U : GlobalCentralTorus G} {T : GlobalCentralTorus H}
    {ζ : U.Character} {ξ : T.Character} {k : ↥(U.BoundedClasses W)} {l : ↥(T.BoundedClasses V)}
    {L : finiteHecke ζ W →ₗ[ℂ] ℂ} {K : finiteHecke ξ V →ₗ[ℂ] ℂ}
    (m : MeasuredClass k L) (n : MeasuredClass l K)

abbrev Quot := LeftQuotient (twistedCentralizer (MonoidHom.id _) m.x)

local instance quotientMeasurable : MeasurableSpace m.Quot := borel _

def point (q : m.Quot) : G.Points W := ⟨m.j,twistedOrbitFunction (MonoidHom.id _) m.x id q⟩

omit [DecidableEq (Place F)] in
theorem eval (f : finiteHecke ζ W) :
    L f = ∫ q : m.Quot, (m.scale : ℂ) * f.val (m.point q) ∂m.m.ν := by
  rw [m.integral,integral_const_mul]
  apply congrArg ((m.scale : ℂ) * ·)
  unfold OrbitalLift.QuotientMeasure.eval orbitalIntegral twistedOrbitalIntegral
  apply integral_congr_ae
  filter_upwards with q
  exact Quotient.inductionOn q fun _ => rfl

/-- A quotient equivalence valid for the entire family of tests on one class. -/
def Matches {I : Type} (f : I → G.Points W → ℂ) (g : I → H.Points V → ℂ) : Prop :=
  ∃ e : m.Quot ≃ᵐ n.Quot, MeasurePreserving e m.m.ν n.m.ν ∧
    ∀ i, ∀ᵐ q ∂m.m.ν, (m.scale : ℂ) * f i (m.point q) = (n.scale : ℂ) * g i (n.point (e q))

omit [DecidableEq (Place F)] in
theorem Matches.equal {I : Type} {f : I → G.Points W → ℂ} {g : I → H.Points V → ℂ}
    (h : m.Matches n f g) (i : I) (hf : f i ∈ finiteHecke ζ W) (hg : g i ∈ finiteHecke ξ V) :
    L ⟨_,hf⟩ = K ⟨_,hg⟩ := by
  obtain ⟨e,he,hu⟩ := h
  rw [m.eval,n.eval,← he.integral_comp' (fun q => (n.scale : ℂ) * g i (n.point q))]
  exact integral_congr_ae (hu i)

end MeasuredClass

namespace CoefficientCase.Enlargement.Measures

variable (m : Y.Measures) (n : Z.Measures)
    (e : A.Z.unramifiedClasses A.V W ≃ B.Z.unramifiedClasses B.V W)
    {I : Type} (f : I → Y.P.tests) (g : I → Z.P.tests)

def Matches : Prop :=
  ∀ k, (m.measured k).Matches (n.measured (e k)) (fun i => (f i).val) (fun i => (g i).val)

theorem orbital (h : m.Matches n e f g) (i : I) (k : A.Z.unramifiedClasses A.V W)
    (hf : (f i).val ∈ finiteHecke A.ζ (W \ A.V)) (hg : (g i).val ∈ finiteHecke B.ζ (W \ B.V)) :
    Y.P.orbital k (f i) = Z.P.orbital (e k) (g i) :=
  MeasuredClass.Matches.equal _ _ (h k) i hf hg

end CoefficientCase.Enlargement.Measures

open CoefficientSystem.Resolved.StableBlock CoefficientCase.IdentityAuxiliaries

variable {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

def StableLeviLabel.Presentation.TensorChange.PreservesFinite
    {a b : StableLeviLabel.Presentation V W} (P : a.TensorChange b) : Prop :=
  ∀ g : a.Y.P.tests, g.val ∈ finiteHecke a.ζ (W \ V) → (P.extra g).val ∈ finiteHecke b.ζ (W \ V)

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {U K : X.StableBlock W} {E : U.Presentations V} {G : K.Presentations V}
    (C : Common E G) (i : U.Index)
    {c : Option Y.D.ΔE} {d : Option Z.D.ΔE} {I J : Type}
    (T : (E.data i).PairFamily Y c J) (P : (G.data (C.change.matching.index i)).PairFamily Z d I)
    (r : I → J)

def TargetTransport : Prop :=
  let a := C.target.data (C.left.change.matching.index i)
  (C.left.tensor i).PreservesFinite ∧ (C.rightTensor i).PreservesFinite ∧
    ∃ m : a.Y.Measures, m.Matches m (Equiv.refl _)
      (fun j => (C.left.tensor i).extra (T.target (r j)))
      (fun j => (C.rightTensor i).extra (P.target j))

theorem commonOrbitals_of_transport (ht : T.FiniteTargets) (hp : P.FiniteTargets)
    (h : C.TargetTransport i T P r) : C.CommonOrbitals i T P r := by
  obtain ⟨hl,hr,m,hm⟩ := h
  intro j k
  exact m.orbital m _ _ _ hm j k (hl _ (ht (r j))) (hr _ (hp j))

end CoefficientSystem.Resolved.StableBlock.Common

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels

variable {p : A.ζ.Part A.V} {q : FinitePlace F}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p W}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) W} {L : H.Sources R K}
    {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    (D : ProductLevels N J) (z : C.family.LeviPositions)

theorem finiteTests : (D.pairs z).FiniteTests :=
  (D.lift z).finiteTests (product N J z) _ _

theorem finiteTargets (i : (product N J z).block.Index) : (D.generators z i).FiniteTargets :=
  StableLeviLabel.Presentation.PairFamily.move_finite (((D.rows z).family 0).test i)
    (R.places_at (N.positions.levi z).1) rfl _ ((D.finiteTests z).2 i)

namespace Changes

variable {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    {D} (P : D.Changes ht hs) (O : G.OrbitalAction) (b : G.Classes)
    (w : (C.relative b).inner.levis.Orbit × (C.relative b).ambient.relative.Orbit)

local notation "baseAt" => reference (C := C)
local notation "prodAt" => product N J

/-- One map of generator indices for all visible indices. The source
comparison uses the Weyl permutation, and both target tests are pulled
to the same group before the change of variables. -/
def Transport : Prop :=
  let t : C.family.LeviPositions := ⟨b,w⟩
  ∃ r : (D.pairs t).Index → (D.pairs (baseAt b)).Index,
    (D.levels.measures (C.relative b).base.1).Matches
      (D.levels.measures (N.positions.levi t).1) (O.atPosition (C.relative b) w)
      (fun j => (D.pairs (baseAt b)).source (r j)) (D.pairs t).source ∧
    ∀ i ∈ (prodAt (baseAt b)).visible,
      (P.levi t).TargetTransport i (D.generators (baseAt b) i)
        (D.generators t ((P.levi t).change.matching.index i)) r

theorem reindex_of_transport (h : P.Transport O b w) : P.Reindex O b w := by
  let t : C.family.LeviPositions := ⟨b,w⟩
  obtain ⟨r,hm,hg⟩ := h
  refine ⟨r,fun j k => ?_,fun i hi => ?_⟩
  · exact Enlargement.Measures.orbital _ _ _ _ _ hm j k
      ((D.finiteTests (baseAt b)).1 (r j)) ((D.finiteTests t).1 j)
  · exact (P.levi t).commonOrbitals_of_transport i _ _ r
      (D.finiteTargets (baseAt b) i) (D.finiteTargets t _) (hg i hi)

end Changes
end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels

end Langlands.Stabilization.Geometric
