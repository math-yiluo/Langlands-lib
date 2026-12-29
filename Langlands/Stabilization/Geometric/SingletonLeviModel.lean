import Langlands.Stabilization.Geometric.MWAddedPlaces
import Langlands.Stabilization.Geometric.StableFlagIntegrals

/-! # One additional place for the unramified Levi comparison -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Filter
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Stabilization.Geometric

open Langlands.Stabilization.Descent.GeometricCoefficients.Input

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Langlands.Global.Place F)}
    {M G : Setting F} {D : M.Datum} {R : Realization D}
    {Z : GlobalCentralTorus M.G} {ζ : Z.Character} {T : TransferSetup R ζ}

namespace UnramifiedLeviSplitting.PlaceRows

variable {Y : UnramifiedLeviSplitting.{0,0,0}} {site : Y.Place ≃ (added V W)}
    {v : Y.Place} (P : Y.PlaceRows G T site v)

/-- Only the actual regular indices of the transfer setup are needed. -/
def inputs (L : Y.Levi)
    (h : M.IsUnramifiedAt D (site v).val →
      ∀ b, Y.transferred L {v} (P.index b) = Y.endoscopic L {v} (P.index b)) :
    Y.SingleInputs L v where
  regular := fun l => l ∈ Set.range P.index
  ramified := ¬ M.IsUnramifiedAt D (site v).val
  germ he := P.germ L fun b => he _ ⟨b,rfl⟩
  fundamental hu l hl := by
    obtain ⟨b,rfl⟩ := hl
    exact h (not_not.mp hu) b
  endoscopic_eq_zero hr := P.zero hr L
  twist := P.twist
  weighted_twist hr := P.invariant hr L
  factor_twist hr l hl := by
    obtain ⟨b,rfl⟩ := hl
    exact P.factor hr b

end UnramifiedLeviSplitting.PlaceRows

namespace UnramifiedLeviSystem.AddedModel

variable {U : UnramifiedLeviSystem.{0,0,0}} {p : U.Pair} {m : U.Datum p}
    {q : FinitePlace F}

omit [NumberField F] in
theorem almost_outside (V E : Finset (Place F)) :
    ∀ᶠ q : FinitePlace F in cofinite, Sum.inr q ∉ V ∧ Sum.inr q ∉ E :=
  Sum.inr_injective.tendsto_cofinite.eventually
    (V.eventually_cofinite_notMem.and E.eventually_cofinite_notMem)

omit [NumberField F] in
theorem mem_added : q ∈ added V W ↔ Sum.inr q ∈ W ∧ Sum.inr q ∉ V := by
  rw [added, Finset.mem_preimage, Finset.mem_sdiff]

variable [DecidableEq (Place F)]

def newPlace (h : Sum.inr q ∉ V) : ↥(added V (insert (Sum.inr q) V)) :=
  ⟨q,mem_added.mpr ⟨Finset.mem_insert_self _ _,h⟩⟩

omit [NumberField F] in
theorem unique (h : Sum.inr q ∉ V) (x : ↥(added V (insert (Sum.inr q) V))) :
    x = newPlace h := by
  obtain ⟨hx,hv⟩ := mem_added.mp x.property
  exact Subtype.ext (Sum.inr_injective ((Finset.mem_insert.mp hx).resolve_right hv))

variable (A : U.AddedModel p m G T V (insert (Sum.inr q) V)) (h : Sum.inr q ∉ V)

def point := A.site.symm (newPlace h)

def embedding : A.Y.Place ↪ FinitePlace F :=
  A.site.toEmbedding.trans (Function.Embedding.subtype _)

theorem at_point : A.embedding (A.point h) = q :=
  congrArg Subtype.val (A.site.apply_symm_apply (newPlace h))

theorem singleton : A.Y.addedSet A.site = {A.point h} := by
  ext v
  rw [Finset.mem_singleton]
  have he : v = A.point h := A.site.injective (by
    rw [point,Equiv.apply_symm_apply]
    exact unique h _)
  refine ⟨fun _ => he, fun _ => ?_⟩
  exact Finset.mem_map.mpr ⟨newPlace h,Finset.mem_attach _ _,he.symm⟩

def singleInputs (L : A.Y.Levi) (v : A.Y.Place) (hf : A.FundamentalAt (newPlace h)) :
    A.Y.SingleInputs L v :=
  (A.rows v).inputs L (by
    have hv : A.FundamentalAt (A.site v) := Eq.mpr (congrArg A.FundamentalAt
      (unique h (A.site v))) hf
    unfold FundamentalAt at hv
    rw [Equiv.symm_apply_apply] at hv
    exact fun hu => hv hu L)

/-- Keep the original splitting model, top Levi and datum map in the local model. -/
def singletonModel (hf : A.FundamentalAt (newPlace h)) : U.LocalModel.{0,0,0,0,0,0} p m where
  model := A.Y
  top := A.top
  places := A.Y.addedSet A.site
  nonempty := by rw [A.singleton h]; exact Finset.singleton_nonempty _
  toDatum := A.toDatum
  toDatum_surjective := A.onto
  transferred_eq := A.transferred
  endoscopic_eq := A.endoscopic
  weightedSplits := A.weightedSplits
  endoscopicSplits := A.endoscopicSplits
  inputs L v := A.singleInputs h L v hf

open CoefficientCase

variable {B : CoefficientCase.{0,0,0,0} F} {a : B.ζ.Part B.V} {S : Finset (Place F)}
    (N : StableLevel B a S) (x : N.SourceIndex)

/-- The symmetry input at a ramified place suffices for an omitted product. -/
def omittedIntegral (hr : ¬ M.IsUnramifiedAt D q)
    (l : A.Y.endoClasses {A.point h}) (e : A.Y.classes {A.point h} ≃ (N.indexRow x).classes)
    (factor : ∀ k, A.Y.transferFactor {A.point h} l k = (N.indexRow x).factor (e k))
    (orbital : ∀ k, A.Y.weighted A.top {A.point h} k = (N.indexRow x).orbital (e k)) :
    RamifiedIntegral q (N.indexRow x).value :=
  N.ramifiedIntegral x q A.embedding (A.point h) (A.at_point h) A.top l
    (A.singleInputs h A.top (A.point h) (fun hu => (hr hu).elim))
    (by
      change ¬ M.IsUnramifiedAt D (A.embedding (A.point h))
      rwa [A.at_point h]) e factor orbital

variable {c : U.StableEntry} {hc : U.QuasiSplit c.1}
    (J : U.AddedModel c.1 (U.trivial c.1 hc) G T V (insert (Sum.inr q) V))

/-- At the trivial datum the same construction gives the ordinary comparison
used to compute the stable flag integral. -/
def ordinary (hf : J.FundamentalAt (newPlace h))
    (l : J.Y.endoClasses (J.Y.addedSet J.site))
    (hl : J.toDatum l = U.trivialClasses c.1 hc c.2)
    (e : J.Y.classes (J.Y.addedSet J.site) ≃ (N.indexRow x).classes)
    (factor : ∀ k, J.Y.transferFactor _ l k = (N.indexRow x).factor (e k))
    (orbital : ∀ k, J.Y.weighted J.top _ k = (N.indexRow x).orbital (e k)) :
    OrdinaryRow q c hc (N.indexRow x) where
  M := J.singletonModel h hf
  place := J.embedding
  v := J.point h
  at_q := J.at_point h
  single := J.singleton h
  element := l
  label := hl
  support := N.classReindex x J.top l e factor orbital

end UnramifiedLeviSystem.AddedModel
end Langlands.Stabilization.Geometric
