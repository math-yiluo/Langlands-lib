import Langlands.Stabilization.Geometric.AddedProductPairs
import Langlands.Stabilization.Geometric.UnipotentLinearRows

/-! # Testing transport on generators at the added places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {A B : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W} {Z : B.Enlargement W}
    {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place} {l : M.endoClasses N}
    {I₀ : Type}

namespace StableLeviLabel.Presentation

/-- A family of matching tests whose source functions span the finite
Hecke space, allowing the span to contain other functions as well. -/
structure PairFamily (a : Presentation V W) (Y : A.Enlargement W) (d : Option Y.D.ΔE)
    (I₀ : Type) where
  measures : Y.Measures
  source : I₀ → Y.P.tests
  target : I₀ → a.Y.P.tests
  spans : finiteHecke A.ζ (W \ A.V) ≤
    Submodule.span ℂ (Set.range fun j => (source j).val)
  values : ∀ y k, d = some (Y.I.productE y k) → ∀ j,
    Y.I.stableOrbital k (source j) = a.Y.I.stableOrbital a.added (target j)

variable {a : Presentation V W} {d : Option Y.D.ΔE}

def PairFamily.added (P : a.PairFamily Y d I₀) : a.AddedPairs Y d where
  measures := P.measures
  pairs := ↑(Submodule.span ℂ (Set.range fun j => (P.source j,P.target j)))
  covers f := by
    let L := Submodule.span ℂ (Set.range fun j => (P.source j,P.target j))
    have h : finiteHecke A.ζ (W \ A.V) ≤
        L.map (Y.P.tests.subtype.comp (LinearMap.fst ℂ Y.P.tests a.Y.P.tests)) := by
      refine P.spans.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨j,rfl⟩
      exact ⟨(P.source j,P.target j),Submodule.subset_span ⟨j,rfl⟩,rfl⟩
    obtain ⟨t,ht,he⟩ := h f.property
    have hx : t.1 = Submodule.inclusion P.measures.inclusion f := Subtype.ext he
    exact ⟨t.2,by rw [← hx]; exact ht⟩
  values y k hd t ht := by
    change t ∈ Submodule.span ℂ (Set.range fun j => (P.source j,P.target j)) at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j,rfl⟩ := ht
      exact P.values y k hd j
    | zero => simp
    | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]
    | smul u x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hx]

def ReferenceRow.span (R : a.ReferenceRow Y l) : a.ReferenceRow Y l where
  classes := R.classes
  pairs := ↑(Submodule.span ℂ R.pairs)
  transfer t ht := by
    change t ∈ Submodule.span ℂ R.pairs at ht
    induction ht using Submodule.span_induction with
    | mem t ht => exact R.transfer t ht
    | zero => simp
    | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,map_add,hx,hy]
    | smul u x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hx]

def PairFamily.move {V' : Finset (Place F)} {b : StableLeviLabel.{0,0,0,0} F W}
    (t : b.OriginalTest V) (e : V = V') {c : Presentation V' W} (h : (t.move e).data = c)
    (P : t.data.PairFamily Y d I₀) : c.PairFamily Y d I₀ := by
  subst V' c
  exact P

theorem PairFamily.move_source {V' : Finset (Place F)} {b : StableLeviLabel.{0,0,0,0} F W}
    (t : b.OriginalTest V) (e : V = V') {c : Presentation V' W} (h : (t.move e).data = c)
    (P : t.data.PairFamily Y d I₀) : (P.move t e h).source = P.source := by
  subst V' c
  rfl

end StableLeviLabel.Presentation

namespace CoefficientCase.Enlargement

variable (hr : Y.Coverage) (hs : Y.StableTensor) (hu : A.G.toMultipleGroup.IsQuasiSplit)
    {p : A.ζ.Part W} (hp : A.ζ.IsUnipotentPart W p) (i : Y.atLevel.StableIndices p)

def directGenerators (m : Y.Measures) :
    (((directRows hr hs hu hp).family 0).test i).data.PairFamily Y (some ⟨p,i.val⟩)
      ↥(finiteHecke A.ζ (W \ A.V)) where
  measures := m
  source := Submodule.inclusion m.inclusion
  target := Submodule.inclusion m.inclusion
  spans f hf := Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩
  values y k hd j := ((Y.present hr hs hu hp i).diagonalPairs m).values y k hd
    (Submodule.inclusion m.inclusion j,Submodule.inclusion m.inclusion j) rfl

end CoefficientCase.Enlargement

namespace RealizedTransfer.Level.Realizes

variable {S : Setting F} {Z₀ : GlobalCentralTorus S.G} {ζ : Z₀.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {R : RealizedTransfer D c} {B₀ : R.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct R.basis B₀.basis}
    {u : P.tests} {v : Q.tests} (r : B₀.Realizes P Q u v)
    (H : R.data.matrix.LocalTransfer) (surj : Function.Surjective R.src)
    (ha : R.ProductRows) (hb : (B₀.entry P.subset).ProductRows)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ta : (R.auxiliary hR hQ hP).ToralImages) (tb : ((B₀.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} R.basis} {L' : CoefficientFamilies.{0,0,0,0} B₀.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    {p : R.setup.targetCharacter.Part W} (hp : R.setup.targetCharacter.IsUnipotentPart W p)
    (i : (J.withCoefficients C' L').atLevel.StableIndices p)

/-- Use one locally matching lift for each pure source test. -/
def properGenerators (m : (I.withCoefficients C L).Measures)
    (ht : finiteHecke R.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P m.inclusion)) :
    ((((r.properRows H surj ha hb m.inclusion ht hi hR hQ hP ta tb I J ho hq hn hp).family 0).test i).data).PairFamily
      (I.withCoefficients C L) (B₀.image ⟨⟨p,i.val⟩,i.property.2⟩) (∀ j, R.setup.source.Local j) where
  measures := m
  source a := (finiteLift H m.inclusion ht a).val.1
  target a := (finiteLift H m.inclusion ht a).val.2
  spans := by
    rw [← LocalLabels.insertedHecke_eq R.setup.sourceLevels ζ (W := W \ V)
      (fun w hw => (Finset.mem_sdiff.mp hw).2 (T.arch w))
      (fun p hp => (R.data.sourceGood p (fun e => (Finset.mem_sdiff.mp hp).2 (R.good e))).1)]
    exact le_rfl
  values y k hd a :=
    (properPairs hR hQ hP I J hq hn hp i m hi r H surj ha hb ht ta tb ho).values
      y k hd _ (finiteLift H m.inclusion ht a).property

end RealizedTransfer.Level.Realizes

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {D : CoefficientSystem.{0,0,0,0} F} {X : D.Resolved}
    {U K : X.StableBlock W} {E : U.Presentations V} {G : K.Presentations V}
    (C : Common E G) (i : U.Index) (R : (E.data i).ReferenceRow Y l)
    {d : Option Z.D.ΔE} (P : (G.data (C.change.matching.index i)).PairFamily Z d I₀)
    (e : A.Z.unramifiedClasses A.V W ≃ B.Z.unramifiedClasses B.V W)

def MovesGenerators : Prop :=
  ∀ j, ∃ s ∈ R.pairs, (∀ k, Y.P.orbital k s.1 = Z.P.orbital (e k) (P.source j)) ∧
    C.SameValue i s.2 (P.target j)

theorem moves_of_generators (h : C.MovesGenerators i R P e) :
    C.MovesPairs i R.span P.added e := by
  intro t ht
  change t ∈ Submodule.span ℂ (Set.range fun j => (P.source j,P.target j)) at ht
  simp only [StableLeviLabel.Presentation.ReferenceRow.span,SetLike.mem_coe,C.sameValue_iff]
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    obtain ⟨s,hs,ho,hv⟩ := h j
    exact ⟨s,Submodule.subset_span hs,ho,(C.sameValue_iff i _ _).mp hv⟩
  | zero => exact ⟨0,Submodule.zero_mem _,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,ho,hv⟩ := hx
    obtain ⟨b,hb,hp,hw⟩ := hy
    exact ⟨a+b,Submodule.add_mem _ ha hb,by simp [ho,hp],by simp [hv,hw]⟩
  | smul u x _ hx =>
    obtain ⟨a,ha,ho,hv⟩ := hx
    exact ⟨u • a,Submodule.smul_mem _ _ ha,by simp [ho],by simp [hv]⟩

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
