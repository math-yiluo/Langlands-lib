import Langlands.Stabilization.Geometric.CommonAddedRows

/-! # Added test pairs at distinguished and proper product positions -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}

namespace StableLeviLabel.Presentation

variable {A : CoefficientCase.{0,0,0,0} F}

/-- The source tests cover the finite Hecke space. Only a present image
requires compatibility of the added evaluations. -/
structure AddedPairs (a : Presentation V W) (Y : A.Enlargement W) (d : Option Y.D.ΔE) where
  measures : Y.Measures
  pairs : Set (Y.P.tests × a.Y.P.tests)
  covers : ∀ f : finiteHecke A.ζ (W \ A.V), ∃ g, (Submodule.inclusion measures.inclusion f,g) ∈ pairs
  values : ∀ y k, d = some (Y.I.productE y k) → ∀ t ∈ pairs,
    Y.I.stableOrbital k t.1 = a.Y.I.stableOrbital a.added t.2

variable (a : Presentation V W)

def diagonalPairs (m : a.Y.Measures) : a.AddedPairs a.Y (some a.d.val.val) where
  measures := m
  pairs := {t | t.1 = t.2}
  covers _ := ⟨_,rfl⟩
  values y k hd t ht := by
    have he : a.Y.I.productE a.original.val a.added = a.Y.I.productE y k :=
      (a.rows.projectStable_spec a.stable a.d).trans (Option.some.inj hd)
    have hk : a.added = k := (Prod.mk.inj (show (a.original.val,a.added) = (y,k) from
      a.Y.I.productE_injective he)).2
    rw [hk,show t.1 = t.2 from ht]

end StableLeviLabel.Presentation

namespace RealizedTransfer.Level

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    (H : A.data.matrix.LocalTransfer)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)

include H ht in
theorem inserted_covers (f : finiteHecke ζ (W \ V)) :
    ∃ g, (Submodule.inclusion hs f,g) ∈ insertedPairs P Q := by
  have hle : finiteHecke ζ (W \ V) ≤
      (insertedPairs P Q).map (P.tests.subtype.comp (LinearMap.fst ℂ P.tests Q.tests)) := by
    rw [← LocalLabels.insertedHecke_eq A.setup.sourceLevels ζ (W := W \ V)
      (fun w hw => (Finset.mem_sdiff.mp hw).2 (T.arch w))
      (fun p hp => (A.data.sourceGood p (fun e => (Finset.mem_sdiff.mp hp).2 (A.good e))).1)]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(finiteLift H hs ht a).property,rfl⟩
  obtain ⟨t,hm,he⟩ := hle f.property
  have hx : t.1 = Submodule.inclusion hs f := Subtype.ext he
  exact ⟨t.2,by rw [← hx]; exact hm⟩

namespace Realizes

variable {u : P.tests} {v : Q.tests}
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} A.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    {p : A.setup.targetCharacter.Part W} (hp : A.setup.targetCharacter.IsUnipotentPart W p)
    (i : (J.withCoefficients C' L').atLevel.StableIndices p)

/-- The added test relation is the span of the locally matching inserted
pairs. Its evaluation law follows by restricting the enlarged image. -/
def properPairs (m : (I.withCoefficients C L).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital P m.inclusion))
    (hr : B.Realizes P Q u v) (hH : A.data.matrix.LocalTransfer) (hA : Function.Surjective A.src)
    (ha : A.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (target : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (ta : (A.auxiliary hR hQ hP).ToralImages) (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (ho : (I.withCoefficients C L).Coverage) :
    ((J.withCoefficients C' L').present hq hn (A.auxiliary hR hQ hP).quasiSplit hp i).AddedPairs
      (I.withCoefficients C L) (B.image ⟨⟨p,i.val⟩,i.property.2⟩) where
  measures := m
  pairs := {t | t ∈ insertedPairs P Q}
  covers := inserted_covers hH m.inclusion target
  values y k hd t ht' := by
    let d : {d : ↥B.basis.Δ // A.setup.targetCharacter.IsUnipotentPart W d.val.1} :=
      ⟨⟨⟨p,i.val⟩,i.property.2⟩,hp⟩
    have hv : B.image d.val ≠ none := by
      change B.image d.val = some (I.productE y k) at hd
      rw [hd]; simp
    exact ((hr.restrict_image hH hA ha hb m.inclusion target hi hR hQ hP ta tb I J ho hq hn d
      (.inl hv)).2 y k hd t ht').symm

end Realizes
end RealizedTransfer.Level

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {A B : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W} {Z : B.Enlargement W}
    {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place} {l : M.endoClasses N}
    {D : CoefficientSystem.{0,0,0,0} F} {X : D.Resolved}
    {U K : X.StableBlock W} {E : U.Presentations V} {G : K.Presentations V}
    (C : Common E G) (i : U.Index) (R : (E.data i).ReferenceRow Y l)
    {d : Option Z.D.ΔE} (P : (G.data (C.change.matching.index i)).AddedPairs Z d)
    (e : A.Z.unramifiedClasses A.V W ≃ B.Z.unramifiedClasses B.V W)

/-- Move the added pairs using the source orbital values and common
pullbacks. No transfer coefficient at the new position is specified. -/
def MovesPairs : Prop :=
  ∀ t ∈ P.pairs, ∃ s ∈ R.pairs, (∀ j, Y.P.orbital j s.1 = Z.P.orbital (e j) t.1) ∧
    C.SameValue i s.2 t.2

theorem measures_of_pairs (h : C.MovesPairs i R P e) : Z.MeasuresImage d l (R.classes.trans e) := by
  intro y k hd
  refine ⟨⟨P.measures.inclusion,P.measures.measured,Set.univ,Submodule.span_univ,?_⟩⟩
  intro g _
  obtain ⟨v,hv⟩ := P.covers g
  obtain ⟨s,hs,hx,he⟩ := h _ hv
  refine (P.values y k hd _ hv).trans (((C.sameValue_iff i _ _).mp he).symm.trans
    ((R.transfer s hs).trans ?_))
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Equiv.trans_apply,hx]
  rfl

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
