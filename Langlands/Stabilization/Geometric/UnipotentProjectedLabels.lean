import Langlands.Stabilization.Geometric.UnipotentHeckeImages

/-! # Projection of stable identity labels and their transfer images -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange PlaceProjection
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}

namespace CoefficientCase.Enlargement.Coverage

variable {A : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W}
    (h : Y.Coverage) (ht : Y.StableTensor)

include ht in
theorem stable_original (x : A.D.ΔE) (k : Y.I.Stable) (hs : Y.I.productE x k ∈ Y.D.Δ) :
    x ∈ A.D.Δ := by
  intro f hf
  obtain ⟨g,hg⟩ := ht.2 k
  have e : Y.D.endoscopic (Y.I.productE x k) (Y.P.tensor f g) = 0 := hs (ht.1 f hf g)
  rw [Y.I.productE_apply] at e
  exact (mul_eq_zero.mp e).resolve_right hg

/-- Project the stable labels over the identity, retaining the extended
added index. No elliptic or rational support condition is imposed. -/
def projectStable (h : Y.Coverage) (ht : Y.StableTensor) :
    {d : ↥Y.D.Δ // A.ζ.IsUnipotentPart W d.val.1} ↪
      {d : ↥A.D.Δ // A.ζ.IsUnipotentPart A.V d.val.1} × Y.I.Stable := by
  let t (d : {d : ↥Y.D.Δ // A.ζ.IsUnipotentPart W d.val.1}) :=
    h.projectIdentity ⟨d.val.val,d.property⟩
  have e (d) : Y.I.productE (t d).1.val (t d).2 = d.val.val := h.projectIdentity_spec _
  refine ⟨fun d => (⟨⟨(t d).1.val,stable_original ht _ _ (by rw [e]; exact d.val.property)⟩,
    (t d).1.property⟩,(t d).2),?_⟩
  intro d b he
  have hx : (t d).1.val = (t b).1.val := congrArg (fun z => z.val.val) (Prod.mk.inj he).1
  have hk : (t d).2 = (t b).2 := (Prod.mk.inj he).2
  apply Subtype.ext
  apply Subtype.ext
  rw [← e d,← e b,hx,hk]

theorem projectStable_spec (d : {d : ↥Y.D.Δ // A.ζ.IsUnipotentPart W d.val.1}) :
    Y.I.productE (h.projectStable ht d).1.val.val (h.projectStable ht d).2 = d.val.val :=
  h.projectIdentity_spec ⟨d.val.val,d.property⟩

theorem projectStable_eval (d : {d : ↥Y.D.Δ // A.ζ.IsUnipotentPart W d.val.1})
    (f : A.T.space) (g : Y.P.tests) :
    Y.D.endoscopic d.val.val (Y.P.tensor f g) =
      A.D.endoscopic (h.projectStable ht d).1.val.val f * Y.I.stableOrbital (h.projectStable ht d).2 g := by
  exact (congrArg (fun x => Y.D.endoscopic x (Y.P.tensor f g)) (h.projectStable_spec ht d).symm).trans
    (Y.I.productE_apply _ _ _ _)

theorem projectIdentity_of_product (d : {d : Y.D.ΔE // A.ζ.IsUnipotentPart W d.1})
    (x : A.D.ΔE) (k : Y.I.Stable) (he : Y.I.productE x k = d.val) :
    (h.projectIdentity d).1.val = x ∧ (h.projectIdentity d).2 = k :=
  Prod.mk.inj (Y.I.productE_injective (a₁ := ((h.projectIdentity d).1.val,(h.projectIdentity d).2))
    (a₂ := (x,k)) ((h.projectIdentity_spec d).trans he.symm))

end CoefficientCase.Enlargement.Coverage

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {P : GlobalCentralTorus.UnramifiedProduct D E}

/-- Equip a given indexed product with the two coefficient families on
its actual test spaces. -/
def withCoefficients (I : P.Indexed) (C : CoefficientFamilies.{0,0,0,0} D)
    (L : CoefficientFamilies.{0,0,0,0} E) :
    (⟨G,Z,ζ,V,T,D,C⟩ : CoefficientCase.{0,0,0,0} F).Enlargement W := ⟨U,E,L,P,I⟩

end GlobalCentralTorus.UnramifiedProduct.Indexed

open GlobalCentralTorus.UnramifiedProduct.Indexed

namespace RealizedTransfer.Level.Realizes

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v) (H : A.data.Hypotheses)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ha : (A.auxiliary hR hQ hP).HasTransfer ∧ (A.auxiliary hR hQ hP).MatchesBasis)
    (hb : ((B.entry P.subset).auxiliary hR hQ hP).MatchesBasis)
    (ta : (A.auxiliary hR hQ hP).ToralImages) (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} A.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor) (hi : LinearIndependent ℂ (heckeOrbital P hs))

include r H ht ha hb ta tb hi in
/-- Project both sides of a present transfer. Stability is required only
on the auxiliary side. -/
theorem project_labels (d : {d : ↥B.basis.Δ // A.setup.targetCharacter.IsUnipotentPart W d.val.1})
    (x : E.ΔE) (e : B.image d.val = some x) :
    let a := hq.projectStable hn d
    let b := ho.projectIdentity ⟨x,(tb.preservesIdentity d.val x e).mp d.property⟩
    A.image a.1.val = some b.1.val ∧
      (∀ t ∈ insertedPairs P Q, J.stableOrbital a.2 t.2 = I.stableOrbital b.2 t.1) ∧
      J.stableOrbital a.2 v = I.stableOrbital b.2 u := by
  have hx : ζ.IsUnipotentPart W x.1 := (tb.preservesIdentity d.val x e).mp d.property
  let a := hq.projectStable hn d
  let b := ho.projectIdentity ⟨x,hx⟩
  have ea : J.productE a.1.val.val a.2 = d.val.val := hq.projectStable_spec hn d
  have eb : I.productE b.1.val b.2 = x := ho.projectIdentity_spec ⟨x,hx⟩
  have hd : J.productE a.1.val.val a.2 ∈ B.basis.Δ := ea.symm ▸ d.val.property
  have he : B.image ⟨_,hd⟩ = some (I.productE b.1.val b.2) := by
    rw [show (⟨_,hd⟩ : ↥B.basis.Δ) = d.val from Subtype.ext ea,eb,e]
  have hk := I.detects hs hi b.2 (ho.products.stable_ne_zero ho.independent b.1.val b.2)
  have hp := r.project_image H hs ht I b.2 hk hR hQ hP ha hb J a.1.val a.2 hd
    (by rw [ea]; exact d.property) b.1.val (by rw [eb]; exact hx) he ta a.1.property b.1.property
  exact ⟨hp.1,hp.2,hp.2 (u,v) (r.units_mem H)⟩

end RealizedTransfer.Level.Realizes
end Langlands.Stabilization.Geometric
