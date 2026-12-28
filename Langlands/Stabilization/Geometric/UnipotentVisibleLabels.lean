import Langlands.Stabilization.Geometric.UnipotentIdentityFactors
import Langlands.Stabilization.Geometric.UnipotentLabelMatching

/-! # Detecting the stable source fibres by transferred tests -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

namespace AuxiliaryTransfer

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (E : AuxiliaryTransfer D)

/-- Detection of a stable label by a test transferred from the ambient group. -/
def Visible (d : ↥E.basis.Δ) : Prop :=
  ∃ f g, E.Match f g ∧ E.basis.endoscopic d.val g ≠ 0

theorem visible_iff (h : E.HasTransfer) (hm : E.MatchesBasis) (d : ↥E.basis.Δ) :
    E.Visible d ↔ ∃ δ, E.image d = some δ := by
  constructor
  · rintro ⟨f,g,hg,hn⟩
    rw [hm f g hg d] at hn
    cases he : E.image d with
    | none => rw [he] at hn; exact (hn rfl).elim
    | some δ => exact ⟨δ,rfl⟩
  · rintro ⟨δ,he⟩
    obtain ⟨f,hf⟩ : ∃ f, D.endoscopic δ f ≠ 0 := by
      by_contra! hz
      exact (D.B δ.1).ne_zero δ.2 (Subtype.ext (LinearMap.ext hz))
    obtain ⟨g,hg⟩ := h.1 f
    refine ⟨f,g,hg,?_⟩
    rw [hm f g hg d, he]
    exact hf

end AuxiliaryTransfer

namespace CoefficientCase.Enlargement

variable [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F}
    (Y : A.Enlargement S) (L : Y.atLevel.LowerFamilies) (q : A.ζ.Part S)
    (e : Option Y.C.proper.reps.Index)

/-- The distinguished source has no transfer restriction. -/
def visible : ∀ e, ↥(Y.sourceCase L e).D.Δ → Prop
  | none, _ => True
  | some i, d => (Y.C.proper.aux i).Visible d

theorem visible_iff_image (hm : Y.C.proper.Matches) (d : ↥(Y.sourceCase L e).D.Δ) :
    Y.visible L e d ↔ ∃ δ, Y.sourceImage L e d = some δ := by
  cases e with
  | none => exact iff_of_true trivial ⟨d.val,rfl⟩
  | some i => exact (Y.C.proper.aux i).visible_iff (hm i).1 (hm i).2 d

private theorem identity_iff_image (ht : ∀ i, (Y.C.proper.aux i).ToralImages)
    (d : ↥(Y.sourceCase L e).D.Δ) (δ : Y.D.ΔE) (hd : Y.sourceImage L e d = some δ) :
    (Y.sourceCase L e).ζ.IsUnipotentPart (Y.sourceCase L e).V d.val.1 ↔
      A.ζ.IsUnipotentPart S δ.1 := by
  cases e with
  | none =>
    obtain rfl : d.val = δ := Option.some.inj hd
    exact Iff.rfl
  | some i => exact (ht i).preservesIdentity d δ hd

variable (hq : A.ζ.IsUnipotentPart S q) (hm : Y.C.proper.Matches)
    (ht : ∀ i, (Y.C.proper.aux i).ToralImages) (ho : Y.OrdinaryProducts)
    (hi : LinearIndependent ℂ Y.P.orbital) (hs : Y.SpansOrbital)
    (p : (Y.sourceCase L e).ζ.Part (Y.sourceCase L e).V)
    (hp : (Y.sourceCase L e).ζ.IsUnipotentPart (Y.sourceCase L e).V p)
    (hqs : (Y.sourceCase L e).G.toMultipleGroup.IsQuasiSplit)

include hq hm ht ho hi hs hp hqs in
theorem labelSet_iff_visible (d : ↥(Y.sourceCase L e).D.Δ) :
    d ∈ Y.labelSet L q e ↔ d.val ∈ (Y.sourceCase L e).C.Δell ∧ d.val.1 = p ∧
      Y.visible L e d := by
  rw [Y.mem_labelSet L q e hq ht d, ho.splits_iff hi hs L q hq e d,
    Y.visible_iff_image L e hm d]
  constructor
  · rintro ⟨_,he,δ,hd,hδ⟩
    exact ⟨he, ((Y.identity_iff_image L e ht d δ hd).mpr (hδ.symm ▸ hq)).unique hp, δ,hd⟩
  · rintro ⟨he,hp',δ,hd⟩
    exact ⟨hqs,he,δ,hd,((Y.identity_iff_image L e ht d δ hd).mp (hp'.symm ▸ hp)).unique hq⟩

/-- The subset of the stable identity block detected on transfers. -/
def visibleIndices : Set ((Y.sourceCase L e).StableIndices p) :=
  {d | Y.visible L e ⟨⟨p,d.val⟩,d.property.2⟩}

def visibleEquiv (hq : A.ζ.IsUnipotentPart S q) (hm : Y.C.proper.Matches)
    (ht : ∀ i, (Y.C.proper.aux i).ToralImages) (ho : Y.OrdinaryProducts)
    (hi : LinearIndependent ℂ Y.P.orbital) (hs : Y.SpansOrbital)
    (hp : (Y.sourceCase L e).ζ.IsUnipotentPart (Y.sourceCase L e).V p)
    (hqs : (Y.sourceCase L e).G.toMultipleGroup.IsQuasiSplit) :
    ↥(Y.visibleIndices L e p) ≃ ↥(Y.labelSet L q e) :=
  Equiv.ofBijective (fun d =>
    ⟨⟨⟨p,d.val.val⟩,d.val.property.2⟩,
      (Y.labelSet_iff_visible L q e hq hm ht ho hi hs p hp hqs _).mpr
        ⟨d.val.property,rfl,d.property⟩⟩) <| by
    constructor
    · intro a b h
      exact Subtype.ext (Subtype.ext (eq_of_heq (Sigma.mk.inj
        (congrArg (fun d : ↥(Y.labelSet L q e) => d.val.val) h)).2))
    · rintro ⟨⟨⟨r,j⟩,hd⟩,ha⟩
      obtain ⟨he,hr,hv⟩ := (Y.labelSet_iff_visible L q e hq hm ht ho hi hs p hp hqs _).mp ha
      change r = p at hr
      subst r
      exact ⟨⟨⟨j,he⟩,hv⟩,rfl⟩

def visibleMatching {M : CoefficientSystem.{0,0,0,0} F} (X : M.Resolved)
    (hb : Y.sourceCase L e ∈ X.cases)
    (hq : A.ζ.IsUnipotentPart S q) (hm : Y.C.proper.Matches)
    (ht : ∀ i, (Y.C.proper.aux i).ToralImages) (ho : Y.OrdinaryProducts)
    (hi : LinearIndependent ℂ Y.P.orbital) (hs : Y.SpansOrbital)
    (hp : (Y.sourceCase L e).ζ.IsUnipotentPart (Y.sourceCase L e).V p)
    (hqs : (Y.sourceCase L e).G.toMultipleGroup.IsQuasiSplit) :
    StableLeviLabel.Matching X
      (fun d : ↥(Y.visibleIndices L e p) =>
        (Y.sourceCase L e).identityLabel (by cases e <;> rfl) hqs p hp d.val)
      (Y.atLabel L q e) :=
  StableLeviLabel.Matching.of_eq X (Y.visibleEquiv L q e p hq hm ht ho hi hs hp hqs)
    (fun _ => hb) (fun _ => rfl)

end CoefficientCase.Enlargement

end Langlands.Stabilization.Geometric
