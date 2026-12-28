import Langlands.Stabilization.Geometric.UnipotentVisibleLabels
import Langlands.Stabilization.Geometric.UnipotentImageTransport

/-! # Visibility under simultaneous change of the two transfer presentations -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange Langlands.Stabilization.Geometric.Descent
open Langlands.Stabilization.Geometric.Descent.BasisTransport

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}

namespace Descent.BasisTransport

variable (P : BasisTransport D E)

def stableIndex : ↥D.Δ ≃ ↥E.Δ := P.endoscopic.subtypeEquiv fun d => (P.stable_iff d).symm

theorem stableIndex_eval (d : ↥D.Δ) (f : T.space) :
    E.endoscopic (P.stableIndex d).val (P.test f) = D.endoscopic d.val f :=
  P.extended d.val.1 d.val.2 f

/-- Absence is detected too, provided that both possible images are
confined to the corresponding parts. -/
theorem map_image (hw : ζ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (p : ζ.Part S) (hp : ζ.IsUnipotentPart S p)
    (d : Option D.ΔE) (e : Option E.ΔE) (hd : ∀ x, d = some x → x.1 = p)
    (he : ∀ x, e = some x → x.1 = P.part p)
    (ht : ∀ f ∈ T.adm, D.blockSum (imageBlocks D d) f =
      E.blockSum (imageBlocks E e) (P.test f)) : e = d.map P.endoscopic := by
  have h (j : D.delta p) := P.image_iff hw hv d e ht p
    ((((localization D).2.2 hw).2.1 ⟨p,j⟩).mp (D.admissibleΔE_of_identity _ hp)) j
  rcases d with _ | ⟨r,i⟩
  · rcases e with _ | ⟨s,k⟩
    · rfl
    · obtain rfl : s = P.part p := he _ rfl
      obtain ⟨j,rfl⟩ := (P.delta p).surjective k
      cases (h j).mpr rfl
  · obtain rfl : r = p := hd _ rfl
    exact (h i).mp rfl

end Descent.BasisTransport

namespace AuxiliaryTransfer

/-- Choose matching representatives in the two presentations whose
auxiliary tests agree in the stable quotient after transport. -/
def Intertwines (A : AuxiliaryTransfer D) (B : AuxiliaryTransfer E)
    (P : BasisTransport D E) (Q : BasisTransport A.basis B.basis) : Prop :=
  ∀ f ∈ T.adm, ∃ g g', A.Match f g ∧ B.Match (P.test f) g' ∧ Q.test g - g' ∈ B.basis.stablyNull

namespace Intertwines

variable {A : AuxiliaryTransfer D} {B : AuxiliaryTransfer E} {P : BasisTransport D E}
    {Q : BasisTransport A.basis B.basis} (h : A.Intertwines B P Q)
    (ha : A.MatchesBasis) (hb : B.MatchesBasis)

include h ha hb in
theorem eval (d : ↥A.basis.Δ) (f : T.space) (hf : f ∈ T.adm) :
    D.blockSum (imageBlocks D (A.image d)) f =
      E.blockSum (imageBlocks E (B.image (Q.stableIndex d))) (P.test f) := by
  obtain ⟨g,g',hm,hm',hn⟩ := h f hf
  have hz : B.basis.endoscopic (Q.stableIndex d).val (Q.test g - g') = 0 :=
    (Q.stableIndex d).property hn
  rw [map_sub,sub_eq_zero,Q.stableIndex_eval] at hz
  exact (image_eval _ f).trans ((ha _ _ hm d).symm.trans (hz.trans
    ((hb _ _ hm' _).trans (image_eval _ _).symm)))

variable (hw : ζ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (ta : A.ToralImages) (tb : B.ToralImages) {p : ζ.Part S}
    (hp : ζ.IsUnipotentPart S p) (hp' : ξ.IsUnipotentPart S (P.part p))
    (d : ↥A.basis.Δ) (hd : A.character.IsUnipotentPart S d.val.1)
    (hd' : B.character.IsUnipotentPart S (Q.part d.val.1))

include h ha hb hw hv ta tb hp hp' hd hd' in
theorem image : B.image (Q.stableIndex d) = (A.image d).map P.endoscopic :=
  P.map_image hw hv p hp _ _
    (fun x hx => ((ta.preservesIdentity d x hx).mp hd).unique hp)
    (fun x hx => ((tb.preservesIdentity (Q.stableIndex d) x hx).mp hd').unique hp')
    (h.eval ha hb d)

include h ha hb hw hv ta tb hp hp' hd hd' in
theorem visible (fa : A.HasTransfer) (fb : B.HasTransfer) :
    A.Visible d ↔ B.Visible (Q.stableIndex d) := by
  rw [A.visible_iff fa ha,B.visible_iff fb hb,h.image ha hb hw hv ta tb hp hp' d hd hd']
  cases A.image d <;> simp

include h ha hb hw hv ta tb hp hp' hd hd' in
/-- The equality on admissible tests extends to arbitrary matching tests
for this index. No admissibility of the two auxiliary tests is needed. -/
theorem all_tests {f : T.space} {g : A.tests.space} {g' : B.tests.space}
    (hm : A.Match f g) (hm' : B.Match (P.test f) g') :
    A.basis.endoscopic d.val g = B.basis.endoscopic (Q.stableIndex d).val g' := by
  rw [ha _ _ hm d,hb _ _ hm' _,h.image ha hb hw hv ta tb hp hp' d hd hd']
  cases A.image d with
  | none => rfl
  | some x => exact (P.extended x.1 x.2 f).symm

end Intertwines
end AuxiliaryTransfer
end Langlands.Stabilization.Geometric
