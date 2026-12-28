import Langlands.Stabilization.Geometric.UnipotentTransferEnlargement
import Langlands.Stabilization.Geometric.UnipotentVisibleTransport

/-! # Columns of a realized transfer restricted along the units -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange Langlands.Stabilization.Geometric.Descent.BasisTransport

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

namespace DistributionBasis

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

/-- One transfer image with its added-place scalar, extended by zero
at an absent image. -/
def weightedImage (x : Option D.ΔE) (c : ℂ) : D.Blocks := c • imageBlocks D x

variable {D}

theorem weighted_finite (x : Option D.ΔE) (c : ℂ) : D.FiniteOnSupports (D.weightedImage x c) := by
  intro X hX
  apply (image_finite x X hX).subset
  intro p h
  exact ⟨fun hp => h.1 (by simp [weightedImage,hp]), h.2⟩

theorem weighted_eval (x : Option D.ΔE) (c : ℂ) (f : T.space) :
    D.blockSum (D.weightedImage x c) f = c * D.blockSum (imageBlocks D x) f := by
  simp only [blockSum,weightedImage,Pi.smul_apply,Submodule.coe_smul_of_tower,
    LinearMap.smul_apply,smul_eq_mul,mul_finsum]

theorem weighted_entry (x : Option D.ΔE) (c : ℂ) (p : ζ.Part V) (j : D.delta p) :
    (D.B p).repr (D.weightedImage x c p) j = if x = some ⟨p,j⟩ then c else 0 := by
  by_cases h : x = some ⟨p,j⟩
  · subst x
    simp [weightedImage,imageBlocks]
  · have he := not_ne_iff.mp (mt (image_coord x p j).mp h)
    simp [weightedImage,he,h]

theorem compare_weighted (hw : ζ.WeylConstant V) (hv : D.LocalVariation elliptic)
    (x y : Option D.ΔE) (c d : ℂ)
    (h : ∀ f ∈ T.adm, c * D.blockSum (imageBlocks D x) f = d * D.blockSum (imageBlocks D y) f)
    (p : ζ.Part V) (hp : ζ.IsUnipotentPart V p) (j : D.delta p) :
    (if x = some ⟨p,j⟩ then c else 0) = (if y = some ⟨p,j⟩ then d else 0) := by
  have hx := weighted_finite x c
  have hy := weighted_finite y d
  have hfin : D.FiniteOnSupports (D.weightedImage x c - D.weightedImage y d) := by
    intro X hX
    apply ((hx X hX).union (hy X hX)).subset
    rintro q ⟨hq,hq'⟩
    by_cases he : D.weightedImage x c q = 0
    · exact Or.inr ⟨fun hz => hq (by simp [he,hz]), hq'⟩
    · exact Or.inl ⟨he,hq'⟩
  have ha := (((localization D).2.2 hw).2.1 ⟨p,j⟩).mp (D.admissibleΔE_of_identity _ hp)
  have eq : D.weightedImage x c p = D.weightedImage y d p := by
    apply sub_eq_zero.mp
    apply (((localization D).2.2 hw).2.2 elliptic hv _ hfin).1.mp _ p ha
    intro f hf
    have hs : D.blockSum (D.weightedImage x c - D.weightedImage y d) f =
        D.blockSum (D.weightedImage x c) f - D.blockSum (D.weightedImage y d) f :=
      finsum_sub_distrib ((localization D).2.1 _ hx f).1 ((localization D).2.1 _ hy f).1
    rw [hs,weighted_eval,weighted_eval,h f hf,sub_self]
  rw [← weighted_entry,← weighted_entry,eq]

end DistributionBasis

namespace RealizedTransfer.Level.Realizes

variable [DecidableEq (Place F)] {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v) (H : A.data.Hypotheses)
    (hn : ∀ g ∈ A.basis.stablyNull, Q.tensor g v ∈ B.basis.stablyNull)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ha : (A.auxiliary hR hQ hP).HasTransfer ∧ (A.auxiliary hR hQ hP).MatchesBasis)
    (hb : ((B.entry P.subset).auxiliary hR hQ hP).MatchesBasis)
    (J : Q.Indexed) (d : ↥A.basis.Δ) (l : J.Stable) (hd : J.productE d.val l ∈ B.basis.Δ)

include r H hn ha hb in
theorem unit_eval (f : T.space) :
    J.stableOrbital l v * D.blockSum (imageBlocks D (A.image d)) f =
      E.blockSum (imageBlocks E (B.image ⟨J.productE d.val l,hd⟩)) (P.tensor f u) := by
  obtain ⟨g,hg⟩ := ha.1.1 f
  have h₁ : A.basis.endoscopic d.val g = D.blockSum (imageBlocks D (A.image d)) f :=
    (ha.2 _ _ hg d).trans (image_eval _ _).symm
  have h₂ : B.basis.endoscopic (J.productE d.val l) (Q.tensor g v) =
      E.blockSum (imageBlocks E (B.image ⟨J.productE d.val l,hd⟩)) (P.tensor f u) :=
    (hb _ _ (r.match_tensor H hn hg) ⟨_,hd⟩).trans (image_eval _ _).symm
  rw [← h₂,J.productE_apply,h₁,mul_comm]

include r H hn ha hb in
/-- If the enlarged image is absent, only the zero added unit value can
hide a nonzero original image. No local variation is needed here. -/
theorem of_absent (h : B.image ⟨J.productE d.val l,hd⟩ = none) :
    J.stableOrbital l v = 0 ∨ A.image d = none := by
  refine or_iff_not_imp_left.mpr fun hv => ?_
  have hz (f : T.space) := r.unit_eval H hn hR hQ hP ha hb J d l hd f
  cases he : A.image d with
  | none => rfl
  | some x =>
    exfalso
    apply (D.B x.1).ne_zero x.2
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    have hf := hz f
    rw [h,he,image_eval,image_eval] at hf
    exact (mul_eq_zero.mp hf).resolve_left hv

include r H hn ha hb in
/-- Compare entries at the original identity part when the enlarged
transfer image factors. Neither of the two unit values is divided out. -/
theorem unit_entry (hw : ζ.WeylConstant V) (hv : D.LocalVariation elliptic)
    (I : P.Indexed) (y : D.ΔE) (k : I.Stable)
    (h : B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k))
    (p : ζ.Part V) (hp : ζ.IsUnipotentPart V p) (j : D.delta p) :
    (if A.image d = some ⟨p,j⟩ then J.stableOrbital l v else 0) =
      (if some y = some ⟨p,j⟩ then I.stableOrbital k u else 0) := by
  refine DistributionBasis.compare_weighted hw hv _ _ _ _ ?_ p hp j
  intro f _
  rw [r.unit_eval H hn hR hQ hP ha hb J d l hd,h,image_eval,image_eval]
  exact (I.productE_apply y k f u).trans (mul_comm _ _)

end RealizedTransfer.Level.Realizes
end Langlands.Stabilization.Geometric
