import Langlands.Ngo.Counting.TorsorRealization

/-! # Section labels for arrows between quotient torsors -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting.Realization

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology

universe u

-- Geometric group points use `algSpec`, while torsor sections use the
-- definitionally equal `ringTest` for their common test scheme.
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (CommRingCat.of k))}
  {X : Over (Spec (CommRingCat.of k))} [a : SchemeAction G.toGrp X]
  {A B : QuotientObject G.toGrp X}

private theorem arrow_point (f : A ⟶ B) (x : GeoSection k G A) :
    sectionPoint k G B (f.e.hom.app _ x) = sectionPoint k G A x :=
  congrArg (fun t => (t.app _ x).down) f.comm

private theorem arrow_twist (f : A ⟶ B) (x : GeoSection k G A) (g : Gal(AlgebraicClosure k/k)) :
    sectionTwist k G B (f.e.hom.app _ x) g = sectionTwist k G A x g := by
  symm
  apply B.P.action.eq_diff
  erw [← NatTrans.naturality_apply f.e.hom, ← f.equivariant]
  exact congrArg (f.e.hom.app _) (A.P.action.diff_act _ _)

/-- A change of section by left translation changes the twist by the
corresponding twisted conjugation. -/
private theorem translate_twist (y : GeoSection k G B) (t : geometricPoints k G)
    (g : Gal(AlgebraicClosure k/k)) :
    sectionTwist k G B (B.P.action.act t y) g = t * sectionTwist k G B y g * (g • t)⁻¹ := by
  symm
  apply B.P.action.eq_diff
  rw [B.P.action.naturality]
  change B.P.action.act (t * sectionTwist k G B y g * (g • t)⁻¹)
    (B.P.action.act (g • t) (B.P.F.map (ringTestMap k g.toAlgHom).op y)) = _
  rw [← B.P.action.mul_act, inv_mul_cancel_right, B.P.action.mul_act]
  exact congrArg (B.P.action.act t) (B.P.action.diff_act _ _)

private theorem translate_point (y : GeoSection k G B) (t : geometricPoints k G) :
    letI := geometricAction k G a
    sectionPoint k G B (B.P.action.act t y) = t • sectionPoint k G B y :=
  B.equivariant t y

private theorem label_act (x : GeoSection k G A) (y : GeoSection k G B) (f : A ⟶ B) :
    B.P.action.act (sectionLabel k G x y f) (f.e.hom.app _ x) = y :=
  B.P.action.diff_act _ _

/-- Once matching sections determine a unique arrow, arbitrary arrows are
classified by the changes of section transporting the point and twist. -/
theorem labels (A B : QuotientObject G.toGrp X) (x : GeoSection k G A) (y : GeoSection k G B)
    (h : ∀ y' : GeoSection k G B, sectionPoint k G A x = sectionPoint k G B y' →
      (∀ g, sectionTwist k G A x g = sectionTwist k G B y' g) →
      ∃! f : A ⟶ B, f.e.hom.app _ x = y') :
    letI := geometricAction k G a
    ∃ e : (A ⟶ B) ≃ {t : geometricPoints k G //
      t • sectionPoint k G A x = sectionPoint k G B y ∧
      ∀ g, sectionTwist k G B y g = t * sectionTwist k G A x g * (g • t)⁻¹},
      ∀ f, (e f).val = sectionLabel k G x y f := by
  let := geometricAction k G a
  let L (f : A ⟶ B) : {t : geometricPoints k G //
      t • sectionPoint k G A x = sectionPoint k G B y ∧
      ∀ g, sectionTwist k G B y g = t * sectionTwist k G A x g * (g • t)⁻¹} :=
    ⟨sectionLabel k G x y f, by
      erw [← arrow_point f x, ← translate_point, label_act], fun g => by
      erw [← arrow_twist f x g, ← translate_twist, label_act]⟩
  have hi : Function.Injective L := by
    intro f f' e
    have he : sectionLabel k G x y f = sectionLabel k G x y f' := congrArg Subtype.val e
    have hx : f'.e.hom.app _ x = f.e.hom.app _ x := by
      have eq := (label_act x y f').trans (label_act x y f).symm
      rw [he] at eq
      have eq' := congrArg (B.P.action.act (sectionLabel k G x y f')⁻¹) eq
      simp only [← B.P.action.mul_act, inv_mul_cancel, B.P.action.one_act] at eq'
      exact eq'
    exact (h _ (arrow_point f x).symm (fun g => (arrow_twist f x g).symm)).unique rfl hx
  have hs : Function.Surjective L := by
    rintro ⟨t, hm, hz⟩
    let y' : GeoSection k G B := B.P.action.act t⁻¹ y
    have hm' : sectionPoint k G A x = sectionPoint k G B y' := by
      unfold y'
      rw [translate_point, ← hm, inv_smul_smul]
    have hz' (g) : sectionTwist k G A x g = sectionTwist k G B y' g := by
      unfold y'
      rw [translate_twist, hz, smul_inv']
      group
    obtain ⟨f, hf⟩ := (h y' hm' hz').exists
    refine ⟨f, Subtype.ext ?_⟩
    change sectionLabel k G x y f = t
    symm
    apply B.P.action.eq_diff
    erw [hf]
    unfold y'
    rw [← B.P.action.mul_act, mul_inv_cancel, B.P.action.one_act]
  exact ⟨Equiv.ofBijective L ⟨hi, hs⟩, fun _ => rfl⟩

end Langlands.Ngo.Counting.Realization
