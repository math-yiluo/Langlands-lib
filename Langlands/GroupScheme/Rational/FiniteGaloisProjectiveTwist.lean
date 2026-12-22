import Langlands.GroupScheme.Rational.FiniteGaloisTwistExistence
import Langlands.GroupScheme.GaloisCocycleConstruction

/-! # Twisting by a projective Galois cocycle over a finite Galois extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.GaloisCocycle

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {G : GroupScheme (Spec (CommRingCat.of k))}

private abbrev overlap (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Descent.fst (Descent.fieldMap k L) ≫ Descent.fieldMap k L)

private def pair {Z : Over (Spec (CommRingCat.of k))} (a b : Z ⟶ cover k L) :
    Z ⟶ overlap k L :=
  Over.homMk (pullback.lift a.left b.left (a.w.trans b.w.symm)) (by
    change pullback.lift a.left b.left _ ≫ Descent.fst (Descent.fieldMap k L) ≫
      Descent.fieldMap k L = Z.hom
    rw [pullback.lift_fst_assoc]
    exact a.w)

private theorem pair_comp {Z W : Over (Spec (CommRingCat.of k))}
    (t : W ⟶ Z) (a b : Z ⟶ cover k L) :
    pair (t ≫ a) (t ≫ b) = t ≫ pair a b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp [pair]

variable [FiniteDimensional k L] [IsGalois k L]

private abbrev componentObjects (k L : Type u) [Field k] [Field L] [Algebra k L] :
    Fin (Module.finrank k L) → Scheme.{u} :=
  fun _ => Spec (CommRingCat.of L)

private abbrev componentMap : (∐ componentObjects k L) ⟶ (overlap k L).left :=
  Sigma.desc (Descent.finiteGaloisComponent k L)

private instance : IsIso (componentMap (k := k) (L := L)) :=
  Descent.finiteGaloisComponent_isIso_desc k L

@[reassoc]
private theorem i_comp_componentMap (i : Fin (Module.finrank k L)) :
    Sigma.ι (componentObjects k L) i ≫ componentMap = Descent.finiteGaloisComponent k L i :=
  Sigma.ι_comp_desc _ _

private theorem pair_translated {Z : Over (Spec (CommRingCat.of k))}
    (a : Z ⟶ cover k L) (i : Fin (Module.finrank k L)) :
    (pair a (a ≫ arrow k L (Descent.galoisIndexEquiv k L i))).left =
      a.left ≫ Descent.finiteGaloisComponent k L i := by
  apply pullback.hom_ext
  · rw [show (pair a (a ≫ arrow k L (Descent.galoisIndexEquiv k L i))).left ≫
        Descent.fst (Descent.fieldMap k L) = a.left from pullback.lift_fst _ _ _,
      Category.assoc, Descent.finiteGaloisComponent_fst]
    exact (Category.comp_id (a.left : Z.left ⟶ Spec (CommRingCat.of L))).symm
  · rw [show (pair a (a ≫ arrow k L (Descent.galoisIndexEquiv k L i))).left ≫
        Descent.snd (Descent.fieldMap k L) =
        (a ≫ arrow k L (Descent.galoisIndexEquiv k L i)).left from pullback.lift_snd _ _ _,
      Category.assoc, Descent.finiteGaloisComponent_snd]
    rfl

private def overlapValue (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L)) :
    overlap k L ⟶ G.X :=
  Over.homMk (inv (componentMap (k := k) (L := L)) ≫
    Sigma.desc (fun i => (c (Descent.galoisIndexEquiv k L i)).left)) (by
      apply (cancel_epi (componentMap (k := k) (L := L))).mp
      apply Sigma.hom_ext
      intro i
      rw [Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc_assoc, i_comp_componentMap_assoc]
      change (c (Descent.galoisIndexEquiv k L i)).left ≫ G.X.hom =
        Descent.finiteGaloisComponent k L i ≫ (overlap k L).hom
      exact (c (Descent.galoisIndexEquiv k L i)).w.trans (by
        change Descent.fieldMap k L = Descent.finiteGaloisComponent k L i ≫
          Descent.fst (Descent.fieldMap k L) ≫ Descent.fieldMap k L
        rw [Descent.finiteGaloisComponent_fst_assoc]))

private theorem pair_value (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L))
    {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L) (σ : L ≃ₐ[k] L) :
    pair a (a ≫ arrow k L σ) ≫ overlapValue c = a ≫ c σ := by
  let i := (Descent.galoisIndexEquiv k L).symm σ
  have hi : Descent.galoisIndexEquiv k L i = σ := (Descent.galoisIndexEquiv k L).apply_symm_apply σ
  rw [← hi]
  apply Over.OverMorphism.ext
  change (pair a _).left ≫ (overlapValue c).left = a.left ≫ (c _).left
  rw [pair_translated]
  have h : Descent.finiteGaloisComponent k L i ≫
      inv (componentMap (k := k) (L := L)) = Sigma.ι (componentObjects k L) i := by
    apply (cancel_mono (componentMap (k := k) (L := L))).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (i_comp_componentMap i).symm
  change (a.left ≫ Descent.finiteGaloisComponent k L i) ≫
    inv (componentMap (k := k) (L := L)) ≫
      Sigma.desc (fun j => (c (Descent.galoisIndexEquiv k L j)).left) = _
  rw [Category.assoc, ← Category.assoc (Descent.finiteGaloisComponent k L i), h,
    Sigma.ι_comp_desc]

private theorem hom_ext_of_translated_pair {Z Y : Over (Spec (CommRingCat.of k))}
    (a b : Z ⟶ cover k L) (f g : Z ⟶ Y)
    (h : ∀ {W : Over (Spec (CommRingCat.of k))} (t : W ⟶ Z) (σ : L ≃ₐ[k] L),
      t ≫ b = (t ≫ a) ≫ arrow k L σ → t ≫ f = t ≫ g) : f = g := by
  let q := (pair a b).left ≫ inv (componentMap (k := k) (L := L))
  let 𝒱 := sigmaOpenCover (componentObjects k L)
  let 𝒰 : Z.left.OpenCover := 𝒱.pullback₁ q
  apply Over.OverMorphism.ext
  apply 𝒰.hom_ext
  intro i
  let t : Over.mk (𝒰.f i ≫ Z.hom) ⟶ Z := Over.homMk (𝒰.f i)
  let s := 𝒱.pullbackHom q i
  have hp : t.left ≫ (pair a b).left = s ≫ Descent.finiteGaloisComponent k L i := by
    have hq := (𝒱.pullbackHom_map q i).symm
    change t.left ≫ q = s ≫ Sigma.ι (componentObjects k L) i at hq
    have hd := congrArg (fun m => m ≫ componentMap (k := k) (L := L)) hq
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, q, i_comp_componentMap]
      using hd
  have ha : t.left ≫ a.left = s := by
    have hf := congrArg (fun f => f ≫ Descent.fst (Descent.fieldMap k L)) hp
    simp only [Category.assoc, show (pair a b).left ≫ Descent.fst (Descent.fieldMap k L) =
      a.left from pullback.lift_fst _ _ _, Descent.finiteGaloisComponent_fst] at hf
    exact hf.trans (Category.comp_id s)
  have hb : t ≫ b = (t ≫ a) ≫ arrow k L (Descent.galoisIndexEquiv k L i) := by
    apply Over.OverMorphism.ext
    change t.left ≫ b.left = (t.left ≫ a.left) ≫ _
    rw [ha]
    change t.left ≫ (b.left : Z.left ⟶ Spec (CommRingCat.of L)) =
      s ≫ Spec.map (CommRingCat.ofHom (Descent.galoisIndexEquiv k L i).toRingHom)
    have hs := congrArg (fun f => f ≫ Descent.snd (Descent.fieldMap k L)) hp
    simpa only [Category.assoc, show (pair a b).left ≫ Descent.snd (Descent.fieldMap k L) =
      b.left from pullback.lift_snd _ _ _, Descent.finiteGaloisComponent_snd]
      using hs
  exact congrArg (fun m => m.left) (h t _ hb)

/-- The point of `G` over a pair of points of the cover of `Spec k` by `Spec L`: on the
component of the double overlap where the second point is the first one moved by `σ`, it is
the value `c σ`. -/
private def pairValue (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L))
    {Z : Over (Spec (CommRingCat.of k))} (a b : Z ⟶ cover k L) : Z ⟶ G.X :=
  pair a b ≫ overlapValue c

private theorem comp_pairValue (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L))
    {Z W : Over (Spec (CommRingCat.of k))} (t : W ⟶ Z) (a b : Z ⟶ cover k L) :
    t ≫ pairValue c a b = pairValue c (t ≫ a) (t ≫ b) := by
  rw [pairValue, pairValue, pair_comp, Category.assoc]

private theorem pairValue_translate (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L))
    {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L) (σ : L ≃ₐ[k] L) :
    pairValue c a (a ≫ arrow k L σ) = a ≫ c σ :=
  pair_value c a σ

variable (c : (L ≃ₐ[k] L) → G.affinePoints (CommAlgCat.of k L))
  (hc : ∀ (σ τ : L ≃ₐ[k] L) {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L)
    (g : Z ⟶ G.X),
    Commute (a ≫ ((c (σ * τ))⁻¹ * (c σ * GaloisPoint.conjugate k L G σ (c τ)))) g)

include hc in
private theorem conj_cocycle_translated {Z : Over (Spec (CommRingCat.of k))}
    (a : Z ⟶ cover k L) (σ τ : L ≃ₐ[k] L) (g : Z ⟶ G.X) :
    (pairValue c (a ≫ arrow k L σ) ((a ≫ arrow k L σ) ≫ arrow k L τ))⁻¹ *
        ((pairValue c a (a ≫ arrow k L σ))⁻¹ * g * pairValue c a (a ≫ arrow k L σ)) *
        pairValue c (a ≫ arrow k L σ) ((a ≫ arrow k L σ) ≫ arrow k L τ) =
      (pairValue c a ((a ≫ arrow k L σ) ≫ arrow k L τ))⁻¹ * g *
        pairValue c a ((a ≫ arrow k L σ) ≫ arrow k L τ) := by
  rw [pairValue_translate c (a ≫ arrow k L σ) τ, pairValue_translate c a σ,
    Category.assoc a (arrow k L σ) (arrow k L τ), ← arrow_mul, pairValue_translate c a (σ * τ)]
  have hB : (a ≫ arrow k L σ) ≫ c τ = a ≫ GaloisPoint.conjugate k L G σ (c τ) := by
    rw [Category.assoc]
    rfl
  rw [hB]
  have hD : a ≫ ((c (σ * τ))⁻¹ * (c σ * GaloisPoint.conjugate k L G σ (c τ))) =
      (a ≫ c (σ * τ))⁻¹ * ((a ≫ c σ) * (a ≫ GaloisPoint.conjugate k L G σ (c τ))) := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv]
  have hcomm := hc σ τ a ((a ≫ c (σ * τ))⁻¹ * g * (a ≫ c (σ * τ)))
  rw [hD] at hcomm
  generalize a ≫ c σ = A at hcomm ⊢
  generalize a ≫ GaloisPoint.conjugate k L G σ (c τ) = B at hcomm ⊢
  generalize a ≫ c (σ * τ) = C at hcomm ⊢
  calc B⁻¹ * (A⁻¹ * g * A) * B = (C⁻¹ * (A * B))⁻¹ * (C⁻¹ * g * C) * (C⁻¹ * (A * B)) := by
        group
    _ = C⁻¹ * g * C := by
        rw [mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]

include hc in
private theorem conj_cocycle {Z : Over (Spec (CommRingCat.of k))}
    (b d e : Z ⟶ cover k L) (g : Z ⟶ G.X) :
    (pairValue c d e)⁻¹ * ((pairValue c b d)⁻¹ * g * pairValue c b d) * pairValue c d e =
      (pairValue c b e)⁻¹ * g * pairValue c b e := by
  apply hom_ext_of_translated_pair b d
  intro W t σ hs
  simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_pairValue]
  rw [hs]
  apply hom_ext_of_translated_pair ((t ≫ b) ≫ arrow k L σ) (t ≫ e)
  intro V r τ ht
  simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_pairValue]
  rw [ht]
  have h := conj_cocycle_translated c hc (r ≫ t ≫ b) σ τ (r ≫ t ≫ g)
  simp only [Category.assoc] at h ⊢
  exact h

/-- The conjugation overlap data of a projective cocycle: over a pair `(b, d)` of points of
the cover, conjugation by the inverse of the value at the pair. -/
def projectiveOverlap (hc : ∀ (σ τ : L ≃ₐ[k] L) {Z : Over (Spec (CommRingCat.of k))}
      (a : Z ⟶ cover k L) (g : Z ⟶ G.X),
      Commute (a ≫ ((c (σ * τ))⁻¹ * (c σ * GaloisPoint.conjugate k L G σ (c τ)))) g) :
    PointDescent.PointOverlap (Spec.map (CommRingCat.ofHom (algebraMap k L))) G where
  toFun b d := MulAut.conj (pairValue c b d)⁻¹
  naturality t b d g := by
    simp only [MulAut.conj_apply, inv_inv, MonObj.comp_mul, GrpObj.comp_inv, comp_pairValue]
  cocycle b d e g := by
    simp only [MulAut.conj_apply, inv_inv]
    exact conj_cocycle c hc b d e g

include hc in
/-- **Projective twisting over a finite Galois extension.** Let `L/k` be finite Galois, `G`
an affine group scheme over `k` and `c : Gal(L/k) → G(L)` a map whose coboundary defect
`c(στ)⁻¹ c(σ) σ(c(τ))` is central. Then there are an affine group scheme `H` over `k` and
natural isomorphisms `e` from `G` to `H` on the points of the cover `Spec L → Spec k` such
that moving the coordinate by `σ` changes `e` by the inner automorphism of `c σ`. -/
theorem exists_projectiveTwist (hG : IsAffineHom G.X.hom) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (e : LocalGroupIso G H (cover k L)),
      IsAffineHom H.X.hom ∧
        ∀ {Z : Over (Spec (CommRingCat.of k))} (a : Z ⟶ cover k L) (σ : L ≃ₐ[k] L)
          (g : Z ⟶ G.X),
          e.toFun (a ≫ arrow k L σ) g = e.toFun a ((a ≫ c σ) * g * (a ≫ c σ)⁻¹) := by
  let p : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k L))
  let φ := projectiveOverlap c hc
  have hGL : IsAffineHom ((baseChange p).obj G).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom p)
    infer_instance
  obtain ⟨s, hs⟩ :=
    affineGroupSchemeFiniteGaloisObjectDescent k L ((baseChange p).obj G) hGL
      (PointDescent.pointDatum φ)
  refine ⟨s.obj, PointDescent.solutionLocalIso s.iso, hs, ?_⟩
  intro Z a σ g
  have h := PointDescent.solutionLocalIso_overlap φ s.iso s.compatible a (a ≫ arrow k L σ)
    ((a ≫ c σ) * g * (a ≫ c σ)⁻¹)
  have hφ : φ.toFun a (a ≫ arrow k L σ) ((a ≫ c σ) * g * (a ≫ c σ)⁻¹) = g := by
    change MulAut.conj (pairValue c a (a ≫ arrow k L σ))⁻¹ _ = g
    rw [pairValue_translate, MulAut.conj_apply, inv_inv]
    group
  rw [hφ] at h
  exact h

end Langlands.GroupScheme.GaloisCocycle
