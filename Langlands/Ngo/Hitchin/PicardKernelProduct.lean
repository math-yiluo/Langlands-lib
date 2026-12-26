import Langlands.Ngo.Hitchin.PicardKernel
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TorsorProductPullback

/-! # Kernel products of reductions: existence, symmetry and restriction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.TwistBaseChange

namespace Langlands.Ngo.Hitchin.KernelProduct

variable {B : Scheme.{u}} (X : Over B) {J K : CommGroupScheme X.left} (j : J ⟶ K)

/-- The comparison homomorphism after base change to a curve family. -/
abbrev inc (T : Over B) :
    (Over.pullback (family X T).hom).obj J.X ⟶ (Over.pullback (family X T).hom).obj K.X :=
  (Over.pullback (family X T).hom).map (CommGroupScheme.groupHom j).hom.hom

/-- After base change, the kernel action is translation through the comparison
homomorphism. -/
lemma translate {T : Over B} {W : Over (family X T).left}
    (g : W ⟶ ((baseChange (family X T).hom).obj J.toGrp).X)
    (a : W ⟶ (Over.pullback (family X T).hom).obj K.X) :
    letI := kernelAction X j
    letI := TwistBaseChange.action (family X T).hom J.toGrp K.X
    g • a = (show W ⟶ ((CommGroupScheme.baseChange (family X T).hom).obj K).X from
        g ≫ inc X j T) *
      (show W ⟶ ((CommGroupScheme.baseChange (family X T).hom).obj K).X from a) := by
  let _ := kernelAction X j
  apply (point (family X T).hom K.X W).injective
  refine (point_smul _ J.toGrp K.X g a).trans ?_
  refine (kernelAction_apply X j _ _).trans ?_
  refine Eq.trans ?_ (point_binary _ μ[K.X] (g ≫ inc X j T) a).symm
  exact congrArg (fun z => z * point (family X T).hom K.X W a)
    (point_map _ (CommGroupScheme.groupHom j).hom.hom g).symm

/-- Two reductions have a kernel product. -/
theorem exists_isKernelProduct [IsAffineHom J.toGrp.X.hom] {T : Over B}
    (R S : picardKernelFiber X j T) : ∃ Q, IsKernelProduct X j R S Q := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  have : IsAffineHom ((baseChange (family X T).hom).obj J.toGrp).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback J.X.hom (family X T).hom) ‹_›
  obtain ⟨D⟩ := ContractedProduct.nonempty twistedTorsorStatement R.P S.P
  let a {W : Over (family X T).left} (p : W ⟶ R.P.X) (s : W ⟶ S.P.X) :
      W ⟶ (Over.pullback (family X T).hom).obj K.X :=
    (show W ⟶ ((CommGroupScheme.baseChange (family X T).hom).obj K).X from p ≫ R.a.hom) *
      (show W ⟶ ((CommGroupScheme.baseChange (family X T).hom).obj K).X from s ≫ S.a.hom)
  have hn : ∀ {W V : Over (family X T).left} (t : W ⟶ V) (p : V ⟶ R.P.X) (s : V ⟶ S.P.X),
      t ≫ a p s = a (t ≫ p) (t ≫ s) := by
    intro W V t p s
    simp only [a, MonObj.comp_mul, Category.assoc]
  have hl : ∀ {W : Over (family X T).left}
      (h : W ⟶ ((baseChange (family X T).hom).obj J.toGrp).X)
      (p : W ⟶ R.P.X) (s : W ⟶ S.P.X), a (h • p) s = h • a p s := by
    intro W h p s
    simp only [a]
    rw [R.a.equivariant, translate, translate, mul_assoc]
  have hr : ∀ {W : Over (family X T).left}
      (h : W ⟶ ((baseChange (family X T).hom).obj J.toGrp).X)
      (p : W ⟶ R.P.X) (s : W ⟶ S.P.X), a p (h • s) = h • a p s := by
    intro W h p s
    simp only [a]
    rw [S.a.equivariant, translate, translate, mul_left_comm]
  let b := a (fst R.P.X S.P.X) (snd R.P.X S.P.X)
  have hb : ∀ {W : Over (family X T).left} (p : W ⟶ R.P.X) (s : W ⟶ S.P.X),
      lift p s ≫ b = a p s := by
    intro W p s
    simp only [b]
    rw [hn, lift_fst, lift_snd]
  obtain ⟨c, hc, -⟩ := D.existsUnique_desc b (by intro W h p s; rw [hb, hb, hl, hr])
  have he : ∀ {W : Over (family X T).left}
      (h : W ⟶ ((baseChange (family X T).hom).obj J.toGrp).X)
      (z : W ⟶ D.Q.X), (h • z) ≫ c = h • (z ≫ c) := by
    intro W h z
    apply D.local_lift_ext z
    intro U t p r hz
    rw [← Category.assoc, ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc, ← hz,
      ← D.smul_left, Category.assoc, Category.assoc, hc, hb, hb, hl]
  refine ⟨⟨D.Q, ⟨c, he⟩⟩, D, 𝟙 _, ?_⟩
  intro U r s
  change lift r s ≫ D.q ≫ 𝟙 _ ≫ c = _
  rw [Category.id_comp, hc, hb]

/-- Kernel products in the two orders are isomorphic. -/
theorem nonempty_iso_swap {T : Over B} {R S Q Q' : picardKernelFiber X j T}
    (h : IsKernelProduct X j R S Q) (h' : IsKernelProduct X j S R Q') : Nonempty (Q ≅ Q') := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  obtain ⟨D, i, hi⟩ := h
  obtain ⟨D', i', hi'⟩ := h'
  have key : (D.braiding D').iso.hom ≫ i'.iso.hom ≫ Q'.a.hom = i.iso.hom ≫ Q.a.hom := by
    apply D.hom_ext
    intro W p r
    rw [ContractedProduct.lift_braiding_assoc, hi', hi, mul_comm]
  refine ⟨(Groupoid.isoEquivHom _ _).symm ⟨i.symm ≫ D.braiding D' ≫ i', ?_⟩⟩
  change i.iso.inv ≫ (D.braiding D').iso.hom ≫ i'.iso.hom ≫ Q'.a.hom = Q.a.hom
  rw [key, Iso.inv_hom_id_assoc]

/-- Base change carries products of points to products of points. -/
lemma pullback_map_mul {S₁ S₂ : Scheme.{u}} (c : S₂ ⟶ S₁) (M : GroupScheme S₁) {P : Over S₁}
    {W : Over S₂} (α β : P ⟶ M.X) (x : W ⟶ (Over.pullback c).obj P) :
    x ≫ (Over.pullback c).map (α * β) =
      (show W ⟶ ((baseChange c).obj M).X from x ≫ (Over.pullback c).map α) *
        (show W ⟶ ((baseChange c).obj M).X from x ≫ (Over.pullback c).map β) := by
  apply (point c M.X W).injective
  refine (point_map c (α * β) x).trans ?_
  refine (MonObj.comp_mul _ _ _).trans ?_
  refine Eq.trans ?_ (point_binary c μ[M.X] _ _).symm
  exact congrArg₂ (fun u v => lift u v ≫ μ[M.X]) (point_map c α x).symm (point_map c β x).symm

/-- The comparison of iterated pullbacks of a group scheme is its group comparison. -/
lemma targetComparison_hom_eq {S₀ S₁ S₂ : Scheme.{u}} (G : GroupScheme S₀) (b : S₁ ⟶ S₀)
    (c : S₂ ⟶ S₁) (d : S₂ ⟶ S₀) (e : c ≫ b = d) :
    (QuotientObject.targetComparison G.X b c d e).hom =
      (Descent.pullbackComparison b c d e G).hom.hom.hom := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · rw [QuotientObject.targetComparison_fst, Descent.pullbackComparison_hom_fst]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

/-- The comparison of iterated pullbacks is multiplicative. -/
lemma targetComparison_mul {S₀ S₁ S₂ : Scheme.{u}} (G : GroupScheme S₀) (b : S₁ ⟶ S₀)
    (c : S₂ ⟶ S₁) (d : S₂ ⟶ S₀) (e : c ≫ b = d) {W : Over S₂}
    (x y : W ⟶ ((baseChange c).obj ((baseChange b).obj G)).X) :
    (x * y) ≫ (QuotientObject.targetComparison G.X b c d e).hom =
      (show W ⟶ ((baseChange d).obj G).X from
          x ≫ (QuotientObject.targetComparison G.X b c d e).hom) *
        (show W ⟶ ((baseChange d).obj G).X from
          y ≫ (QuotientObject.targetComparison G.X b c d e).hom) := by
  rw [targetComparison_hom_eq]
  exact MonObj.mul_comp x y _

set_option maxHeartbeats 2000000 in
/-- Kernel products restrict to kernel products. -/
theorem isKernelProduct_reindex {T T' : Over B} (f : T' ⟶ T) {R S Q : picardKernelFiber X j T}
    (h : IsKernelProduct X j R S Q) :
    letI := kernelAction X j
    IsKernelProduct X j
      ((QuotientObject.reindex J.toGrp K.X ((Over.pullback X.hom).map f)).obj R)
      ((QuotientObject.reindex J.toGrp K.X ((Over.pullback X.hom).map f)).obj S)
      ((QuotientObject.reindex J.toGrp K.X ((Over.pullback X.hom).map f)).obj Q) := by
  let _ := kernelAction X j
  let _ := TwistBaseChange.action (family X T).hom J.toGrp K.X
  let _ := TwistBaseChange.action (family X T').hom J.toGrp K.X
  obtain ⟨D, i, hi⟩ := h
  let F : family X T' ⟶ family X T := (Over.pullback X.hom).map f
  let c := F.left
  let tc := QuotientObject.targetComparison K.X (family X T).hom c (family X T').hom (Over.w F)
  have hq : D.q ≫ i.iso.hom ≫ Q.a.hom =
      (show R.P.X ⊗ S.P.X ⟶ ((baseChange (family X T).hom).obj K.toGrp).X from
          fst _ _ ≫ R.a.hom) *
        (show R.P.X ⊗ S.P.X ⟶ ((baseChange (family X T).hom).obj K.toGrp).X from
          snd _ _ ≫ S.a.hom) := by
    have := hi _ (fst _ _) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at this
    exact this
  refine ⟨(D.pullback c).changeGroup (FppfTorsor.groupComparison J.toGrp F),
    (FppfTorsor.reindex J.toGrp F).map i, ?_⟩
  intro U r s
  let x : U ⟶ (Over.pullback c).obj (R.P.X ⊗ S.P.X) :=
    lift r s ≫ Functor.LaxMonoidal.μ (Over.pullback c) R.P.X S.P.X
  have hr : x ≫ (Over.pullback c).map (fst _ _) = r := by
    simp only [x, Category.assoc, Functor.Monoidal.μ_fst]
    exact lift_fst _ _
  have hs : x ≫ (Over.pullback c).map (snd _ _) = s := by
    simp only [x, Category.assoc, Functor.Monoidal.μ_snd]
    exact lift_snd _ _
  have e1 : lift r s ≫ binary c D.q ≫ (Over.pullback c).map i.iso.hom ≫
      (Over.pullback c).map Q.a.hom ≫ tc.hom =
        (x ≫ (Over.pullback c).map (D.q ≫ i.iso.hom ≫ Q.a.hom)) ≫ tc.hom := by
    simp only [x, binary, Functor.map_comp, Category.assoc]
  refine e1.trans ?_
  rw [hq]
  refine (congrArg (· ≫ tc.hom)
    (pullback_map_mul c ((baseChange (family X T).hom).obj K.toGrp) _ _ x)).trans ?_
  refine (targetComparison_mul K.toGrp (family X T).hom c (family X T').hom (Over.w F) _ _).trans ?_
  have h₁ : (x ≫ (Over.pullback c).map (fst _ _ ≫ R.a.hom)) ≫ tc.hom =
      r ≫ (Over.pullback c).map R.a.hom ≫ tc.hom := by
    rw [Functor.map_comp, ← Category.assoc x, hr, Category.assoc]
  have h₂ : (x ≫ (Over.pullback c).map (snd _ _ ≫ S.a.hom)) ≫ tc.hom =
      s ≫ (Over.pullback c).map S.a.hom ≫ tc.hom := by
    rw [Functor.map_comp, ← Category.assoc x, hs, Category.assoc]
  exact congrArg₂ (fun u v =>
    (show U ⟶ ((baseChange (family X T').hom).obj K.toGrp).X from u) *
      (show U ⟶ ((baseChange (family X T').hom).obj K.toGrp).X from v)) h₁ h₂

end Langlands.Ngo.Hitchin.KernelProduct
