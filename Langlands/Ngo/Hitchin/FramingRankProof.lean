import Langlands.Ngo.Hitchin.FramingRank
import Langlands.Ngo.Hitchin.PicardAffineRankProof
import Langlands.GroupScheme.RelativeIdentityComponentFiberComparison
import Langlands.GroupScheme.RelativeIdentityComponent.GeometricallyConnected
import Langlands.AbelianScheme.ChevalleyRanksWellDefinedProof

/-! # A dimension shift for affine morphisms of smooth groups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 800000

namespace FramingRank

variable {k : Type u} [Field k] {A B F P : GroupScheme (Spec (.of k))}

private theorem neutralMap {i : A ⟶ F} (hi : IsRelativeIdentityComponent F i)
    {j : B ⟶ P} (hj : IsRelativeIdentityComponent P j) (f : F ⟶ P)
    {r : ℕ} (hf : IsAffineHom f.hom.hom.left) (hr : SmoothOfRelativeDimension r f.hom.hom.left) :
    ∃ g : A ⟶ B, g ≫ j = i ≫ f ∧ IsAffineHom g.hom.hom.left ∧
      SmoothOfRelativeDimension r g.hom.hom.left := by
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedImmersion_of_field
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  have : ConnectedSpace A.X.left := RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent hi
  let g := IdentityComponent.liftHom j (i ≫ f) (by
    rw [RelativeIdentityComponent.range_eq_connectedComponent hj]
    exact IdentityComponent.range_subset_identitySet P (i ≫ f).hom.hom η[A.X] (IsMonHom.one_hom _))
  have e : g ≫ j = i ≫ f := IdentityComponent.liftHom_fac _ _ _
  have h : IsPullback (𝟙 A.X.left) g.hom.hom.left (i.hom.hom.left ≫ f.hom.hom.left)
      j.hom.hom.left := IsPullback.of_horiz_isIso_mono ⟨by
    rw [Category.id_comp]
    exact congrArg (fun x => x.hom.hom.left) e.symm⟩
  have h₁ : SmoothOfRelativeDimension r (i.hom.hom.left ≫ f.hom.hom.left) := by
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + r) (i.hom.hom.left ≫ f.hom.hom.left))
  exact ⟨g, e, MorphismProperty.of_isPullback h inferInstance,
    MorphismProperty.of_isPullback h h₁⟩

private theorem compositeKernel (g : A ⟶ B) (q : B ⟶ P) {r d : ℕ}
    (hg : IsAffineHom g.hom.hom.left) (hr : SmoothOfRelativeDimension r g.hom.hom.left)
    (hq : IsAffineHom (kernel q).X.hom) (hd : SmoothOfRelativeDimension d (kernel q).X.hom) :
    IsAffineHom (kernel (g ≫ q)).X.hom ∧
    SmoothOfRelativeDimension (r + d) (kernel (g ≫ q)).X.hom := by
  have t := kernel_isPullback_scheme q
  have s : IsPullback (kernelι (g ≫ q)).hom.hom.left (kernel (g ≫ q)).X.hom
      (g.hom.hom.left ≫ q.hom.hom.left) η[P.X].left := kernel_isPullback_scheme (g ≫ q)
  let p := t.lift ((kernelι (g ≫ q)).hom.hom.left ≫ g.hom.hom.left)
    (kernel (g ≫ q)).X.hom (by rw [Category.assoc, s.w])
  have h : IsPullback (kernelι (g ≫ q)).hom.hom.left p g.hom.hom.left
      (kernelι q).hom.hom.left := IsPullback.of_bot' s t
  have : IsAffineHom p := MorphismProperty.of_isPullback h hg
  have : SmoothOfRelativeDimension r p := MorphismProperty.of_isPullback h hr
  have e : p ≫ (kernel q).X.hom = (kernel (g ≫ q)).X.hom := t.lift_snd _ _ _
  rw [← e]
  exact ⟨inferInstance, inferInstance⟩

end FramingRank

theorem framingRank : FramingRankStatement.{u} := by
  intro k _ _ F P hF hP f r hf hr b s a d h₁ h₂
  obtain ⟨A, i, hi, -, -⟩ := exists_commutative_identityComponent F hF
  obtain ⟨B, j, hj, -, -⟩ := exists_commutative_identityComponent P hP
  obtain ⟨hA, hdimA⟩ := GeometricChevalley.on_component (i := i) hi hF h₁
  obtain ⟨⟨D, q, hq, -, hd⟩, hdimB⟩ := GeometricChevalley.on_component (i := j) hj hP h₂
  obtain ⟨g, -, hg, hr'⟩ := FramingRank.neutralMap hi hj f hf hr
  have : ConnectedSpace A.X.left :=
    RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent hi
  have hdim : SmoothOfRelativeDimension (r + (d + a)) A.X.hom := by
    rw [← Over.w g.hom.hom]
    infer_instance
  have e : s + b = r + (d + a) := RelativeRoot.relativeDimension_eq _ hdimA hdim
  have h₀ : HasChevalleyRanks A b s := by
    obtain ⟨C, p, hp, hb, hs⟩ := hA
    exact ⟨A, 𝟙 A, RelativeIdentityComponent.isRelativeIdentityComponent_id hi,
      C, p, hb, hp.2.1, hs, hp.2.2.2⟩
  obtain ⟨haff, hsm⟩ := FramingRank.compositeKernel g (CommGroupScheme.groupHom q) hg hr'
    hq.2.2.2.1 hd
  have es : s = r + d := PicardKernelComparison.affineRank_eq_of_affineKernel
    (g ≫ CommGroupScheme.groupHom q)
    ⟨D.toGrp, 𝟙 _, isRelativeIdentityComponent_id_of_geometricallyConnected D.toGrp, D.proper⟩
    haff hsm h₀
  exact ⟨by omega, es⟩

end Langlands.Ngo.Hitchin
