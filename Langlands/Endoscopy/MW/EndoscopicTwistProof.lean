import Langlands.Endoscopy.MW.EndoscopicTwist
import Langlands.Endoscopy.MW.EndoscopicFixedProof
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Descent of the inner action of a fixed endoscopic class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison
universe u

namespace EndoscopicSpace

private theorem inner_points {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} (g : rationalPoints H) :
    rationalPoints.mapEquiv (H.innerIso g) = MulAut.conj g := by
  apply MulEquiv.ext
  intro y
  change rationalPoints.map (H.innerIso g).hom y = _
  rw [rationalPoints_map_innerIso]
  rfl

private theorem inner_eq {k : Type u} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    {g h : rationalPoints H} (he : MulAut.conj g = MulAut.conj h) :
    H.innerIso g = H.innerIso h := by
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ H.X.hom
  apply Iso.ext
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  change rationalPoints.mapEquiv (H.innerIso g) y = rationalPoints.mapEquiv (H.innerIso h) y
  rw [inner_points, inner_points, he]

variable {F k : Type u} [Field F] [Field k] [Algebra F k] [IsGalois F k]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

private theorem fixed_inner {B Y : Scheme.{u}} (b : Y ⟶ B) (a : Y ⟶ Y)
    (ha : a ≫ b = b) (J : GroupScheme B) (g g' : Over.mk (𝟙 Y) ⟶ ((baseChange b).obj J).X)
    (he : g' = baseChangeBasePoint a ((baseChange b).obj J) g ≫
      (descentBaseChangeIso b a ha J).hom.hom.hom)
    (h : ((baseChange b).obj J).innerIso g' =
      ((baseChange b).obj J).innerIso g) :
    (baseChange a).map (((baseChange b).obj J).innerIso g).hom ≫
        (descentBaseChangeIso b a ha J).hom =
      (descentBaseChangeIso b a ha J).hom ≫ (((baseChange b).obj J).innerIso g).hom := by
  rw [descentBasePoint_innerIso, descentBasePoint, ← he, h]

local notation "bc" => baseChange (algebraBaseMap F k)

private theorem descend_aut (f : (bc).obj H ≅ (bc).obj H)
    (hf : ∀ σ : k ≃ₐ[F] k,
      (baseChange (galoisBaseMap F k σ)).map f.hom ≫
          (descentBaseChangeIso (algebraBaseMap F k) (galoisBaseMap F k σ)
            (galoisBaseMap_over F k σ) H).hom =
        (descentBaseChangeIso (algebraBaseMap F k) (galoisBaseMap F k σ)
          (galoisBaseMap_over F k σ) H).hom ≫ f.hom) :
    ∃! β : H ≅ H, (bc).mapIso β = f := by
  refine ⟨Descent.GaloisHom.iso f.hom hf, ?_, ?_⟩
  · apply Iso.ext
    exact Descent.GaloisHom.baseChange_iso_hom f.hom hf
  · intro β hβ
    apply Iso.ext
    exact Descent.GaloisHom.unique f.hom hf β.hom (congrArg Iso.hom hβ)

private theorem descend_inner (g : SpaceGroup k H)
    (hg : ∀ σ, (baseChanged F k H).innerIso (rationalConjugate F k H σ g) =
      (baseChanged F k H).innerIso g) :
    ∃! β : H ≅ H, (baseChange (baseMap F k)).mapIso β = (baseChanged F k H).innerIso g := by
  refine descend_aut (F := F) (k := k) (H := H) (((bc).obj H).innerIso g) ?_
  intro σ
  exact fixed_inner (algebraBaseMap F k) (galoisBaseMap F k σ) (galoisBaseMap_over F k σ)
    H g (rationalConjugate F k H σ g) (rationalConjugate_eq_baseChange_descent F k (G := H) σ g)
    (hg σ)

omit [IsGalois F k] in
private theorem extend_inj : Function.Injective (rationalExtend F k H) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  intro x y he
  apply (rationalCoeffEquiv F H).injective
  apply GaloisPoint.extend_injective F k H
  rw [← baseChangeCoeffEquiv_rationalExtend, ← baseChangeCoeffEquiv_rationalExtend, he]

variable [IsAlgClosed k] [Smooth (baseChanged F k H).X.hom]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F k G)} {α : G ≅ G} {S : EndoscopicSpace p α H}
  {ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H)}

private theorem at_fixed (hs : S.IsInduced ξ) (x : S.Fixed) : ∃! β, S.AtPoint x β := by
  obtain ⟨⟨g, e⟩, hge⟩ := Quot.exists_rep x.val
  change S.pair g e = x.val at hge
  have had := hs.2.2.2.2.1
  have hx : S.space.ad x.val = MulAut.conj g := hge ▸ had g e
  have hrep (h a) (ha : S.pair h a = x.val) :
      (baseChanged F k H).innerIso h = (baseChanged F k H).innerIso g := by
    apply inner_eq
    rw [← had h a, ha, hx]
  obtain ⟨β, hβ, hu⟩ := descend_inner g (fun σ => hrep _ (S.galois σ e) (by
    rw [← hs.2.2.2.2.2.1 σ g e, hge, x.property σ]))
  have ht : spaceTwist k β = S.space.ad x.val := by
    rw [spaceTwist, hβ, inner_points, hx]
  refine ⟨β, ⟨fun h a ha => hβ.trans (hrep h a ha).symm, ht, ?_, ?_⟩,
    fun b hb => hu b (hb.1 g e hge)⟩
  · intro σ h
    exact (hs.2.2.2.2.2.2.1 σ h x.val).1.trans
      (congrArg (S.space.left _) (x.property σ))
  · intro T hT
    apply MulEquiv.ext
    intro h
    apply extend_inj (k := k)
    rw [(hT x h).2.2.1, ← ht]
    exact (rationalExtend_map F k β.hom h).symm

end EndoscopicSpace

theorem endoscopicTwist : EndoscopicTwistStatement.{u} := by
  intro F k _ _ _ _ _ G H _ _ _ p α S ξ hs x
  exact ⟨EndoscopicSpace.restricts hs ⟨x⟩, EndoscopicSpace.at_fixed hs x⟩

end Langlands.Endoscopy.MW
