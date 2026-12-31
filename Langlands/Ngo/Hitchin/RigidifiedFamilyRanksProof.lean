import Langlands.Ngo.Hitchin.RigidifiedFamilyRanks
import Langlands.Ngo.Hitchin.RigidifiedParameterChangeProof
import Langlands.Ngo.Hitchin.KostantFramedPicard
import Langlands.Ngo.Hitchin.PicardFamilyRanksProof

/-! # Forgetting the framing on the actual fibres of the family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

private theorem associateMark {B : Scheme.{u}} (X : Over B) {U : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) (c : Parameter X C U)
    {Z : Scheme.{u}} (b : Z ⟶ B) (f : Z ⟶ U.left) (h : f ≫ U.hom = b)
    (x : Over.mk b ⟶ X) (y : (Over.map U.hom).obj (Over.mk f) ⟶ X) (he : x.left = y.left)
    (G : CommGroupScheme Z)
    (E : ∃ R : RigidifiedRepresentation X J
      ((Over.pullback X.hom).map (Over.homMk f h : Over.mk b ⟶ U) ≫ c) x, R.group = G) :
    ∃ R : RigidifiedRepresentation X J (testParameter X c (Over.mk f)) y, R.group = G := by
  subst b
  have e : x = y := by ext1; exact he
  subst x
  exact E

theorem rigidifiedFamilyRanks : RigidifiedFamilyRanksStatement.{u} := by
  intro k _ X U S C J _ _ c p x E d r hd Δ hinv h
  have models (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ S.left) :
      let T := Over.mk (z ≫ p.left)
      let a := testParameter X c T
      let y := restrictedMark p x z
      ∃ R : RigidifiedRepresentation X J a y,
        R.group = (CommGroupScheme.baseChange z).obj E.group ∧
          ∀ P : UnframedPicardRepresentation (testCurve X U T) (testCentralizer X J c T),
            HasFramingProjection X J a y P R := by
    have hr := rigidifiedParameterChange X J _ x E (Over.mk z)
    unfold testParameter at hr
    rw [← Category.assoc, ← Functor.map_comp] at hr
    obtain ⟨R, hR⟩ := associateMark X J c (z ≫ S.hom) (z ≫ p.left)
      (by rw [Category.assoc, Over.w]) (testProjection S (Over.mk z) ≫ x)
      (restrictedMark p x z) rfl ((CommGroupScheme.baseChange z).obj E.group) hr
    exact ⟨R, hR, fun P => framingProjection_of_sections (h Ω z).2.1 P R⟩
  refine ⟨models, picardFamilyRanks X J c p.left Δ hinv (fun Ω _ _ z => (h Ω z).1)
    E.group d r hd ?_⟩
  intro Ω _ _ z
  obtain ⟨P, -, -⟩ := (h Ω z).1
  obtain ⟨R, hR, hproj⟩ := models Ω z
  obtain ⟨f, -, hf, ⟨n, hn⟩, q, hq⟩ := hproj P
  have hk : SmoothOfRelativeDimension n (kernel f).X.hom :=
    MorphismProperty.of_isPullback (kernel_isPullback_scheme f) hn
  let G := markedGroup X J (testParameter X c (Over.mk (z ≫ p.left))) (restrictedMark p x z)
  have hm : SmoothOfRelativeDimension n G.X.hom := by
    rw [← Over.w q.hom.hom]
    simpa only [zero_add] using (inferInstance :
      SmoothOfRelativeDimension (0 + n) (q.hom.hom.left ≫ (kernel f).X.hom))
  have : Nonempty G.X.left := ⟨η[G.X].left (IsLocalRing.closedPoint Ω)⟩
  have hnr : n = r := RelativeRoot.relativeDimension_eq _ hm (h Ω z).2.2
  subst n
  dsimp only
  rw [← hR]
  exact ⟨P, f, hf, hn⟩

end Langlands.Ngo.Hitchin
