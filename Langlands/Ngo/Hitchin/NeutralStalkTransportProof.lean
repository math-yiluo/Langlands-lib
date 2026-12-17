import Langlands.Ngo.Hitchin.NeutralStalkTransport
import Langlands.Ngo.Hitchin.PicardComponentsIsoProof

/-! # Neutral stalks after a cartesian change of the curve family -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u v

namespace Langlands.Ngo.Hitchin

/-- The two test curves are pullbacks of the original family along the same point.
Transport the group along their comparison, then compose the resulting bijection
of components with the geometric equivalence in `Realizes`. -/
theorem neutralStalkTransport : NeutralStalkTransportStatement.{u,v} := by
  intro B₀ B X₀ D C₀ J₀ c X Y C J a f b hb i
  have compare : ∀ (K : Type u) [Field K] (z : Spec (CommRingCat.of K) ⟶ Y.left),
      Nonempty (componentsAt X J a z ≃ componentsAt X₀ J₀ c (z ≫ f)) := by
    intro K _ z
    let t := Over.mk z
    let t₀ := Over.mk (z ≫ f)
    let r := (testCurveMap X a t).left
    let r₀ := (testCurveMap X₀ c t₀).left
    have sq : IsPullback (r ≫ b) (testCurve X Y t).hom (projection X₀ D) (z ≫ f) :=
      (family_isPullback X (testProjection Y t)).paste_horiz hb
    have sq₀ : IsPullback r₀ (testCurve X₀ D t₀).hom (projection X₀ D) (z ≫ f) :=
      family_isPullback X₀ (testProjection D t₀)
    let e : testCurve X Y t ≅ testCurve X₀ D t₀ :=
      Over.isoMk (sq.isoIsPullback _ _ sq₀) (sq.isoIsPullback_hom_snd _ _ sq₀)
    have he : e.hom.left ≫ r₀ = r ≫ b := sq.isoIsPullback_hom_fst _ _ sq₀
    let g : (centralizer X J a).toGrp ≅ (baseChange b).obj (centralizer X₀ J₀ c).toGrp :=
      { hom := CommGroupScheme.groupHom i.hom
        inv := CommGroupScheme.groupHom i.inv
        hom_inv_id := congrArg Additive.toMul i.hom_inv_id
        inv_hom_id := congrArg Additive.toMul i.inv_hom_id }
    -- Both iterated pullbacks of the original centralizer agree over `r ≫ b`.
    let j : (baseChange e.hom.left).obj (testCentralizer X₀ J₀ c t₀).toGrp ≅
        (testCentralizer X J a t).toGrp :=
      (baseChange e.hom.left).mapIso (FppfTorsor.groupComparison J₀.toGrp
        (testCurveMap X₀ c t₀)).symm ≪≫
      Descent.pullbackComparison r₀ e.hom.left (r ≫ b) he (centralizer X₀ J₀ c).toGrp ≪≫
      (Descent.pullbackComparison b r (r ≫ b) rfl (centralizer X₀ J₀ c).toGrp).symm ≪≫
      (baseChange r).mapIso g.symm ≪≫ FppfTorsor.groupComparison J.toGrp (testCurveMap X a t)
    obtain ⟨d, _⟩ := picardComponentsIso K _ _ e (testCentralizer X J a t)
      (testCentralizer X₀ J₀ c t₀) j
    exact ⟨d.symm⟩
  refine ⟨compare, ?_⟩
  intro _ h G _ M _ ρ p q hq K _ _ z
  obtain ⟨φ, _⟩ := hq
  obtain ⟨d⟩ := compare K z
  let x : Geometric Y.left := { K := K, s := z }
  have := h x
  exact ⟨(φ x).toEquiv.trans d⟩

end Langlands.Ngo.Hitchin
