import Langlands.Ngo.Local.CameralBoundary
import Langlands.Ngo.Local.CentralReductionProof
import Langlands.Ngo.Local.WeilCentreProof

/-! # Computing the boundary using only constant central sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj CategoryTheory.Obj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Multiplicative

universe u v t r w

/-- Constant central characters meet every reduction component when the centre
map surjects on components at the closed parameter. -/
theorem constantCentreReduction {K R : Type v} [Field K] [IsAlgClosed K] [CommRing R] [Algebra R K]
    (D : BasedDatum.{u,v,v}) {C : Scheme.{v}} (p : C ⟶ Spec (CommRingCat.of K))
    (a : Spec (CommRingCat.of R) ⟶ C) (b : Spec (CommRingCat.of K) ⟶ C)
    (ha : Spec.algebraMap R K ≫ a = b) (hb : b ≫ p = 𝟙 _)
    {J : GroupScheme C} [Smooth ((baseChange a).obj J).X.hom]
    [IsAffineHom ((baseChange a).obj J).X.hom]
    (z : (baseChange p).obj (Diagonalizable.groupScheme (CommRingCat.of K) (D.X ⧸ Q D)).toGrp ⟶ J)
    (hz : Function.Surjective ((baseChange b).map z).hom.hom.left.continuous.connectedComponentsMap) :
    Function.Surjective (reductionComponent K ((baseChange a).obj J) ∘
      (constantSection p a z ∘ centrePoint K (D.X ⧸ Q D))) := by
  let _ : AddGroup.FG (D.X ⧸ Q D) := Module.Finite.iff_addGroup_fg.mp inferInstance
  let _ : LocallyOfFiniteType
      (Diagonalizable.groupScheme (CommRingCat.of K) (D.X ⧸ Q D)).toGrp.X.hom :=
    Diagonalizable.locallyOfFiniteType _ _
  exact (centralReduction p a b ha hb z hz).comp (centrePoint K (D.X ⧸ Q D)).surjective

private theorem constant_generic {K : Type v} [Field K] (D : BasedDatum.{u,v,v})
    {C : Type v} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (χ : Multiplicative (D.X ⧸ Q D) →* Kˣ) :
    let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
    let F := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)
    let i : O ⟶ F := CommAlgCat.ofHom (Algebra.ofId (PowerSeries K) (LaurentSeries K))
    FixedWeil.map ρ (characterAction D.datum) i (weilCentre D ρ O
      ((Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom).comp χ)) =
      weilCentre D ρ F ((Units.map (algebraMap K (LaurentSeries K)).toMonoidHom).comp χ) := by
  intro O F i
  rw [weilCentre_natural]
  apply congrArg (weilCentre D ρ F)
  apply MonoidHom.ext
  intro m
  apply Units.ext
  change algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (χ m).val) =
    algebraMap K (LaurentSeries K) (χ m).val
  exact (PowerSeries.coe_C _).trans (LaurentSeries.algebraMap_apply K _).symm

theorem cameralBoundary : CameralBoundaryStatement.{u,v,t,r,w} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π C _ _ ρ y b
  let _ := discResidue K
  intro s hb hformula τ O F res M f hf G _ _ A S red l sec hsec hl P₀ _ δ e hδ m
  obtain ⟨j, hj, _⟩ := hformula.2
  obtain ⟨_, _, _, hcentral, _⟩ := hj.2 f (fun d ζ i hζ hi x => hf x d ζ i hζ hi)
  let const := Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom
  let sp := Units.map (PowerSeries.constantCoeff : PowerSeries K →+* K).toMonoidHom
  have heval (χ) : e (δ (red (sec χ))) = f (res (weilCentre D ρ O (const.comp χ))) := by
    rw [hδ, hl]
    exact congrArg f (constant_generic D ρ χ).symm
  have himage : (ofAdd m ∈ δ.range.map e.toMonoidHom ↔
      ∃ χ, f (res (weilCentre D ρ O χ)) = ofAdd m) := by
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      obtain ⟨χ, rfl⟩ := hsec t
      exact ⟨const.comp χ, (heval χ).symm.trans ht⟩
    · rintro ⟨χ, hχ⟩
      have hsp : sp.comp (const.comp (sp.comp χ)) = sp.comp χ :=
        MonoidHom.ext fun x => Units.ext (PowerSeries.constantCoeff_C ((sp.comp χ) x).val)
      refine ⟨_, ⟨red (sec (sp.comp χ)), rfl⟩, (heval (sp.comp χ)).trans ?_⟩
      apply Eq.trans _ hχ
      rw [hcentral, hcentral]
      exact congrArg (fun ψ => centreToCoinvariants D π j
        (diagonalComponentProjection K _ ψ)) hsp
  refine ⟨himage, Iff.trans ?_ himage⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, ⟨red x, rfl⟩, (hδ x).trans hx⟩
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    obtain ⟨χ, rfl⟩ := hsec t
    exact ⟨sec χ, (hδ (sec χ)).symm.trans ht⟩

end Langlands.Ngo.Local
