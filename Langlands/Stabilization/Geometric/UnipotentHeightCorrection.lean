import Langlands.Global.AdelicLogSection
import Langlands.Global.AdelicPositiveTorusCompatibility
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Reductive.WeilChartWeilIso
import Langlands.Stabilization.Geometric.UnipotentOrbitalFiniteness

/-! # Central corrections from the positive split component -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}

namespace ComponentLocalization

variable {v : Place F} {C : Component F} {D : Component (AtPlace F v)}

/-- Convert a localized component to the coefficient model of its global group. -/
def placeEquiv (l : ComponentLocalization C D) : D.points ≃* PlaceGroupPoints F C.G v := by
  apply MulEquiv.ofBijective l.toPlacePoints
  have h := WeilChart.affinePointMap_bijective C.G
    (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom) (AtPlace.equiv F v).bijective
  refine h.comp ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).bijective.comp ?_)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨rationalPoints.map l.iso.hom, ?_, ?_⟩
  · intro x
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      l.iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  · intro x
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      l.iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

end ComponentLocalization

section Adelic

variable (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left]

private theorem log_product (S : Finset (Place F)) (x : AdelicGroupPoints F M)
    (hx : ∀ v ∉ S, atPlace F M v x = 1) :
    (∏ v ∈ S, characterLogHom F M (ofPlace F M v (atPlace F M v x))) =
      characterLogHom F M x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have he : x = 1 := ext_atPlace F M fun v => by rw [hx v (by simp), map_one]
    rw [he, map_one, Finset.prod_empty]
  | @insert v S hv ih =>
    let y := ofPlace F M v (atPlace F M v x)
    have away (w : Place F) (hw : w ≠ v) : atPlace F M w (y⁻¹ * x) = atPlace F M w x := by
      rw [map_mul, map_inv, atPlace_ofPlace_of_ne F M v w hw, inv_one, one_mul]
    have hs : ∀ w ∉ S, atPlace F M w (y⁻¹ * x) = 1 := by
      intro w hw
      by_cases he : w = v
      · subst w
        rw [map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel]
      · rw [away w he, hx w (by simp [he, hw])]
    have he := ih _ hs
    have hprod : (∏ w ∈ S, characterLogHom F M (ofPlace F M w (atPlace F M w x))) =
        characterLogHom F M (y⁻¹ * x) := by
      rw [← he]
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [away w (by rintro rfl; contradiction)]
    rw [Finset.prod_insert hv, hprod, ← map_mul, mul_inv_cancel_left]

private theorem exists_central_adele (hM : IsConnectedReductive M)
    (a : Multiplicative (RealCharacterDual F M)) :
    ∃ x : AdelicGroupPoints F M, characterLogHom F M x = a ∧
      (∀ v : FinitePlace F, atPlace F M (.inr v) x = 1) ∧
      ∀ v, atPlace F M v x ∈ Subgroup.center (PlaceGroupPoints F M v) := by
  have : Smooth M.X.hom := hM.smooth
  obtain ⟨A, i, hs⟩ := exists_isSplitComponent M
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  have := Fintype.ofFinite I
  have := characterRestrictionFiniteIndexStatement F M hM A i hs
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    hM hs
  let z := (PositiveRealTorus.positiveAmbientLogEquiv F M A i hi I e).symm a
  refine ⟨AdelicGroupPoints.map F A.toGrp M i z.val,
    PositiveRealTorus.characterLogHom_logSection F M A i hi I e a, ?_, ?_⟩
  · intro v
    rw [atPlace_map]
    change Langlands.GroupScheme.affinePointsTarget A.toGrp i (placeCompletion F (.inr v))
      (atFinitePlace F A.toGrp v z.val) = 1
    rw [PositiveRealTorus.atFinitePlace_intrinsic F A hs.1.1.1]
    exact map_one (Langlands.GroupScheme.affinePointsTarget A.toGrp i (placeCompletion F (.inr v)))
  · intro v
    rw [atPlace_map]
    exact Subgroup.mem_center_iff.mpr fun g =>
      (commute_of_mem_center (hs.1.isCentral _ (atPlace F A.toGrp v z.val)) g).eq.symm

end Adelic

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G}

namespace GlobalKGroup

/-- Restrict an adelic component to the chosen local models. -/
def restrictComponent (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index) :
    AdelicGroupPoints F (G.component i).G →* G.ComponentPoints V (G.indices V i) :=
  MonoidHom.pi fun v : V =>
    ((G.localization v.val).component i).placeEquiv.symm.toMonoidHom.comp
      (atPlace F (G.component i).G v.val).toMonoidHom

theorem exists_central_height (G : GlobalKGroup F) (i : G.Index)
    (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (a : Multiplicative (RealCharacterDual F (G.component i).G)) :
    ∃ z ∈ Subgroup.center (G.ComponentPoints V (G.indices V i)), G.height V i z = a := by
  let M := (G.component i).G
  let := (G.component i).reductive.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  obtain ⟨x, hx, hf, hc⟩ := exists_central_adele M (G.component i).reductive a
  let z := G.restrictComponent V i x
  have he (v : V) : ((G.localization v.val).component i).toPlacePoints (z v) =
      atPlace F M v.val x := ((G.localization v.val).component i).placeEquiv.apply_symm_apply _
  refine ⟨z, Subgroup.mem_center_iff.mpr ?_, ?_⟩
  · intro y
    funext v
    apply ((G.localization v.val).component i).placeEquiv.injective
    let e := ((G.localization v.val).component i).placeEquiv
    refine (e.map_mul (y v) (z v)).trans (Eq.trans ?_ (e.map_mul (z v) (y v)).symm)
    exact Subgroup.mem_center_iff.mp
      (show ((G.localization v.val).component i).placeEquiv (z v) ∈ Subgroup.center _ by
        change ((G.localization v.val).component i).toPlacePoints (z v) ∈ Subgroup.center _
        rw [he]
        exact hc _) _
  · have hp := log_product M V x (by
      rintro (w|w) hw
      · exact (hw (hV w)).elim
      · exact hf w)
    rw [← hx, ← hp, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun v _ => ?_
    change characterLogHom F M (ofPlace F M v.val
      (((G.localization v.val).component i).toPlacePoints (z v))) = _
    rw [he]

end GlobalKGroup

theorem GlobalCentralTorus.heightCorrection (Z : GlobalCentralTorus G)
    (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) : Z.HeightCorrection V := by
  have core (i : G.Index) (j : G.Indices V) (e : G.indices V i = j) :
      ∀ g : G.ComponentPoints V j, ∃ z ∈ Subgroup.center (G.ComponentPoints V j),
        g * z ∈ (e ▸ Z.componentDomain V i : Subgroup (G.ComponentPoints V j)) := by
    subst j
    intro g
    obtain ⟨z,hz,he⟩ := G.exists_central_height i hV (G.height V i g)⁻¹
    refine ⟨z,hz,?_⟩
    change G.height V i (g * z) ∈ Z.heightImage i
    rw [map_mul, he, mul_inv_cancel]
    exact Subgroup.one_mem _
  intro j
  let h : ∃ i, G.indices V i = j := G.onto V j
  exact core h.choose j h.choose_spec

variable {ζ : Z.Character} {T : GeometricTests ζ V}

theorem DistributionBasis.finite_elliptic_of_representatives (D : DistributionBasis ζ V T)
    (hu : UnipotentOrbitStatement.{u}) (U : G.UnipotentRepresentatives V) :
    D.ΓellUnip.Finite :=
  D.finite_elliptic_unipotent hu U (Z.heightCorrection T.arch)

end Langlands.Stabilization.Geometric
