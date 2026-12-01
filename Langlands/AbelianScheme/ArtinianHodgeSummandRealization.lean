import Langlands.AbelianScheme.ArtinianHodgeSummandRealizationStatement
import Langlands.AbelianScheme.ArtinianHodgeClosedForms
import Langlands.AbelianScheme.ArtinianHodgeMorphismLifting
import Langlands.AbelianScheme.AbelianArtinianLiftingReduction
import Langlands.AbelianScheme.PointedAbelianArtinianLifting
import Langlands.AbelianScheme.GroupSchemeSubalgebraDescentProof
import Langlands.AlgebraicGeometry.AffineCechDeRhamRegluedForms
import Langlands.AlgebraicGeometry.AffineCechDeRhamReducedComposition

/-! # Realization of a lifted Hodge summand using a compatible differential frame -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.Scheme
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

namespace Langlands.AbelianScheme

private def transportLaw {S X : Scheme.{u}} {p : X ⟶ S} (B : AbelianScheme S)
    (e : B.X.left ≅ X) (he : e.hom ≫ p = B.X.hom) [Smooth p] [IsProper p] : AbelianScheme S := by
  let F : B.X ≅ Over.mk p := Over.isoMk e he
  let : GrpObj (Over.mk p) := GrpObj.ofIso F
  have : IsMonHom F.hom := isMonHom_ofIso F
  have hc : IsCommMonObj (Over.mk p) := GroupScheme.isCommMonObj_of_iso F
  have hgc : GeometricallyConnected p := by
    apply (MorphismProperty.cancel_left_of_respectsIso (@GeometricallyConnected) e.hom p).mp
    rw [he]
    infer_instance
  exact {
    X := Over.mk p
    comm := hc
    smooth := by change Smooth p; infer_instance
    proper := by change IsProper p; infer_instance
    geometricallyConnected := hgc }

private lemma transportLaw_unit {S X : Scheme.{u}} {p : X ⟶ S} (B : AbelianScheme S)
    (e : B.X.left ≅ X) (he : e.hom ≫ p = B.X.hom) [Smooth p] [IsProper p] :
    η[(transportLaw B e he).X].left = η[B.X].left ≫ e.hom := rfl

private lemma abelian_appTop_surjective {R : Type u} [CommRing R]
    (A : AbelianScheme (Spec (CommRingCat.of R))) : Function.Surjective A.X.hom.appTop.hom := by
  have : IsIso A.X.hom.appTop :=
    Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ _ inferInstance
      inferInstance inferInstance ⊤
  exact (ConcreteCategory.bijective_of_isIso A.X.hom.appTop).2

private lemma reduced_pullback_identity {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f]
    (U : Scheme.AffineOpenCover.{u} X) [Finite U.I₀] (I : Ideal R) (hI : I * I = ⊥)
    (m : quotientReduction f I ⟶ quotientReduction f I)
    (hm : m ≫ pullback.snd f (quotientBaseMap I) = pullback.snd f (quotientBaseMap I))
    (h : m = 𝟙 _)
    (e : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤
      (m ≫ quotientReductionMap f I) ⁻¹ᵁ coverOpens U i) :
    reducedSchemePullbackH1 (U := U) (V := U) I hI m hm id e = LinearMap.id := by
  subst m
  exact reducedSchemePullbackH1_id I hI id rfl e

/-- A compatible closed frame on each abelian scheme suffices for the marked
realization proposition. -/
theorem artinianHodgeSummandRealization_of_closedFrame
    (hFrame : ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra ℚ R]
      (A : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} A.X.left),
      ∃ (κ : Type u) (hκ : Fintype κ),
        letI := hκ
        ∃ E : SheafOfModules.free (R := A.X.left.ringCatSheaf) κ ≅ relativeDifferentials A.X.hom,
          ∀ (σ : Fin 1 → U.I₀) (k : κ),
            RelativeForms.dOne R (tupleSections A.X.hom U σ)
              (tupleBasisOfFrame A.X.hom U E σ k) = 0) :
    ArtinianHodgeSummandRealizationStatement.{u} := by
  classical
  intro R _ _ _ _ I hI hAnn A U _ M _ _ _ hFree hM
  let := hFree
  obtain ⟨κ, hκ, hE⟩ := hFrame R A U
  let := hκ
  obtain ⟨E, hclosed⟩ := hE
  let C := closedFormBasisOfFrame A.X.hom U E hclosed
  have hframe (k : κ) (σ : Fin 1 → U.I₀) :
      (C.forms k).val σ = hodgeOneBasis A.X.hom E _ (isAffineOpen_inter A.X.hom U σ) k := rfl
  obtain ⟨G⟩ := nonempty_hodgeSummandCocycles I C.forms M hI
    (C.span_hodgeF1 (abelian_appTop_surjective A)) hM
  let p := G.regluedMap E hI
  let t := quotientBaseMap I
  let e₀ := G.regluedMarking E hI
  let A₀ := (baseChange t).obj A
  have : IsProper (pullback.snd A.X.hom t) := inferInstance
  let : Smooth p := G.smooth_regluedMap E hI
  let : IsProper p := G.proper_regluedMap E hI
  have he₀ : e₀.hom ≫ pullback.snd p t = A₀.X.hom := G.regluedMarking_over E hI
  have hneq : I ≠ ⊤ := by
    intro h
    rw [h, Ideal.mul_top] at hI
    exact top_ne_bot hI
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hneq
  let : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hn : IsNilpotent (RingHom.ker (Ideal.Quotient.mk I)) := by
    refine ⟨2, ?_⟩
    rw [Ideal.mk_ker, pow_two, hI]
    rfl
  obtain ⟨s, hs, hs₀⟩ := Langlands.AlgebraicGeometry.exists_section_lift
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective hn p
    (η[A₀.X].left ≫ e₀.hom) (by rw [Category.assoc, he₀]; exact Over.w η[A₀.X])
  have hann : IsLocalRing.maximalIdeal R * RingHom.ker (Ideal.Quotient.mk I) = ⊥ := by
    rw [Ideal.mk_ker]
    exact hAnn
  obtain ⟨B', e', he', hs'⟩ := pointedAbelianArtinianLifting R (R ⧸ I) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hann _ p s hs inferInstance inferInstance
    ⟨A₀, e₀, he₀, (Category.assoc η[A₀.X].left e₀.hom (pullback.fst p t)).symm.trans hs₀.symm⟩
  let B := transportLaw B' e' he'
  let B₀ := (baseChange t).obj B
  have hunitB : η[B.X].left = s := (transportLaw_unit B' e' he').trans hs'
  have he₀' : e₀.inv ≫ A₀.X.hom = B₀.X.hom := by rw [← he₀, Iso.inv_hom_id_assoc]; rfl
  have hpt : η[A₀.X].left ≫ e₀.hom = η[B₀.X].left := by
    apply pullback.hom_ext (f := p) (g := t)
    · change (η[A₀.X].left ≫ e₀.hom) ≫ pullback.fst p t =
        η[B₀.X].left ≫ pullback.fst p t
      have he := GroupScheme.identitySection_baseChange_fst t B.toGrp
      change η[B₀.X].left ≫ pullback.fst p t = t ≫ η[B.X].left at he
      exact hs₀.symm.trans ((congrArg (fun a => t ≫ a) hunitB).symm.trans he.symm)
    · rw [Category.assoc, he₀]
      exact (Over.w η[A₀.X]).trans (Over.w η[B₀.X]).symm
  let E₀ : B₀.X ≅ A₀.X := Over.isoMk e₀.symm he₀'
  let e : B₀ ≅ A₀ := isoOfPointedIso E₀ (by
    apply Over.OverMorphism.ext
    change η[B₀.X].left ≫ e₀.inv = η[A₀.X].left
    rw [← hpt, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  let V : Scheme.AffineOpenCover.{u} B.X.left := G.regluedCover E hI
  let β : V.I₀ ≃ U.I₀ := Equiv.refl _
  have hmatch (j : V.I₀) : quotientReductionMap B.X.hom I ⁻¹ᵁ coverOpens V j =
      (e₀.inv ≫ quotientReductionMap A.X.hom I) ⁻¹ᵁ coverOpens U (β j) := by
    have h := congrArg (fun W : (quotientReduction A.X.hom I).Opens => e₀.inv ⁻¹ᵁ W)
      (G.regluedMarking_matches_charts E hI (β j))
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp] at h
    exact h.symm
  let m := hom e.hom ≫ quotientReductionMap A.X.hom I
  have hm : m ≫ A.X.hom = quotientReductionMap B.X.hom I ≫ B.X.hom :=
    reducedHomToThickTarget_over B A I e.hom
  have hβ (j : V.I₀) : quotientReductionMap B.X.hom I ⁻¹ᵁ coverOpens V j ≤
      m ⁻¹ᵁ coverOpens U (β j) := (hmatch j).le
  let P := reductionPullbackH1 (g := A.X.hom) (U := V) (V := U) B.X.hom I hI m hm β hβ
  let Q := reducedSchemePullbackH1 (f := A.X.hom) (g := p) (U := U) (V := V)
    I hI e₀.hom he₀ (G.regluedIndex E hI)
    (fun i => (G.regluedMarking_matches_charts E hI i).le)
  have hP : Function.Bijective P :=
    reducedSchemePullbackH1_bijective (f := p) (g := A.X.hom) (U := V) (V := U)
      I hI e₀.symm he₀' β hmatch
  have hQ : (hodgeF1 B.X.hom V).map Q = M := by
    have h : Q = (G.regluedLocalPullbacks E hI).pullbackH1 hI :=
      G.regluedMarking_pullbackH1 E hI
    rw [h]
    exact G.map_hodgeF1_reglued E hI hframe (abelian_appTop_surjective B)
  have hcomp : Q.comp P = LinearMap.id := by
    rw [show Q.comp P = _ from
      (reducedSchemePullbackH1_comp (f := A.X.hom) (g := p) (h := A.X.hom)
        (U := U) (V := V) (W := U) I hI e₀.hom e₀.inv he₀ he₀'
        (G.regluedIndex E hI) β (fun i => (G.regluedMarking_matches_charts E hI i).le)
        (fun j => (hmatch j).le)).symm]
    exact reduced_pullback_identity A.X.hom U I hI _ _ e₀.hom_inv_id _
  refine ⟨B, e, V, inferInstance, β, hβ, hm, fun j => (hmatch j).ge, hP, ?_⟩
  change (hodgeF1 B.X.hom V).comap P = M
  apply Eq.trans _ hQ
  ext x
  change P x ∈ hodgeF1 B.X.hom V ↔ x ∈ (hodgeF1 B.X.hom V).map Q
  constructor
  · intro hx
    exact ⟨P x, hx, LinearMap.congr_fun hcomp x⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hP.2 y
    rw [show Q (P z) = z from LinearMap.congr_fun hcomp z]
    exact hy

/-- Realization of the lifted Hodge summand on a marked abelian scheme
over the given Artinian base. -/
theorem artinianHodgeSummandRealization : ArtinianHodgeSummandRealizationStatement.{u} := by
  apply artinianHodgeSummandRealization_of_closedFrame
  intro R _ _ _ A U
  exact exists_hodgeFrame_closed A U

end Langlands.AbelianScheme
