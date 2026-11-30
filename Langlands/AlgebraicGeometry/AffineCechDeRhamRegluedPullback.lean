import Langlands.AlgebraicGeometry.AffineCechDeRhamRegluing

/-! # Corrected pullback of the marking in affine coordinates -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply)
open Langlands.Scheme
open Langlands.AlgebraicGeometry.TwistedOpenGluing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

private lemma affineOpenEndomorphism_appTop {W : X.Opens} (hW : IsAffineOpen W)
    (a : (sectionAlgebras f).obj (op W) →ₐ[R] (sectionAlgebras f).obj (op W)) :
    (affineOpenEndomorphism hW a).appTop ≫ W.topIso.hom =
      W.topIso.hom ≫ CommRingCat.ofHom a.toRingHom := by
  simp only [affineOpenEndomorphism, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop, IsAffineOpen.isoSpec_inv_appTop, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma appLE_eq_of_morphism_eq {Y Z : Scheme.{u}} {a c : Y ⟶ Z} (hac : a = c)
    (T : Z.Opens) (W : Y.Opens) (ha : W ≤ a ⁻¹ᵁ T) (hc : W ≤ c ⁻¹ᵁ T) :
    a.appLE T W ha = c.appLE T W hc := by
  subst c
  rfl

namespace HodgeSummandCocycles

variable {U : Scheme.AffineOpenCover.{u} X} [Smooth f] [IsSeparated f] [Finite U.I₀]
  {κ : Type u} [Fintype κ] {I : Ideal R} {b : κ → closedForms f U} {M : Submodule R (H1 f U)}
  (G : HodgeSummandCocycles I b M)
  (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ relativeDifferentials f) (hI : I * I = ⊥)

set_option quotPrecheck false in
local notation "gluing" => G.regluingData E hI
set_option quotPrecheck false in
local notation "regluedF" => G.regluedMap E hI
set_option quotPrecheck false in
local notation "regluedU" => G.regluedCover E hI

private abbrev reducedMap : quotientReduction f I ⟶ (gluing).glued :=
  (G.regluedMarking E hI).hom ≫ quotientReductionMap regluedF I

private lemma reducedMap_over :
    G.reducedMap E hI ≫ regluedF = quotientReductionMap f I ≫ f := by
  change ((G.regluedMarking E hI).hom ≫ quotientReductionMap regluedF I) ≫ regluedF = _
  rw [Category.assoc, pullback.condition, ← Category.assoc, G.regluedMarking_over,
    ← pullback.condition]

/-- The reglued cover keeps the original chart indices. -/
abbrev regluedIndex : U.I₀ → (regluedU).I₀ := fun i => i

/-- Compute the marking pullback with the pieces of the supplied gluing. -/
def regluedLocalPullbacks :
    LocalPullbacks (f := f) (g := regluedF) (U := U) (V := regluedU) I (G.regluedIndex E hI) := by
  let r := quotientReductionMap f I
  let m := G.reducedMap E hI
  let : Surjective r := quotientReductionMap_surjective f I hI
  exact LocalPullbacks.ofLocalMorphisms (f := f) (g := regluedF) (U := U) (V := regluedU)
    r m (G.regluedIndex E hI) (gluing).ι
    (Data.ι_toBase (G.regluingData_over E hI))
    (G.regluedChart_reduces E hI)
    (fun i => (G.regluedMarking_matches_charts E hI i).le) I
    (fun W hW => (quotientReductionMap_appLE f I W hW).2)

private lemma chart_preimage (i j : U.I₀) :
    (gluing).ι i ⁻¹ᵁ coverOpens regluedU j = (coverOpens U i).ι ⁻¹ᵁ coverOpens U j := by
  rw [G.coverOpens_regluedCover E hI j, (gluing).preimage_opensRange]
  rfl

private abbrev chartOpen {p : ℕ} (τ : Fin (p + 1) → U.I₀) := inter (coverOpens U) τ

private abbrev regluedChartOpen {p : ℕ} (τ : Fin (p + 1) → U.I₀) :=
  inter (coverOpens regluedU) τ

private abbrev chartMap {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)) :
    (chartOpen τ).toScheme ⟶ (gluing).glued :=
  X.homOfLE (inter_le_apply τ i) ≫ (gluing).ι (τ i)

private lemma chartMap_into {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)) :
    ⊤ ≤ G.chartMap E hI τ i ⁻¹ᵁ G.regluedChartOpen E hI τ := by
  intro x _
  apply (Langlands.Cohomology.Cech.mem_inter τ _).2
  intro j
  let a := X.homOfLE (inter_le_apply τ i) x
  change a ∈ (gluing).ι (τ i) ⁻¹ᵁ coverOpens regluedU (τ j)
  rw [G.chart_preimage E hI]
  change a.val ∈ coverOpens U (τ j)
  rw [Scheme.homOfLE_apply]
  exact inter_le_apply τ j x.property

private lemma chartMap_isOpenImmersion {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)) :
    IsOpenImmersion (G.chartMap E hI τ i) := by
  dsimp only [chartMap]
  infer_instance

/-- On each tuple intersection and vertex, the actual section map of the
local lift is an isomorphism of coordinate algebras. -/
lemma regluedLocalPullbacks_sections_bijective {p : ℕ} (τ : Fin (p + 1) → U.I₀)
    (i : Fin (p + 1)) : Function.Bijective ((G.regluedLocalPullbacks E hI).sections τ i) := by
  let W := chartOpen τ
  let T := G.regluedChartOpen E hI τ
  let q := G.chartMap E hI τ i
  let e := G.chartMap_into E hI τ i
  let : IsOpenImmersion q := G.chartMap_isOpenImmersion E hI τ i
  have hT : T ≤ q.opensRange := by
    intro x hx
    have ha : x ∈ ((gluing).ι (τ i)).opensRange := by
      rw [← G.coverOpens_regluedCover E hI (τ i)]
      exact inter_le_apply τ i hx
    obtain ⟨a, ha⟩ := Scheme.Hom.mem_opensRange.mp ha
    have hW : a.val ∈ W := by
      apply (Langlands.Cohomology.Cech.mem_inter τ _).2
      intro j
      change a ∈ (coverOpens U (τ i)).ι ⁻¹ᵁ coverOpens U (τ j)
      rw [← G.chart_preimage E hI]
      change (gluing).ι (τ i) a ∈ coverOpens regluedU (τ j)
      rw [ha]
      exact inter_le_apply τ j hx
    refine Scheme.Hom.mem_opensRange.mpr ⟨⟨a.val, hW⟩, ?_⟩
    have hh : X.homOfLE (inter_le_apply τ i) ⟨a.val, hW⟩ = a := by
      apply Subtype.ext
      exact Scheme.homOfLE_apply _ _
    change (gluing).ι (τ i) (X.homOfLE (inter_le_apply τ i) ⟨a.val, hW⟩) = x
    exact (congrArg (fun y : (coverOpens U (τ i)).toScheme => (gluing).ι (τ i) y) hh).trans ha
  have : IsIso (q.app T) := q.isIso_app T hT
  have : IsIso (homOfLE e) := ⟨⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have : IsIso (q.appLE T ⊤ e ≫ W.topIso.hom) := by
    unfold Scheme.Hom.appLE
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (q.appLE T ⊤ e ≫ W.topIso.hom)

lemma regluedLocalPullbacks_sections_transition {p : ℕ} (τ : Fin (p + 1) → U.I₀)
    (i j : Fin (p + 1)) :
    (G.regluedLocalPullbacks E hI).sections τ j =
      (G.transition E hI (isAffineOpen_inter f U τ) (inter_le_apply τ i)
        (inter_le_apply τ j)).comp ((G.regluedLocalPullbacks E hI).sections τ i) := by
  let W := chartOpen τ
  let T := G.regluedChartOpen E hI τ
  let e (k : Fin (p + 1)) := G.chartMap_into E hI τ k
  let hW := isAffineOpen_inter f U τ
  let a := G.transition E hI hW (inter_le_apply τ i) (inter_le_apply τ j)
  let q := affineOpenEndomorphism hW a
  have he : G.chartMap E hI τ j = q ≫ G.chartMap E hI τ i :=
    G.regluedChart_transition E hI hW (inter_le_apply τ i) (inter_le_apply τ j)
  have ht : (G.chartMap E hI τ j).appLE T ⊤ (e j) =
      (q ≫ G.chartMap E hI τ i).appLE T ⊤ (by rw [← he]; exact e j) :=
    appLE_eq_of_morphism_eq he T ⊤ (e j) _
  ext x
  change ((G.chartMap E hI τ j).appLE T ⊤ (e j) ≫ W.topIso.hom).hom x =
    (((G.chartMap E hI τ i).appLE T ⊤ (e i) ≫ W.topIso.hom) ≫ CommRingCat.ofHom a.toRingHom).hom x
  have htop : q.appTop = q.appLE ⊤ ⊤ le_top := q.app_eq_appLE
  rw [ht, ← Scheme.Hom.appLE_comp_appLE q (G.chartMap E hI τ i) T ⊤ ⊤ (e i) le_top,
    Category.assoc, ← htop, affineOpenEndomorphism_appTop, Category.assoc]
  rfl

variable [IsProper (pullback.snd f (quotientBaseMap I))]

local instance : Smooth regluedF := G.smooth_regluedMap E hI
local instance : IsProper regluedF := G.proper_regluedMap E hI

lemma regluedMarking_pullbackH1 :
    reductionPullbackH1 (U := U) (V := regluedU) f I hI (G.reducedMap E hI)
        (G.reducedMap_over E hI) (G.regluedIndex E hI)
        (fun i => (G.regluedMarking_matches_charts E hI i).le) =
      (G.regluedLocalPullbacks E hI).pullbackH1 hI :=
  reductionPullbackH1_eq_of_localMorphisms f I hI (G.reducedMap E hI) (G.reducedMap_over E hI)
    (G.regluedIndex E hI) (fun i => (G.regluedMarking_matches_charts E hI i).le) (gluing).ι
    (Data.ι_toBase (G.regluingData_over E hI)) (G.regluedChart_reduces E hI)

end HodgeSummandCocycles

end Langlands.AlgebraicGeometry.AffineCechDeRham
