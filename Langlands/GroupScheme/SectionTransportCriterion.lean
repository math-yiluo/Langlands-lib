import Langlands.GroupScheme.SectionPointHom
import Langlands.GroupScheme.SectionStabilizerComparisonProof
import Langlands.GroupScheme.RelativeLevi.ModuliTrivialization

/-! # Recognizing the canonical comparison by conjugation on points -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer.SectionPoint

open RelativeLevi SchemeAction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    {f : source b χ ε ⟶ stabilizerGroup b}

private theorem conjugation_points {H : GroupScheme S} {i j : H ⟶ G}
    {V : Over S} (g : V ⟶ G.X)
    (h : (baseChange V.hom).map j = HomScheme.conjugationFamily i g) (z : V ⟶ H.X) :
    z ≫ j.hom.hom = g * (z ≫ i.hom.hom) * g⁻¹ := by
  apply (pulledBackPointEquiv G V).injective
  change pulledBackPoint G V _ = pulledBackPointHom G V _
  rw [← pulledBackPoint_comp, h, map_mul, map_mul, map_inv]
  change pulledBackPoint H V z ≫ ((baseChange V.hom).map i).hom.hom ≫
    (((baseChange V.hom).obj G).innerIso (pulledBackPoint G V g)).hom.hom.hom = _
  rw [← Category.assoc, comp_innerIso_hom, pulledBackPoint_comp]
  have hc : ((baseChange V.hom).obj G).constantPoint (pulledBackPoint G V g)
      (Over.mk (𝟙 V.left)) = pulledBackPoint G V g := by
    unfold constantPoint
    rw [show (Over.homMk (Over.mk (𝟙 V.left)).hom :
      Over.mk (𝟙 V.left) ⟶ Over.mk (𝟙 V.left)) = 𝟙 _ from rfl, Category.id_comp]
  rw [hc]
  rfl

private theorem baseChange_fst {B D : Scheme.{u}} (r : D ⟶ B) {H K : GroupScheme B} (u : H ⟶ K) :
    ((baseChange r).map u).hom.hom.left ≫ pullback.fst K.X.hom r =
      pullback.fst H.X.hom r ≫ u.hom.hom.left := by
  exact pullback.lift_fst _ _ _

variable (i : R ⟶ Z) {V : Over R.left}

private abbrev collapse (χ : Z ⟶ C) (ε : C ⟶ Z) (b : SchemeAction G Z) :=
  Descent.pullbackComparison χ.left i.left (i ≫ χ).left rfl (fibreGroup b ε)

private theorem input_in_fibre (z : V ⟶ ((baseChange i.left).obj (source b χ ε)).X) :
    input b χ ε (basePoint V ≫ i) (baseChangePointsEquiv i.left _ V z) =
      baseChangePointsEquiv R.hom G V (z ≫ (collapse i χ ε b).hom.hom.hom ≫
        (sectionFibreIso b χ ε i).hom.hom.hom ≫ (fibreInclusion b (i ≫ χ ≫ ε)).hom.hom) := by
  apply Over.OverMorphism.ext
  rw [input_left, baseChangePointsEquiv_left]
  simp only [baseChangePointsEquiv_left, Over.comp_left,
    Category.assoc, fibre_proj, sectionFibreIso, collapse]
  rw [Descent.pullbackComparison_hom_fst_assoc, Descent.pullbackComparison_hom_fst_assoc]

private theorem output_in_fibre (z : V ⟶ ((baseChange i.left).obj (source b χ ε)).X) :
    read (stabilizerHom b) (basePoint V ≫ i)
      (baseChangePointsEquiv i.left _ V z ≫ f.hom.hom) =
      baseChangePointsEquiv R.hom G V (z ≫ ((baseChange i.left).map f).hom.hom ≫
        (fibreInclusion b i).hom.hom) := by
  apply Over.OverMorphism.ext
  rw [output_left]
  simp only [Over.comp_left, baseChangePointsEquiv_left,
    Category.assoc, fibre_proj, reassoc_of% (baseChange_fst i.left f)]

/-- On a test with a transporter, conjugation on ambient group points determines
agreement with the comparison of stabilizer groups. -/
private theorem compare_point [IsSeparated Z.hom]
    (hc : ∀ {T : Over S} (x : T ⟶ Z) (g : T ⟶ G.X)
      (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) (t : T ⟶ G.X),
      b.act t (x ≫ χ ≫ ε) = x → sectionAt b χ ε f x g hg = t * g * t⁻¹)
    {e : (baseChange (i ≫ χ).left).obj (fibreGroup b ε) ≅ fibreGroup b i}
    (he : IsSectionTransport b χ ε i e)
    (t : V ⟶ ((baseChange R.hom).obj G).X) (ht : Carries b (i ≫ χ ≫ ε) i t)
    (z : V ⟶ ((baseChange i.left).obj (source b χ ε)).X) :
    z ≫ ((baseChange i.left).map f).hom.hom = z ≫ ((collapse i χ ε b).hom ≫ e.hom).hom.hom := by
  let x := basePoint V ≫ i
  let j := baseChangePointsEquiv i.left (source b χ ε) V z
  let a := baseChangePointsEquiv R.hom G V t
  have ha : b.act a (x ≫ χ ≫ ε) = x := by
    unfold x
    rw [Category.assoc]
    exact ht
  have h := hc x (input b χ ε x j) (input_fixed x j) a ha
  rw [sectionAt_input] at h
  unfold x j at h
  rw [input_in_fibre, output_in_fibre] at h
  let d := sectionFibreIso b χ ε i
  let c := collapse i χ ε b
  have hm := conjugation_points t (he V t ht) (z ≫ c.hom.hom.hom ≫ d.hom.hom.hom)
  have h' : z ≫ (c.hom ≫ e.hom).hom.hom ≫ (fibreInclusion b i).hom.hom =
      t * (z ≫ c.hom.hom.hom ≫ d.hom.hom.hom ≫ (fibreInclusion b (i ≫ χ ≫ ε)).hom.hom) * t⁻¹ := by
    simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.trans_hom, Iso.symm_hom,
      Iso.hom_inv_id_assoc, d] at hm ⊢
    exact hm
  have : IsClosedImmersion (fibreInclusion b i).hom.hom.left := isClosedSubgroup_fibreInclusion b i
  have : Mono (fibreInclusion b i).hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono (fibreInclusion b i).hom.hom).mp
  rw [Category.assoc, Category.assoc, h']
  apply (baseChangePointsEquiv R.hom G V).injective
  rw [map_mul, map_mul, map_inv]
  exact h

/-- For a smooth orbit cover, the conjugation formula on all transporters
suffices for the full regular-open comparison. -/
theorem extension_of_conjugate [IsSeparated Z.hom] [IsCommMonObj (fibreGroup b ε).X]
    {W : Z.left.Opens} (p : G.X ⊗ C ⟶ openSubscheme W)
    [Smooth p.left] [Surjective p.left] [QuasiCompact p.left]
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (hp : p ≫ openSubschemeι W = sectionOrbit b ε)
    (hc : ∀ {T : Over S} (x : T ⟶ Z) (g : T ⟶ G.X)
      (hg : b.act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) (t : T ⟶ G.X),
      b.act t (x ≫ χ ≫ ε) = x → sectionAt b χ ε f x g hg = t * g * t⁻¹) :
    IsSectionExtension b χ ε W f := by
  let i := openSubschemeι W
  obtain ⟨e, he, _⟩ := existsUnique_sectionTransport b χ ε i p hχ hε hp
  obtain ⟨t, ht⟩ := exists_carries_sectionOrbit b χ ε i p hχ hε hp
  refine ⟨e, he, ?_⟩
  let H := ((baseChange i.left).obj (source b χ ε)).X
  let V := Over.mk (pullback.fst H.hom p.left ≫ H.hom)
  let z : V ⟶ H := Over.homMk (pullback.fst H.hom p.left) rfl
  let r : V ⟶ Over.mk p.left := Over.homMk (pullback.snd H.hom p.left) pullback.condition.symm
  have : Epi (pullback.fst H.hom p.left) := Flat.epi_of_flat_of_surjective _
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_epi (pullback.fst H.hom p.left)).mp
  exact congrArg Over.Hom.left (compare_point i hc he _ (ht.restrict r) z)

end Langlands.GroupScheme.ActionStabilizer.SectionPoint
