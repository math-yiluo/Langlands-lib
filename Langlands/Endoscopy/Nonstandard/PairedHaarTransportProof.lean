import Langlands.Endoscopy.Nonstandard.NgoRealizationSteps
import Langlands.GroupScheme.Rational.SplitComponentLeviPoints

/-! # Transport of paired Haar measures along isomorphisms of tori: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj

theorem pairedHaarTransport : PairedHaarTransportStatement := by
  intro A B ψ F _ _ _ _ T T' U U' _ _ _ _ φ φ' e d mu nu hmu hnu hp
  let tT : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let tT' : TopologicalSpace (rationalPoints T'.toGrp) := rationalPointTopology F T'.X
  let tU : TopologicalSpace (rationalPoints U.toGrp) := rationalPointTopology F U.X
  let tU' : TopologicalSpace (rationalPoints U'.toGrp) := rationalPointTopology F U'.X
  let mT : MeasurableSpace (rationalPoints T.toGrp) := borel _
  let mT' : MeasurableSpace (rationalPoints T'.toGrp) := borel _
  let mU : MeasurableSpace (rationalPoints U.toGrp) := borel _
  let mU' : MeasurableSpace (rationalPoints U'.toGrp) := borel _
  have bT : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  have bT' : BorelSpace (rationalPoints T'.toGrp) := ⟨rfl⟩
  have bU : BorelSpace (rationalPoints U.toGrp) := ⟨rfl⟩
  have bU' : BorelSpace (rationalPoints U'.toGrp) := ⟨rfl⟩
  obtain ⟨n, f, hn, hf, -, -, V, ⟨hc, hk, hinj, hopen⟩, hV⟩ := hp
  let a := rationalPoints.map (CommGroupScheme.groupHom φ.hom)
  let ai := rationalPoints.map (CommGroupScheme.groupHom φ.inv)
  let b := rationalPoints.map (CommGroupScheme.groupHom φ'.hom)
  let bi := rationalPoints.map (CommGroupScheme.groupHom φ'.inv)
  have ha : Continuous a := continuous_rationalPoints_map _
  have hai : Continuous ai := continuous_rationalPoints_map _
  have hb : Continuous b := continuous_rationalPoints_map _
  have hbi : Continuous bi := continuous_rationalPoints_map _
  have h₀ : CommGroupScheme.groupHom φ.hom ≫ CommGroupScheme.groupHom φ.inv = 𝟙 _ :=
    congrArg Additive.toMul φ.hom_inv_id
  have h₁ : CommGroupScheme.groupHom φ.inv ≫ CommGroupScheme.groupHom φ.hom = 𝟙 _ :=
    congrArg Additive.toMul φ.inv_hom_id
  have h₂ : CommGroupScheme.groupHom φ'.hom ≫ CommGroupScheme.groupHom φ'.inv = 𝟙 _ :=
    congrArg Additive.toMul φ'.hom_inv_id
  have h₃ : CommGroupScheme.groupHom φ'.inv ≫ CommGroupScheme.groupHom φ'.hom = 𝟙 _ :=
    congrArg Additive.toMul φ'.inv_hom_id
  have aai : ∀ x, ai (a x) = x := by
    intro x
    change (x ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
      (CommGroupScheme.groupHom φ.inv).hom.hom = x
    simp only [Category.assoc, ← Grp.comp_hom_hom, h₀, Grp.id_hom_hom, Category.comp_id]
  have aia : ∀ x, a (ai x) = x := by
    intro x
    change (x ≫ (CommGroupScheme.groupHom φ.inv).hom.hom) ≫
      (CommGroupScheme.groupHom φ.hom).hom.hom = x
    simp only [Category.assoc, ← Grp.comp_hom_hom, h₁, Grp.id_hom_hom, Category.comp_id]
  have bbi : ∀ x, bi (b x) = x := by
    intro x
    change (x ≫ (CommGroupScheme.groupHom φ'.hom).hom.hom) ≫
      (CommGroupScheme.groupHom φ'.inv).hom.hom = x
    simp only [Category.assoc, ← Grp.comp_hom_hom, h₂, Grp.id_hom_hom, Category.comp_id]
  have bib : ∀ x, b (bi x) = x := by
    intro x
    change (x ≫ (CommGroupScheme.groupHom φ'.inv).hom.hom) ≫
      (CommGroupScheme.groupHom φ'.hom).hom.hom = x
    simp only [Category.assoc, ← Grp.comp_hom_hom, h₃, Grp.id_hom_hom, Category.comp_id]
  have hf' : ∀ x, rationalPoints.map (CommGroupScheme.groupHom (φ.inv ≫ f ≫ φ'.hom)) x =
      b (rationalPoints.map (CommGroupScheme.groupHom f) (ai x)) := by
    intro x
    change x ≫ (CommGroupScheme.groupHom (φ.inv ≫ f ≫ φ'.hom)).hom.hom =
      ((x ≫ (CommGroupScheme.groupHom φ.inv).hom.hom) ≫ (CommGroupScheme.groupHom f).hom.hom) ≫
        (CommGroupScheme.groupHom φ'.hom).hom.hom
    simp only [Category.assoc, ← Grp.comp_hom_hom]
    rfl
  refine ⟨n, φ.inv ≫ f ≫ φ'.hom, hn, ?_, hmu, hnu, ?_⟩
  · intro y
    have key : ((e.trans (chartPullback ((CommGroupScheme.baseChange
          (algebraBaseMap F (SeparableClosure F))).mapIso φ.symm))).symm
        (characterLattice.pullback ((CommGroupScheme.baseChange
          (algebraBaseMap F (SeparableClosure F))).map (φ.inv ≫ f ≫ φ'.hom))
          ((d.trans (chartPullback ((CommGroupScheme.baseChange
            (algebraBaseMap F (SeparableClosure F))).mapIso φ'.symm))) y))) =
        e.symm (characterLattice.pullback ((CommGroupScheme.baseChange
          (algebraBaseMap F (SeparableClosure F))).map f) (d y)) := by
      rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
      congr 1
      change ((CommGroupScheme.baseChange _).mapIso φ.symm).inv ≫
        ((CommGroupScheme.baseChange _).map (φ.inv ≫ f ≫ φ'.hom) ≫
          (((CommGroupScheme.baseChange _).mapIso φ'.symm).hom ≫ d y)) =
        (CommGroupScheme.baseChange _).map f ≫ d y
      simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.symm_inv, Iso.symm_hom,
        ← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [key]
    exact hf y
  · let V' : OpenSubgroup (rationalPoints T'.toGrp) := V.comap ai hai
    have hV'a : (V' : Set (rationalPoints T'.toGrp)) = a '' V := by
      ext x
      constructor
      · intro hx
        exact ⟨ai x, hx, aia x⟩
      · rintro ⟨z, hz, rfl⟩
        change ai (a z) ∈ V
        rw [aai]
        exact hz
    have hpre : a ⁻¹' (V' : Set (rationalPoints T'.toGrp)) = V := by
      ext x
      change ai (a x) ∈ V ↔ x ∈ V
      rw [aai]
    have himg : rationalPoints.map (CommGroupScheme.groupHom (φ.inv ≫ f ≫ φ'.hom)) ''
        (V' : Set (rationalPoints T'.toGrp)) =
        bi ⁻¹' (rationalPoints.map (CommGroupScheme.groupHom f) '' V) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Set.mem_preimage, hf', bbi]
        exact ⟨ai x, hx, rfl⟩
      · rintro ⟨y, hy, hyz⟩
        refine ⟨a y, ?_, ?_⟩
        · change ai (a y) ∈ V
          rw [aai]
          exact hy
        · rw [hf', aai, hyz, bib]
    have hopen' : IsOpen (rationalPoints.map (CommGroupScheme.groupHom (φ.inv ≫ f ≫ φ'.hom)) ''
        (V' : Set (rationalPoints T'.toGrp))) := by
      rw [himg]
      exact hopen.preimage hbi
    refine ⟨V', ⟨continuous_rationalPoints_map _, ?_, ?_, hopen'⟩, ?_⟩
    · rw [hV'a]
      exact hk.image ha
    · intro x hx x' hx' h
      rw [hf', hf'] at h
      have h' := congrArg bi h
      rw [bbi, bbi] at h'
      have he := hinj hx hx' h'
      rw [← aia x, ← aia x', he]
    · rw [Measure.map_apply ha.measurable V'.isOpen.measurableSet, hpre,
        Measure.map_apply hb.measurable hopen'.measurableSet, himg]
      have hbb : b ⁻¹' (bi ⁻¹' (rationalPoints.map (CommGroupScheme.groupHom f) '' V)) =
          rationalPoints.map (CommGroupScheme.groupHom f) '' V := by
        ext z
        rw [Set.mem_preimage, Set.mem_preimage, bbi]
      rw [hbb]
      exact hV

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
