import Langlands.GroupScheme.SectionStabilizerComparison
import Langlands.GroupScheme.SectionOrbitStabilizerProof
import Langlands.GroupScheme.StabilizerDescentProof
import Langlands.GroupScheme.SchematicGroupIdentitiesProof
import Langlands.GroupScheme.SmoothProducts
import Langlands.GroupScheme.CommutativeSubquotients

/-! # The stabilizer of a section over its orbit -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S}
  (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (i : R ⟶ Z)
  (p : G.X ⊗ C ⟶ R)

/-- The first coordinate of the section orbit is the local transporter. -/
theorem exists_carries_sectionOrbit
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (hp : p ≫ i = sectionOrbit b ε) :
    ∃ g : Over.mk p.left ⟶ ((baseChange R.hom).obj G).X, Carries b (i ≫ χ ≫ ε) i g := by
  let U := Over.mk p.left
  let a : (Over.map R.hom).obj U ⟶ G.X ⊗ C :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact p.w.symm)
  have ha : a ≫ p = basePoint U := by
    apply Over.OverMorphism.ext
    exact Category.id_comp p.left
  refine ⟨(baseChangePointsEquiv R.hom G U).symm (a ≫ fst G.X C), ?_⟩
  unfold Carries
  rw [MulEquiv.apply_symm_apply, ← ha, Category.assoc, Category.assoc, hp,
    ← Category.assoc p i, hp, ← Category.assoc (sectionOrbit b ε) χ,
    sectionOrbit_comp b χ ε hχ hε]
  exact (SchemeAction.naturality b _ _ _).symm

private theorem comm_of_iso {T : Scheme.{u}} {H K : GroupScheme T}
    (e : H ≅ K) [IsCommMonObj H.X] : IsCommMonObj K.X := by
  let : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
  exact isCommMonObj_of_mono e.inv

/-- The orbit map provides the cover on which the two stabilizers are conjugate. -/
theorem existsUnique_sectionTransport [IsSeparated Z.hom]
    [Smooth p.left] [Surjective p.left] [QuasiCompact p.left]
    (hχ : b.hom ≫ χ = snd G.X Z ≫ χ) (hε : ε ≫ χ = 𝟙 C)
    (hp : p ≫ i = sectionOrbit b ε) [IsCommMonObj (fibreGroup b ε).X] :
    ∃! e : (baseChange (i ≫ χ).left).obj (fibreGroup b ε) ≅ fibreGroup b i,
      IsSectionTransport b χ ε i e := by
  let d := sectionFibreIso b χ ε i
  have : IsCommMonObj (fibreGroup b (i ≫ χ ≫ ε)).X := comm_of_iso d
  obtain ⟨g, hg⟩ := exists_carries_sectionOrbit b χ ε i p hχ hε hp
  have : Flat (Over.mk p.left).hom := inferInstanceAs (Flat p.left)
  have : Surjective (Over.mk p.left).hom := inferInstanceAs (Surjective p.left)
  have : QuasiCompact (Over.mk p.left).hom := inferInstanceAs (QuasiCompact p.left)
  obtain ⟨e, he, hu⟩ := stabilizerDescent b (i ≫ χ ≫ ε) i (Over.mk p.left) g hg
  refine ⟨d ≪≫ e, ?_, ?_⟩
  · change IsCanonicalTransport b (i ≫ χ ≫ ε) i (d.symm ≪≫ (d ≪≫ e))
    simpa using he
  · intro f hf
    rw [← hu (d.symm ≪≫ f) hf]
    simp

theorem sectionStabilizerComparison : SectionStabilizerComparisonStatement.{u} := by
  intro S G Z C R _ _ b χ ε i _ p _ _ _ hχ hε hp D j _ _ hcomm
  have hs : Smooth (fibreGroup b ε).X.hom := by
    apply smooth_sectionStabilizer b χ ε hχ hε
    rw [← hp, Over.comp_left]
    infer_instance
  have hsep : IsSeparated (fibreGroup b ε).X.hom := by
    let f := fibreInclusion b ε
    have : IsClosedImmersion f.hom.hom.left := isClosedSubgroup_fibreInclusion b ε
    have : IsSeparated ((baseChange C.hom).obj G).X.hom :=
      inferInstanceAs (IsSeparated (pullback.snd G.X.hom C.hom))
    rw [← f.hom.hom.w]
    infer_instance
  have hc : IsCommMonObj (fibreGroup b ε).X :=
    isCommMonObj_of_schematicBaseChange j (fibreGroup b ε) hcomm
  have hu := existsUnique_sectionTransport b χ ε i p hχ hε hp
  obtain ⟨e, _⟩ := hu.exists
  have hs' : Smooth ((baseChange (i ≫ χ).left).obj (fibreGroup b ε)).X.hom :=
    inferInstanceAs (Smooth (pullback.snd (fibreGroup b ε).X.hom (i ≫ χ).left))
  exact ⟨hs, hc, smooth_of_over_iso ((Grp.forget _).mapIso e.symm) hs',
    comm_of_iso e, hu⟩

end Langlands.GroupScheme.ActionStabilizer
