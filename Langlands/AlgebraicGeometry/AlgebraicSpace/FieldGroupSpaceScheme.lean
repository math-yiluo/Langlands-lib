import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupSpaceOverAlgClosed
import Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedGroupEffectivity
import Langlands.GroupScheme.Descent.FieldSmoothEffectivityProof
import Langlands.GroupScheme.Descent.DvrStrictHenselianReduction
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Scheme representability of smooth separated finite-type group spaces over fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

open Langlands.GroupScheme.Descent
open RepresentedGroupDescent

/-- Base change preserves a smooth quasi-compact atlas. -/
theorem hasSmoothQuasiCompactAtlas_baseChange
    {S T : Scheme.{u}} {X : AlgebraicSpace S}
    (hX : HasAtlasProperty (@Smooth.{u} ⊓ @QuasiCompact.{u}) X) (p : T ⟶ S) :
    HasAtlasProperty (@Smooth.{u} ⊓ @QuasiCompact.{u}) (baseChange p X) := by
  have : MorphismProperty.IsStableUnderBaseChange (@Smooth.{u} ⊓ @QuasiCompact.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth.{u}) (Q := @QuasiCompact.{u})
  exact hX.baseChange (g := p)

/-- A smooth separated group space with a quasi-compact atlas over a field
is represented by a smooth separated scheme of finite type. -/
def FieldGroupSpaceSchemeStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : AlgebraicSpace (Spec (CommRingCat.of k)))
    (G : (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u + 1}),
    Nonempty (G ⋙ forget GrpCat.{u + 1} ≅ X.presheaf) →
    IsSeparated X → HasAtlasProperty (@Smooth.{u} ⊓ @QuasiCompact.{u}) X →
    ∃ P : Over (Spec (CommRingCat.of k)),
      Smooth P.hom ∧ _root_.AlgebraicGeometry.IsSeparated P.hom ∧ QuasiCompact P.hom ∧
        Nonempty (X.presheaf.RepresentableBy P)

/-- Represent the space over an algebraic closure and descend the resulting
smooth group scheme along the field extension. -/
theorem fieldGroupSpaceScheme : FieldGroupSpaceSchemeStatement.{u} := by
  intro k _ X G ⟨α⟩ hsep hatlas
  let L := AlgebraicClosure k
  let p := Spec.algebraMap k L
  let X' := baseChange p X
  let G' := (Over.map p).op ⋙ G
  have α' : G' ⋙ forget GrpCat.{u + 1} ≅ X'.presheaf :=
    Functor.isoWhiskerLeft (Over.map p).op α
  obtain ⟨P, hPsm, hPsep, hPqc, ⟨e⟩⟩ :=
    algClosedFieldGroupSpaceScheme L X' G' ⟨α'⟩
      (hsep.baseChange (g := p)) (hasSmoothQuasiCompactAtlas_baseChange hatlas p)
  let ρ := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} X'.presheaf P) e
  let C := groupScheme p (representation p α ρ)
  let D := datum p (representation p α ρ)
  have : Module.FaithfullyFlat k L := inferInstance
  obtain ⟨_, _, _⟩ := flat_quasiCompact_surjective_specMap_algebraMap k L
  obtain ⟨sol, hsm, hsep', -, hqc⟩ := FieldSmooth.fieldSmoothGroupSchemeDescent
    k L C hPsm hPsep (inferInstanceAs (LocallyOfFiniteType P.hom)) hPqc D
  exact ⟨sol.obj.X, hsm, hsep', hqc, representableBy_of_solution p X hsep α ρ sol⟩

end Langlands.AlgebraicGeometry.AlgebraicSpace
