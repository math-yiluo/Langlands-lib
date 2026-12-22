import Langlands.Endoscopy.Cover.SplitQuotient
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Constructing a cover from the admissible torus presentation -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t

/-- The data from a Borel pair in Lemma 2.3.2. The projection `torus` on
`H = Gsc(F) ⋊ T(F)` has the inclusion of the second factor as section. -/
structure TorusPresentation (U : Type r) (H : Type s) (G : Type t) (T : Type w)
    [Group U] [Group H] [Group G] [CommGroup T] where
  row : GroupExtension U H G
  central : row.inl.range ≤ Subgroup.center H
  torus : H →* T
  sectionHom : T →* H
  rightInverse : torus.comp sectionHom = MonoidHom.id T

namespace TorusPresentation

variable {K : Type u} {A : Type v} {T : Type w} {U : Type r} {H : Type s} {G : Type t}
  [Group K] [CommGroup A] [CommGroup T] [Group U] [Group H] [Group G]
  (P : TorusPresentation U H G T) (D : GroupExtension K A T)
  (σ : U →* A)

/-- The map from the simply connected torus to the full torus. -/
def torusMap : U →* T := (P.torus.comp P.row.inl)⁻¹

/-- The copy of the simply connected torus in the first factor. -/
def scTorus (u : U) : P.torus.ker :=
  ⟨P.row.inl u * P.sectionHom (P.torusMap u), by
    rw [MonoidHom.mem_ker, map_mul,
      show P.torus (P.sectionHom (P.torusMap u)) = P.torusMap u from
        DFunLike.congr_fun P.rightInverse _]
    exact mul_inv_cancel _⟩

/-- The left column in the diagram of Construction 2.3.3. -/
def relation (hσ : D.rightHom.comp σ = P.torusMap) :
    U →* Pullback D.rightHom P.torus :=
  pullbackLift _ _ σ⁻¹ P.row.inl (by
    ext u
    change D.rightHom (σ u)⁻¹ = _
    rw [map_inv, show D.rightHom (σ u) = (P.torus (P.row.inl u))⁻¹ from
      DFunLike.congr_fun hσ u, inv_inv]
    rfl)

variable (hσ : D.rightHom.comp σ = P.torusMap)

instance relationNormal : (P.relation D σ hσ).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨u,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro z
  apply Subtype.ext
  exact Prod.ext (mul_comm z.val.1 (σ u)⁻¹) (Subgroup.mem_center_iff.mp
    (P.central ⟨u,rfl⟩) z.val.2)

/-- The quotient of the lifted semidirect product by the relations. -/
abbrev CoverGroup := SplitQuotient (P.relation D σ hσ)

/-- The canonical projection from the lifted semidirect product. -/
abbrev quotientMap := QuotientGroup.mk' (P.relation D σ hσ).range

/-- The resulting central extension of the group of rational points. -/
def extension : GroupExtension K (P.CoverGroup D σ hσ) G :=
  splitQuotientExtension (pullbackExtension D P.torus) P.row (P.relation D σ hσ) rfl

/-- The map of the simply connected group into the cover. -/
def scLift : P.torus.ker →* P.CoverGroup D σ hσ :=
  (P.quotientMap D σ hσ).comp (pullbackKerLift D.rightHom P.torus)

/-- The map of the covering torus into the cover. -/
def torusLift : A →* P.CoverGroup D σ hσ :=
  (P.quotientMap D σ hσ).comp (pullbackLift _ _ (MonoidHom.id A)
    (P.sectionHom.comp D.rightHom) (by
      ext a
      exact (DFunLike.congr_fun P.rightInverse (D.rightHom a)).symm))

end TorusPresentation

/-- Construction 2.3.3 with the presentation of Lemma 2.3.2 and a lift of
its torus map as inputs. -/
def PresentationStatement : Prop :=
  ∀ (K : Type u) (A : Type v) (T : Type w) (U : Type r) (H : Type s) (G : Type t)
    [Group K] [CommGroup A] [CommGroup T] [Group U] [Group H] [Group G]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
    [TopologicalSpace U] [TopologicalSpace H] [TopologicalSpace G]
    [CompactSpace K] [T2Space A] [T2Space T] [T2Space H]
    [LocallyCompactSpace A] [LocallyCompactSpace H]
    [IsTopologicalGroup A] [IsTopologicalGroup H]
    (P : TorusPresentation U H G T) (D : GroupExtension K A T)
    (σ : U →* A) (hσ : D.rightHom.comp σ = P.torusMap),
    TopologicalGroup.IsSES P.row.inl P.row.rightHom →
    TopologicalGroup.IsSES D.inl D.rightHom →
    Continuous P.torus → Continuous P.sectionHom → Continuous σ →
    let E := P.extension D σ hσ
    let i := P.scLift D σ hσ
    let j := P.torusLift D σ hσ
    IsTopologicalGroup (P.CoverGroup D σ hσ) ∧ T2Space (P.CoverGroup D σ hσ) ∧
    LocallyCompactSpace (P.CoverGroup D σ hσ) ∧ E.inl.range ≤ Subgroup.center _ ∧
    TopologicalGroup.IsSES E.inl E.rightHom ∧
    Continuous i ∧ E.rightHom.comp i = P.row.rightHom.comp P.torus.ker.subtype ∧
    Continuous j ∧ E.rightHom.comp j = P.row.rightHom.comp (P.sectionHom.comp D.rightHom) ∧
    j.comp D.inl = E.inl ∧ ∀ u, i (P.scTorus u) = j (σ u)

end Langlands.Endoscopy.Cover
