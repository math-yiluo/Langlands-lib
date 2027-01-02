import Langlands.Ngo.Nonstandard.FramedDiscArc
import Langlands.Ngo.Nonstandard.JetCoordinatesDescent
import Langlands.Ngo.Hitchin.SectionCoordinates

/-! # Linear affine coordinates on a represented Hitchin base -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped ChangeOfRings

namespace Langlands.Ngo.Nonstandard.GlobalSectionChart
open Hitchin Hitchin.JetFlat Hitchin.SectionCoordinates CameralJetCoordinates

variable {k : Type u} [Field k] {ι α : Type u} {J : ι → Type u}
    (ρ : (Σ i, J i) ≃ α)

def affineIso (k α : Type u) [Field k] : aff k α ≅ Over.mk (𝔸(α; sp k) ↘ sp k) :=
  Over.isoMk (AffineSpace.SpecIso α (.of k)).symm (AffineSpace.SpecIso_inv_over _)

/-- Group the coordinates of a point by coefficient bundle. -/
def coefficients (T : Over (sp k)) : (T ⟶ aff k α) ≃ ∀ i, J i → Γ(T.left, ⊤) :=
  (Iso.homCongr (Iso.refl T) (affineIso k α)).trans <|
    (LinearDisc.affineEquiv T).trans <|
      (Equiv.arrowCongr ρ.symm (Equiv.refl _)).trans (Equiv.piCurry fun i (_ : J i) => Γ(T.left, ⊤))

theorem coefficients_apply {T : Over (sp k)} (a : T ⟶ aff k α) (i : ι) (j : J i) :
    coefficients ρ T a i j = a.left.appTop (scalar (MvPolynomial.X (R := k) (ρ ⟨i,j⟩))) := by
  change ((𝟙 T ≫ a ≫ (affineIso k α).hom).left).appTop (AffineSpace.coord _ (ρ ⟨i,j⟩)) = _
  rw [Category.id_comp]
  change (a.left ≫ (AffineSpace.SpecIso α (.of k)).inv).appTop (AffineSpace.coord _ _) = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg (fun x => a.left.appTop x) (AffineSpace.SpecIso_inv_appTop_coord (.of k) (ρ ⟨i,j⟩))

theorem coefficients_natural {T T' : Over (sp k)} (g : T' ⟶ T) (a : T ⟶ aff k α)
    (i : ι) (j : J i) :
    coefficients ρ T' (g ≫ a) i j = g.left.appTop (coefficients ρ T a i j) := by
  rw [coefficients_apply, coefficients_apply]
  rfl

variable {X : Over (sp k)} {A : Over (sp k)} {C : Over X.left}
    (e : (schemeYoneda (sp k)).obj A ≅ base X C)
    {E : ι → X.left.Modules} (L : LinearStructure C E) [∀ i, Fintype (J i)]
    (b : ∀ i, Module.Basis (J i) k ((relativeGlobalSections X.hom).obj (E i)))

/-- Classify the linear combinations with universal coefficients. -/
def chart : aff k α ⟶ A :=
  (sections X e L _).symm fun i => combination (E i) (b i) (family X (aff k α)).hom
    (projection X (aff k α)) (coefficients ρ _ (𝟙 (aff k α)) i)

theorem chart_apply {T : Over (sp k)} (a : T ⟶ aff k α) (i : ι) :
    sections X e L T (a ≫ chart ρ e L b) i =
      combination (E i) (b i) (family X T).hom (projection X T) (coefficients ρ T a i) := by
  rw [sections_natural, chart, Equiv.apply_symm_apply]
  refine (combination_natural (E i) ((Over.pullback X.hom).map a) (projection X (aff k α))
    (projection X T) a.left (family_isPullback X a).w (b i)
    (coefficients ρ _ (𝟙 (aff k α)) i)).trans ?_
  apply congrArg (combination (E i) (b i) (family X T).hom (projection X T))
  funext j
  rw [← coefficients_natural, Category.comp_id]

variable [IsProper X.hom] [∀ i, (E i).IsQuasicoherent]

theorem chart_isIso : IsIso (chart ρ e L b) := by
  apply isIso_of_affine
  intro T hT
  exact bijective_in_coords _ (coefficients ρ T) (sections X e L T)
    (fun i => combination (E i) (b i) (family X T).hom (projection X T))
    (fun i => combination_bijective X.hom (E i) (b i) _ _
      (IsPullback.of_hasPullback T.hom X.hom).flip) (chart_apply ρ e L b)

/-- Present the section functor by the chosen basis coordinates. -/
def representation : (schemeYoneda (sp k)).obj (aff k α) ≅ base X C :=
  let _ := chart_isIso ρ e L b
  (schemeYoneda (sp k)).mapIso (asIso (chart ρ e L b)) ≪≫ e

theorem representation_apply {T : Over (sp k)} (a : T ⟶ aff k α) (i : ι) :
    L.equiv _ ((Over.pullback X.hom).map a ≫ evaluation X (representation ρ e L b)) i =
      combination (E i) (b i) (family X T).hom (projection X T) (coefficients ρ T a i) := by
  refine Eq.trans ?_ (chart_apply ρ e L b a i)
  change _ = L.equiv _ ((Over.pullback X.hom).map (a ≫ chart ρ e L b) ≫ evaluation X e) i
  rw [evaluation_natural, evaluation_natural]
  rfl

variable (F : Type u) [Field F] [Algebra k F]

omit [∀ i, Fintype (J i)] in
theorem coefficients_field (x : α → F) (i : ι) :
    coefficients ρ _ ((spaceEquiv _ (algebraMap k F)).symm x) i =
      fun j => scalar (x (ρ ⟨i,j⟩)) := by
  funext j
  rw [coefficients_apply]
  refine (MarkedDisc.scalar_coord _ _).symm.trans ?_
  exact congrArg (fun y => scalar (y (ρ ⟨i,j⟩))) ((spaceEquiv _ (algebraMap k F)).apply_symm_apply x)

section
variable {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (μ : (Σ i, J i) ≃ Module.Free.ChooseBasisIndex k V)

theorem representedSections_apply (v : F ⊗[k] V) (i : ι) :
    L.equiv _ (representedSections (representation μ e L b) F v) i =
      combination (E i) (b i) (family X (Over.mk (Spec.algebraMap k F))).hom
        (projection X (Over.mk (Spec.algebraMap k F))) (fun j =>
          scalar (((Module.Free.chooseBasis k V).baseChange F).equivFun v (μ ⟨i,j⟩))) := by
  let x := ((Module.Free.chooseBasis k V).baseChange F).equivFun v
  refine (representation_apply μ e L b ((spaceEquiv _ (algebraMap k F)).symm x) i).trans ?_
  rw [coefficients_field]

private theorem scalar_add (x y : F) : scalar (x + y) = scalar x + scalar y :=
  map_add (Scheme.ΓSpecIso (.of F)).inv.hom x y

private theorem scalar_mul (x y : F) : scalar (x * y) = scalar x * scalar y :=
  map_mul (Scheme.ΓSpecIso (.of F)).inv.hom x y

/-- In basis coordinates the represented sections are linear over every
extension of the ground field. -/
theorem linearSections :
    MarkedDisc.LinearSections L (representedSections (representation μ e L b) F) := by
  constructor
  · intro x y i
    simp only [representedSections_apply, combination, map_add, Pi.add_apply, scalar_add,
      add_smul, Finset.sum_add_distrib]
  · intro c x i
    simp only [representedSections_apply, combination, map_smul, Pi.smul_apply, smul_eq_mul,
      scalar_mul, map_mul, Finset.smul_sum, mul_smul]

end

include e in
/-- A represented linear family with coherent coefficients on a proper curve
has an affine presentation linear on all extension fields simultaneously. -/
theorem exists_linear [Finite ι] (hE : ∀ i, HasFiniteAffineSections (E i)) :
    ∃ (β : Type u) (_ : Fintype β)
      (e' : (schemeYoneda (sp k)).obj (aff k (Module.Free.ChooseBasisIndex k (β → k))) ≅ base X C),
      ∀ (F : Type u) [Field F] [Algebra k F],
        MarkedDisc.LinearSections L (representedSections e' F) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, Module.Finite k ((relativeGlobalSections X.hom).obj (E i)) :=
    fun i => finite_sections X.hom (E i) (hE i)
  let b' := fun i => Module.Free.chooseBasis k ((relativeGlobalSections X.hom).obj (E i))
  let β := Σ i, Module.Free.ChooseBasisIndex k ((relativeGlobalSections X.hom).obj (E i))
  let μ : β ≃ Module.Free.ChooseBasisIndex k (β → k) :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis k (β → k)),
        Module.finrank_pi])
  exact ⟨β, inferInstance, representation μ e L b', fun F _ _ => linearSections e L b' F μ⟩

end Langlands.Ngo.Nonstandard.GlobalSectionChart
