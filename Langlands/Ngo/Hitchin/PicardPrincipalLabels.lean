import Langlands.Ngo.Hitchin.PicardRationalComparison
import Langlands.Ngo.Hitchin.TwistEquivalence
import Langlands.GroupScheme.TrivialTorsor

/-! # Principal changes of rational Picard frames -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test (CommAlgCat.of k k))) {J : CommGroupScheme C.left}
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "R₀" => CommAlgCat.of k k

variable [NoetherianSpace X.left] {G : GroupScheme X.left} {V : Over X.left} [b : ModObj G.X V]
  (χ : V ⟶ C) (h : HiggsPair.Invariant G χ) (P : HiggsFiber X a χ h)
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

attribute [local instance] rationalLabelGroup
local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "J₀" => Grp.X (H₀)
local notation "I₀" => unit X R₀ a J
local notation "K₀" => (genericTest X ⟶ J₀)

private theorem product_translate {S : Scheme.{u}} {H : GroupScheme S} [IsCommMonObj H.X]
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] {B : FppfTorsor H}
    (T : ContractedProduct (trivial H) B) {Z : Over S} (g : Z ⟶ H.X) (p : Z ⟶ B.X) :
    (g • p) ≫ (T.unitHom (1 : 𝟙_ (Over _) ⟶ H.X)).iso.hom = lift g p ≫ T.q := by
  rw [FppfTorsor.Hom.equivariant, T.comp_unitHom, MonObj.comp_one, ← T.smul_left]
  exact congrArg (fun j : Z ⟶ H.X => lift j p ≫ T.q) (mul_one g)

include P E in
theorem rationalLabels_smul (g : K₀) (B : Picard X J a) (p : genericTest X ⟶ B.X) :
    rationalLabels X δ a B (g • p) =
      rationalLabels X δ a I₀ g * rationalLabels X δ a B p := by
  let T := HiggsFiber.productTorsor I₀ B
  rw [← rationalLabels_product X δ a T g p, rationalLabels_eq_iff X δ a χ h P E]
  have : Flat (J₀).hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (J₀).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  exact ⟨T.unitHom (1 : 𝟙_ (Over _) ⟶ J₀), product_translate T g p⟩

/-- The principal family of local classes associated to a rational point of the centralizer. -/
def principalLabels : K₀ →* (∀ x, localLabel X R₀ δ a J x) :=
  MonoidHom.mk' (fun g => rationalLabels X δ a I₀ g) fun g j =>
    rationalLabels_smul X δ a χ h P E g I₀ j

local notation "π₀" => principalLabels X δ a χ h P E

theorem principalLabels_apply (g : K₀) : π₀ g = rationalLabels X δ a I₀ g := rfl

theorem iso_iff_principalLabels (B D : Picard X J a)
    (p : genericTest X ⟶ B.X) (r : genericTest X ⟶ D.X) :
    Nonempty (B ≅ D) ↔ ∃ g : K₀,
      π₀ g * rationalLabels X δ a B p = rationalLabels X δ a D r := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨g, hg, _⟩ := D.simplyTransitive (p ≫ e.hom.iso.hom) r
    refine ⟨g, ?_⟩
    rw [principalLabels_apply, ← rationalLabels_smul X δ a χ h P E,
      rationalLabels_eq_iff X δ a χ h P E]
    exact ⟨e.hom, (e.hom.equivariant g p).trans hg⟩
  · rintro ⟨g, hg⟩
    rw [principalLabels_apply, ← rationalLabels_smul X δ a χ h P E,
      rationalLabels_eq_iff X δ a χ h P E] at hg
    obtain ⟨f, _⟩ := hg
    exact ⟨asIso f⟩

local notation "S₀" => (Over.mk (𝟙 (curve X R₀)) ⟶ J₀)

theorem principalLabels_eq_one_iff (g : K₀) :
    π₀ g = 1 ↔ ∃ s : S₀, toUnit (genericTest X) ≫ s = g := by
  have : Flat (J₀).hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  have : LocallyOfFinitePresentation (J₀).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  rw [eq_comm, ← map_one (π₀), principalLabels_apply, principalLabels_apply,
    rationalLabels_eq_iff X δ a χ h P E]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨(I₀).sectionOfHom f, (one_smul _ _).symm.trans (((I₀).comp_hom f 1).symm.trans hf)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(I₀).ofSection s, ((I₀).comp_ofSection s 1).trans (one_smul _ _)⟩

/-- Multiplication by a chosen rational point identifies global sections with its fibre. -/
def principalLabelsFiber (g : K₀) : S₀ ≃ {j : K₀ // π₀ j = π₀ g} := by
  have : IsAffineHom (J₀).hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance
  have : IsIso (family X (test R₀)).hom := by
    have : IsIso (test R₀).hom := by
      change IsIso (Spec.map (𝟙 (CommRingCat.of k)))
      infer_instance
    exact inferInstanceAs (IsIso (pullback.snd (test R₀).hom X.hom))
  have : IsIntegral (curve X R₀) := IsIntegral.of_isIso (inv (family X (test R₀)).hom)
  have : IsOpenImmersion (𝟙_ (Over (curve X R₀))).hom :=
    inferInstanceAs (IsOpenImmersion (𝟙 (curve X R₀)))
  refine Equiv.ofBijective (fun s => ⟨(toUnit (genericTest X) ≫ s) * g, ?_⟩) ⟨?_, ?_⟩
  · rw [map_mul, (principalLabels_eq_one_iff X δ a χ h P E _).mpr ⟨s, rfl⟩, one_mul]
  · intro s t e
    exact frame_ext_of_generic (toUnit (genericTest X)) s t (mul_right_cancel (congrArg Subtype.val e))
  · rintro ⟨j, hj⟩
    obtain ⟨s, hs⟩ := (principalLabels_eq_one_iff X δ a χ h P E (j * g⁻¹)).mp
      (by rw [map_mul, map_inv, hj, mul_inv_cancel])
    exact ⟨s, Subtype.ext ((congrArg (· * g) hs).trans (inv_mul_cancel_right j g))⟩

end Langlands.Ngo.Hitchin.DiscProduct
