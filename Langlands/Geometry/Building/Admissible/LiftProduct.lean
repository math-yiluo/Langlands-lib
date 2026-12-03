import Langlands.Geometry.Building.Admissible.LiftSurjectivity
import Langlands.GroupScheme.Reductive.FiniteProductHomKernel
import Langlands.GroupScheme.SimplyConnected.AlmostSimpleSubproducts

/-! # The lift of a quotient as a product projection -/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

section Products

variable {S : Scheme.{u}} {J : Type u} [Finite J] (A : J → GroupScheme S)

set_option maxHeartbeats 600000 in
private theorem piFactorInclusion_subsetInclusion (s : Set J) (i : s) :
    piFactorInclusionHom (fun j : s => A j) i ≫ piSubsetInclusionHom A s =
      piFactorInclusionHom A i := by
  classical
  apply hom_ext_points
  intro T x
  apply (piPointsEquiv A T).injective
  funext j
  simp only [Grp.comp_hom_hom, ← Category.assoc, piPointsEquiv_apply]
  by_cases hj : j ∈ s
  · rw [Category.assoc (_ ≫ _), ← Grp.comp_hom_hom,
      piSubsetInclusionHom_π_mem A s ⟨j, hj⟩]
    by_cases hij : i.val = j
    · subst j
      exact (piFactorInclusionHom_points_self (fun j : s => A j) i x).trans
        (piFactorInclusionHom_points_self A i x).symm
    · rw [piFactorInclusionHom_points_ne (fun j : s => A j) i ⟨j, hj⟩
        (fun h => hij (congrArg Subtype.val h)) x, piFactorInclusionHom_points_ne A i j hij x]
  · rw [piSubsetInclusionHom_points_notMem A s j hj, piFactorInclusionHom_points_ne A i j
      (fun he => hj (he ▸ i.property))]

/-- Splitting a finite group product into the two complementary subproducts. -/
def piComplementIso (s : Set J) :
    pi A ≅ pi (fun i : s => A i) ⊗ pi (fun i : (sᶜ : Set J) => A i) where
  hom := lift (piSubsetProjectionHom A s) (piSubsetProjectionHom A sᶜ)
  inv := by
    classical
    exact Pi.lift (fun j => if hj : j ∈ s then
      fst _ _ ≫ Pi.π (fun i : s => A i) ⟨j, hj⟩
      else snd _ _ ≫ Pi.π (fun i : (sᶜ : Set J) => A i) ⟨j, hj⟩)
  hom_inv_id := by
    classical
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    by_cases hj : j ∈ s
    · rw [dite_eq_left hj, ← Category.assoc, lift_fst, piSubsetProjectionHom, Pi.lift_comp_π]
    · rw [dite_eq_right hj, ← Category.assoc, lift_snd, piSubsetProjectionHom, Pi.lift_comp_π]
  inv_hom_id := by
    classical
    apply CartesianMonoidalCategory.hom_ext
    · apply Pi.hom_ext
      intro i
      simp only [Category.assoc, lift_fst, Category.id_comp, piSubsetProjectionHom,
        Pi.lift_comp_π, dite_eq_left i.property]
    · apply Pi.hom_ext
      intro i
      simp only [Category.assoc, lift_snd, Category.id_comp, piSubsetProjectionHom,
        Pi.lift_comp_π, dite_eq_right i.property]

@[reassoc] theorem piComplementIso_hom_snd (s : Set J) :
    (piComplementIso A s).hom ≫ snd _ _ = piSubsetProjectionHom A sᶜ :=
  lift_snd _ _

private theorem piSubsetProjection_comp_of_kills {L : GroupScheme S} (f : pi A ⟶ L)
    (s : Set J) (hs : ∀ i ∈ s, SubgroupFunctor.range (piFactorInclusionHom A i ≫ f) = ⊥) :
    piSubsetProjectionHom A sᶜ ≫ piSubsetInclusionHom A sᶜ ≫ f = f := by
  have hkill : SubgroupFunctor.range (piSubsetInclusionHom A s) ≤
      (⊥ : SubgroupFunctor L).comap f := by
    apply (range_piSubsetInclusionHom_le_iff A s _).mpr
    intro i hi T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    change (y ≫ (piFactorInclusionHom A i).hom.hom) ≫ f.hom.hom ∈
      (⊥ : SubgroupFunctor L).carrier T
    rw [Category.assoc, ← Grp.comp_hom_hom, ← hs i hi]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  apply hom_ext_points
  intro T x
  let y := (x ≫ (piSubsetProjectionHom A sᶜ).hom.hom) ≫ (piSubsetInclusionHom A sᶜ).hom.hom
  have hxy : x * y⁻¹ ∈ (SubgroupFunctor.range (piSubsetInclusionHom A s)).carrier T := by
    apply (mem_range_piSubsetInclusionHom_iff A s _).mpr
    intro i hi
    have hy : y ≫ (Pi.π A i).hom.hom = x ≫ (Pi.π A i).hom.hom := by
      simp only [y, Category.assoc, ← Grp.comp_hom_hom,
        piSubsetInclusionHom_π_mem A sᶜ ⟨i, hi⟩, piSubsetProjectionHom, Pi.lift_comp_π]
    rw [MonObj.mul_comp, GrpObj.inv_comp, hy, mul_inv_cancel]
  have h := hkill T hxy
  change (x * y⁻¹) ≫ f.hom.hom ∈ (⊥ : SubgroupFunctor L).carrier T at h
  rw [SubgroupFunctor.bot_carrier, Subgroup.mem_bot, MonObj.mul_comp, GrpObj.inv_comp,
    mul_inv_eq_one] at h
  simpa only [y, Grp.comp_hom_hom, Category.assoc] using h.symm

end Products

variable {k : Type u} [Field k]
  {G H I D C E L : GroupScheme (Spec (CommRingCat.of k))}

/-- A surjective lift that kills or embeds each almost-simple factor is a projection
from the product of the killed subproduct and the target. -/
theorem IsLiftOfImage.exists_productProjection
    {f : G ⟶ H} {q : G ⟶ I} {j : I ⟶ H} {d : D ⟶ G} {π : C ⟶ D}
    {e : E ⟶ I} {σ : L ⟶ E} {l : C ⟶ L}
    (hl : IsLiftOfImage f q j d π e σ l)
    (hfactor : ∀ (P : GroupScheme (Spec (CommRingCat.of k))) (i : P ⟶ C),
      IsClosedSubgroup i → (SubgroupFunctor.range i).IsNormal → IsAlmostSimple P →
        SubgroupFunctor.range (i ≫ l) = ⊥ ∨ Mono (i ≫ l).hom.hom.left) :
    ∃ (N : GroupScheme (Spec (CommRingCat.of k))) (e : C ≅ N ⊗ L),
      IsSemisimple N ∧ e.hom ≫ snd N L = l := by
  classical
  let hC := hl.cover_source.isSimplyConnectedCover.isSimplyConnected
  let hL := hl.cover_image.isSimplyConnectedCover.isSimplyConnected
  let : IsAffineHom C.X.hom := hC.isSemisimple.isConnectedReductive.isAffineHom
  let P := hC.almostSimpleProduct
  let m := P.iso.inv ≫ l
  let s : Set P.Index := {i | SubgroupFunctor.range (P.inclusion i ≫ l) = ⊥}
  let p := piSubsetProjectionHom P.factor sᶜ
  let a := piSubsetInclusionHom P.factor sᶜ ≫ m
  have hpa : p ≫ a = m := piSubsetProjection_comp_of_kills P.factor m s
    (fun i hi => by
      change SubgroupFunctor.range (P.inclusion i ≫ l) = ⊥ at hi
      simpa only [m, SimplyConnectedAlmostSimpleProduct.inclusion, Category.assoc] using hi)
  have hm : Surjective m.hom.hom.left := by
    let : Surjective l.hom.hom.left := hl.surjective_lift
    have : IsIso P.iso.inv.hom.hom :=
      (Grp.forget _).map_isIso P.iso.inv
    have : IsIso P.iso.inv.hom.hom.left := (Over.forget _).map_isIso P.iso.inv.hom.hom
    simp only [m, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have ha : Surjective a.hom.hom.left := by
    have hs : Surjective (p ≫ a).hom.hom.left := hpa.symm ▸ hm
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ := hs.surj y
    refine ⟨p.hom.hom.left x, ?_⟩
    rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Grp.comp_hom_hom]
  have hamono (i : (sᶜ : Set P.Index)) :
      Mono (piFactorInclusionHom (fun t : (sᶜ : Set P.Index) => P.factor t) i ≫ a).hom.hom := by
    have hm' := (hfactor _ (P.inclusion i) (P.isClosedSubgroup_inclusion i)
      (P.isNormal_range_inclusion i) (P.isAlmostSimple i)).resolve_left i.property
    have hmono : Mono (P.inclusion i ≫ l).hom.hom := Over.mono_of_mono_left _
    dsimp only [a]
    rw [← Category.assoc, piFactorInclusion_subsetInclusion]
    rw [show m = P.iso.inv ≫ l from rfl, ← Category.assoc]
    exact hmono
  let eA := piHomIso_of_isSimplyConnected _ a
    (fun i => (P.isAlmostSimple i).isSemisimple) hL hamono ha
  let N := P.subproduct s
  refine ⟨N, P.iso ≪≫ piComplementIso P.factor s ≪≫ (Iso.refl N ⊗ᵢ eA),
    IsSemisimple.pi _ (fun i => (P.isAlmostSimple i).isSemisimple), ?_⟩
  simp only [Iso.trans_hom, Category.assoc, tensorIso_hom, tensorHom_snd,
    piComplementIso_hom_snd_assoc]
  change P.iso.hom ≫ p ≫ a = l
  rw [hpa]
  exact P.iso.hom_inv_id_assoc l

end Langlands.GroupScheme
