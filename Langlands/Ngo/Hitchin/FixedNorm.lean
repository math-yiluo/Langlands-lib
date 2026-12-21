import Langlands.Ngo.Hitchin.InducedRelations
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.GroupScheme.KernelPresentation

/-! # The fixed group and norm for a finite action -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.PowerCoordinates

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {K W P : CommGroupScheme S} {G : Type v} [Fintype G]
  (C : PowerCoordinates K W G)

/-- A morphism out of the power is determined by its columns. -/
theorem single_ext {x y : W ⟶ P} (h : ∀ g, C.single g ≫ x = C.single g ≫ y) : x = y := by
  rw [← Category.id_comp x, ← Category.id_comp y, ← C.total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

/-- A morphism into the power is determined by its projections. -/
theorem proj_ext {x y : P ⟶ W} (h : ∀ g, x ≫ C.proj g = y ≫ C.proj g) : x = y := by
  rw [← Category.comp_id x, ← Category.comp_id y, ← C.total]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

variable [Group G] (a : G →* CategoryTheory.End K)

/-- Record all the differences from the original section. -/
def coboundary : K ⟶ W := ∑ g : G, ((a g).asHom - 𝟙 K) ≫ C.single g

theorem coboundary_proj (g : G) : C.coboundary a ≫ C.proj g = (a g).asHom - 𝟙 K := by
  rw [coboundary, Preadditive.sum_comp, Finset.sum_eq_single g]
  · rw [Category.assoc, C.diag, Category.comp_id]
  · intro j _ h
    rw [Category.assoc, C.offDiag j g h, Limits.comp_zero]
  · simp

theorem comp_coboundary_eq_zero (x : P ⟶ K) :
    x ≫ C.coboundary a = 0 ↔ ∀ g, x ≫ (a g).asHom = x := by
  constructor
  · intro h g
    have e := congrArg (· ≫ C.proj g) h
    rwa [Category.assoc, C.coboundary_proj, Preadditive.comp_sub, Category.comp_id,
      Limits.zero_comp, sub_eq_zero] at e
  · intro h
    apply C.proj_ext
    intro g
    rw [Category.assoc, C.coboundary_proj, Preadditive.comp_sub, Category.comp_id,
      h, sub_self, Limits.zero_comp]

/-- The scheme of fixed points for the action. -/
abbrev fixedGroup : CommGroupScheme S := CommGroupScheme.kernel (C.coboundary a)

/-- The inclusion of the fixed group. -/
abbrev fixedInclusion : C.fixedGroup a ⟶ K := CommGroupScheme.kernelι (C.coboundary a)

instance fixed_affine [IsAffineHom K.X.hom] [IsSeparated W.X.hom] :
    IsAffineHom (C.fixedGroup a).X.hom :=
  isAffineHom_kernel_of_closed (CommGroupScheme.groupHom (C.coboundary a))

theorem fixedInclusion_act (g : G) : C.fixedInclusion a ≫ (a g).asHom = C.fixedInclusion a :=
  ((C.comp_coboundary_eq_zero a _).mp (CommGroupScheme.kernelι_comp _)) g

/-- Over each test scheme the fixed group represents the simultaneous fixed points. -/
theorem fixed_points {T : Over S} (x : T ⟶ K.X) :
    (∃ y : T ⟶ (C.fixedGroup a).X, y ≫ (CommGroupScheme.groupHom (C.fixedInclusion a)).hom.hom = x) ↔
      ∀ g, x ≫ (CommGroupScheme.groupHom (a g).asHom).hom.hom = x := by
  constructor
  · rintro ⟨y, rfl⟩ g
    rw [← comp_groupHom_comp, C.fixedInclusion_act]
  · intro h
    have hd (g : G) : x ≫ (CommGroupScheme.groupHom ((a g).asHom - 𝟙 K)).hom.hom = 1 := by
      have he : x ≫ (CommGroupScheme.groupHom ((a g).asHom - 𝟙 K)).hom.hom =
          (x ≫ (CommGroupScheme.groupHom (a g).asHom).hom.hom) / (x ≫ 𝟙 _) :=
        congrArg Additive.toMul (map_sub (evalPoint x) (a g).asHom (𝟙 K))
      rw [he, h, Category.comp_id, div_eq_mul_inv, mul_inv_cancel]
    have hw : x ≫ (CommGroupScheme.groupHom (C.coboundary a)).hom.hom = 1 := by
      simp only [coboundary, comp_groupHom_sum, comp_groupHom_comp, hd, MonObj.one_comp,
        Finset.prod_const_one]
    let e := kernelPointsEquiv (CommGroupScheme.groupHom (C.coboundary a)) T
    exact ⟨e.symm ⟨x, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hw⟩)⟩

theorem sum_act (g : G) : (∑ h : G, (a h).asHom) ≫ (a g).asHom = ∑ h : G, (a h).asHom := by
  rw [Preadditive.sum_comp]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by
    exact congrArg End.asHom (map_mul a g h).symm

theorem act_sum (g : G) : (a g).asHom ≫ (∑ h : G, (a h).asHom) = ∑ h : G, (a h).asHom := by
  rw [Preadditive.comp_sum]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by
    exact congrArg End.asHom (map_mul a h g).symm

/-- The sum of translates, valued in the scheme of fixed points. -/
def fixedNorm : K ⟶ C.fixedGroup a :=
  CommGroupScheme.kernelLift (C.coboundary a) (∑ h : G, (a h).asHom)
    ((C.comp_coboundary_eq_zero a _).mpr (sum_act a))

theorem fixedNorm_inclusion : C.fixedNorm a ≫ C.fixedInclusion a = ∑ g : G, (a g).asHom :=
  CommGroupScheme.kernelLift_ι _ _ _

theorem act_fixedNorm (g : G) : (a g).asHom ≫ C.fixedNorm a = C.fixedNorm a := by
  apply CommGroupScheme.kernel_hom_ext (C.coboundary a)
  rw [Category.assoc, C.fixedNorm_inclusion, act_sum]

theorem inclusion_fixedNorm :
    C.fixedInclusion a ≫ C.fixedNorm a = Fintype.card G • 𝟙 (C.fixedGroup a) := by
  apply CommGroupScheme.kernel_hom_ext (C.coboundary a)
  rw [Category.assoc, C.fixedNorm_inclusion, Preadditive.comp_sum, Preadditive.nsmul_comp,
    Category.id_comp]
  simp only [C.fixedInclusion_act, Finset.sum_const, Finset.card_univ]

/-- The sum of the differences, with an independent source for each group element. -/
def actionRelations : W ⟶ K := C.assemble fun g => (a g).asHom - 𝟙 K

theorem relations_norm : C.actionRelations a ≫ C.fixedNorm a = 0 := by
  apply C.single_ext
  intro g
  rw [← Category.assoc, actionRelations, C.single_assemble, Preadditive.sub_comp,
    C.act_fixedNorm, Category.id_comp, sub_self, Limits.comp_zero]

/-- The difference morphism with codomain the kernel of the norm. -/
def toNormKernel : W ⟶ CommGroupScheme.kernel (C.fixedNorm a) :=
  CommGroupScheme.kernelLift (C.fixedNorm a) (C.actionRelations a) (C.relations_norm a)

theorem toNormKernel_ι : C.toNormKernel a ≫ CommGroupScheme.kernelι (C.fixedNorm a) =
    C.actionRelations a := CommGroupScheme.kernelLift_ι _ _ _

theorem diagonal_relations :
    (∑ g, C.single g) ≫ C.actionRelations a =
      C.fixedNorm a ≫ C.fixedInclusion a - Fintype.card G • 𝟙 K := by
  rw [Preadditive.sum_comp, C.fixedNorm_inclusion]
  simp only [actionRelations, C.single_assemble, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ]

/-- Multiplication by the order of the group on the kernel factors through the
relations via the negative diagonal. -/
theorem kernel_diagonal :
    CommGroupScheme.kernelι (C.fixedNorm a) ≫ (-(∑ g, C.single g)) ≫ C.toNormKernel a =
      Fintype.card G • 𝟙 (CommGroupScheme.kernel (C.fixedNorm a)) := by
  apply CommGroupScheme.kernel_hom_ext (C.fixedNorm a)
  rw [Category.assoc, Category.assoc, C.toNormKernel_ι, Preadditive.neg_comp,
    C.diagonal_relations, Preadditive.comp_neg, Preadditive.comp_sub,
    ← Category.assoc, CommGroupScheme.kernelι_comp, Limits.zero_comp,
    zero_sub, neg_neg, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.comp_id, Category.id_comp]

end Langlands.Ngo.Hitchin.PowerCoordinates
