import Langlands.GroupScheme.DivisorialTranslationInvariance
import Langlands.GroupScheme.RationalTranslationConstantComposition
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # A rational orbit point on the invariant divisor -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GroupTranslationChart Langlands.AlgebraicGeometry
open Langlands.GroupScheme.FiniteEtaleImage (liftOver liftOver_fac)

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {Z : Over (Spec (CommRingCat.of k))} [IsIntegral Z.left] [Z.left.IsSeparated]
  (B : GroupTranslationChart G Z)

/-- A rational point on a divisor where unit translation is defined and
where the values of all defined translations lie on the divisor. -/
def DivisorOrbitPointStatement {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {Z : Over (Spec (CommRingCat.of k))} [IsIntegral Z.left] [Z.left.IsSeparated]
    (B : GroupTranslationChart G Z) [LocallyOfFiniteType Z.hom] : Prop :=
  ∃ (z : Z.left) (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (w : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ B.domainOver B),
    ringKrullDim (Z.left.presheaf.stalk z) = 1 ∧
    z ≠ genericPoint Z.left ∧
    w ≫ B.domainInclusion B = lift 1 x ∧ w ≫ B.actionHom B = x ∧
    ∀ v : (B.domainOver B).left,
      (snd G.X Z).left ((B.domainInclusion B).left v) = x.left (IsLocalRing.closedPoint k) →
      (B.actionHom B).left v ∈ closure ({z} : Set Z.left)

set_option maxHeartbeats 2200000 in
theorem exists_divisorOrbitPoint [LocallyOfFiniteType Z.hom]
    (h : TranslationDivisorInvariant B) : DivisorOrbitPointStatement B := by
  have : GeometricallyIntegral (snd G.X Z).left := modelProjection_geometricallyIntegral G Z
  obtain ⟨z, u, hdim, hu, hv⟩ := h
  let D := B.domainOver B
  let i := B.domainInclusion B
  let a := B.actionHom B
  let p := snd G.X Z
  let σ := inverseTranslationPair B
  let V : D.left.Opens := σ.left ⁻¹ᵁ (B.maximalTranslation B).domain
  let C : Set D.left := (i ≫ p).left ⁻¹' closure ({z} : Set Z.left)
  have hC : IsClosed C := isClosed_closure.preimage (i ≫ p).left.continuous
  have hU : u ∈ C ∩ (V : Set D.left) := by
    constructor
    · change p.left (i.left u) ∈ closure ({z} : Set Z.left)
      rw [hu, fiberGenericPoint_image]
      exact subset_closure (Set.mem_singleton z)
    · change σ.left u ∈ (B.maximalTranslation B).domain
      rw [show σ.left u = i.left u from hv.trans hu.symm]
      exact u.property
  have : LocallyOfFiniteType (G.X ⊗ Z).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst G.X.hom Z.hom ≫ G.X.hom))
  have : LocallyOfFiniteType D.hom :=
    inferInstanceAs (LocallyOfFiniteType ((B.maximalTranslation B).domain.ι ≫ (G.X ⊗ Z).hom))
  have : JacobsonSpace D.left := LocallyOfFiniteType.jacobsonSpace D.hom
  have hloc : IsLocallyClosed (C ∩ (V : Set D.left)) :=
    hC.isLocallyClosed.inter V.isOpen.isLocallyClosed
  obtain ⟨q, hq, hqClosed⟩ := nonempty_inter_closedPoints (Z := C ∩ (V : Set D.left)) ⟨u, hU⟩ hloc
  let T := 𝟙_ (Over (Spec (CommRingCat.of k)))
  let t : T ⟶ D := Over.homMk (pointOfClosedPoint D.hom q hqClosed)
    (pointOfClosedPoint_comp D.hom q hqClosed)
  have ht (y : T.left) : t.left y = q := pointOfClosedPoint_apply _ _ _ _
  let g := t ≫ i ≫ fst G.X Z
  let x := t ≫ i ≫ p
  have ht₁ : t ≫ i = lift (toUnit T ≫ g) x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [g, x, p, T, toUnit_unit]
  let t' := liftOver i (t ≫ σ) (by
    rintro _ ⟨y, rfl⟩
    change σ.left (t.left y) ∈ Set.range (B.maximalTranslation B).domain.ι
    rw [ht, Scheme.Opens.range_ι]
    exact hq.2)
  have ht' : t' ≫ i = t ≫ σ := liftOver_fac _ _ _
  have ht₂ : t' ≫ i = lift g⁻¹ (t ≫ a) := by
    rw [ht']
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [σ, inverseTranslationPair, Category.assoc, lift_fst, lift_snd,
        GrpObj.comp_inv, g, i, a]
  have : Nonempty T.left := ⟨IsLocalRing.closedPoint k⟩
  obtain ⟨w, hw, _⟩ := action_mul_const B g⁻¹ g x t t' ht₁ ht₂
  have hw₁ : w ≫ i = lift 1 x := by
    simpa only [T, toUnit_unit, Category.id_comp, inv_mul_cancel] using hw
  have hw₂ : w ≫ a = x := action_unit B x w hw₁
  have hzne : z ≠ genericPoint Z.left := by
    intro hz
    rw [hz, ringKrullDim_eq_zero_of_isField (inferInstance : Field Z.left.functionField).toIsField]
      at hdim
    exact zero_ne_one hdim
  refine ⟨z, x, w, hdim, hzne, hw₁, hw₂, ?_⟩
  intro v hh
  apply translation_preserves_divisor_closure B z u hu (hv.trans hu.symm) v
  rw [hh]
  change p.left (i.left (t.left (IsLocalRing.closedPoint k))) ∈ closure ({z} : Set Z.left)
  rw [ht]
  exact hq.1

end Langlands.GroupScheme
