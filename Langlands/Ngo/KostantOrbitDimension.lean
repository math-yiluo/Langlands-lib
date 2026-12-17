import Langlands.Ngo.KostantDimension
import Langlands.AlgebraicGeometry.PureFiberTotalDimensionProof

/-! # The dimension of an orbit through a field-valued point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestriction
  (topologicalKrullDim_fiber_of_isPullback)
open Langlands.AlgebraicGeometry.SchemeFiberGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

section Families

variable {S : Scheme.{u}} {G : GroupScheme S} {Z T : Over S} (b : SchemeAction G Z) (x : T ⟶ Z)

/-- The orbit map keeping the test-scheme coordinate. -/
def orbitOver : G.X ⊗ T ⟶ Z ⊗ T :=
  lift (sectionOrbit b x) (snd G.X T)

lemma comp_orbitOver {V : Over S} (a : V ⟶ G.X ⊗ T) :
    a ≫ orbitOver b x = lift (b.act (a ≫ fst G.X T) (a ≫ snd G.X T ≫ x)) (a ≫ snd G.X T) := by
  rw [orbitOver, comp_lift, sectionOrbit, b.naturality]

private abbrev leftFactor := pullback.fst (orbitOver b x) (orbitOver b x)
private abbrev rightFactor := pullback.snd (orbitOver b x) (orbitOver b x)

private lemma factor_param : leftFactor b x ≫ snd G.X T = rightFactor b x ≫ snd G.X T := by
  have h := pullback.condition_assoc (f := orbitOver b x) (g := orbitOver b x) (snd Z T)
  rw [show orbitOver b x ≫ snd Z T = snd G.X T from lift_snd _ _] at h
  exact h

private def ratio := (rightFactor b x ≫ fst G.X T)⁻¹ * (leftFactor b x ≫ fst G.X T)

private lemma ratio_fixed :
    b.act (ratio b x) (rightFactor b x ≫ snd G.X T ≫ x) = rightFactor b x ≫ snd G.X T ≫ x := by
  have h := pullback.condition_assoc (f := orbitOver b x) (g := orbitOver b x) (fst Z T)
  change leftFactor b x ≫ orbitOver b x ≫ _ = rightFactor b x ≫ orbitOver b x ≫ _ at h
  rw [show orbitOver b x ≫ fst Z T = sectionOrbit b x from lift_fst _ _,
    sectionOrbit, b.naturality, b.naturality,
    ← Category.assoc (leftFactor b x) (snd G.X T), factor_param, Category.assoc] at h
  rw [ratio, b.act_mul, h, ← b.act_mul, inv_mul_cancel, b.act_one]

/-- The two points of a self-fibre product have the same parameter, and the
quotient of their group coordinates fixes the given point. -/
private theorem ratio_isPullback :
    IsPullback (stabLift b (ratio b x) _ (ratio_fixed b x)) (rightFactor b x)
      (stabProj b) (snd G.X T ≫ x) := by
  let L (s : PullbackCone (stabProj b) (snd G.X T ≫ x)) :=
    lift ((s.snd ≫ fst G.X T) * (s.fst ≫ stabGroup b)) (s.snd ≫ snd G.X T)
  have hL (s : PullbackCone (stabProj b) (snd G.X T ≫ x)) :
      L s ≫ orbitOver b x = s.snd ≫ orbitOver b x := by
    rw [comp_orbitOver, comp_orbitOver, show L s = _ from rfl, lift_fst, lift_snd_assoc,
      lift_snd, b.act_mul, Category.assoc, ← s.condition, ← b.naturality, act_stabGroup_stabProj]
  refine IsPullback.of_isLimit' ⟨stabLift_stabProj _ _ _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s => pullback.lift (L s) s.snd (hL s)) ?_ ?_ ?_
  · intro s
    apply stab_hom_ext b
    · rw [Category.assoc, stabLift_stabGroup, ratio, MonObj.comp_mul, GrpObj.comp_inv,
        ← Category.assoc, ← Category.assoc]
      simp only [rightFactor, leftFactor, pullback.lift_fst, pullback.lift_snd, L, lift_fst,
        inv_mul_cancel_left]
    · rw [Category.assoc, stabLift_stabProj, ← Category.assoc, rightFactor,
        pullback.lift_snd, s.condition]
  · intro s
    exact pullback.lift_snd _ _ _
  · intro s m hm hn
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [L]
        rw [lift_fst, ← hn, ← hm, Category.assoc m (stabLift b _ _ _), stabLift_stabGroup, ratio, MonObj.comp_mul,
          GrpObj.comp_inv, ← Category.assoc m (rightFactor b x), mul_inv_cancel_left, Category.assoc]
      · dsimp only [L]
        rw [lift_snd, ← hn, Category.assoc, Category.assoc]
        exact congrArg (m ≫ ·) (factor_param b x)
    · rw [pullback.lift_snd]
      exact hn

/-- Dimension of the fibre at any image point, with residue fields accounted for. -/
theorem orbitOver_fiber [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType (orbitOver b x).left]
    (q : (G.X ⊗ T).left) :
    topologicalKrullDim ((orbitOver b x).left.fiber ((orbitOver b x).left q)) =
      topologicalKrullDim ((stabProj b).left.fiber (x.left ((snd G.X T).left q))) := by
  have : LocallyOfFiniteType ((Over.forget _).map (stabProj b)) :=
    inferInstanceAs (LocallyOfFiniteType (stabProj b).left)
  have : LocallyOfFiniteType ((Over.forget _).map (orbitOver b x)) :=
    inferInstanceAs (LocallyOfFiniteType (orbitOver b x).left)
  have h₁ := topologicalKrullDim_fiber_of_isPullback
    ((IsPullback.of_hasPullback (orbitOver b x) (orbitOver b x)).map (Over.forget _)) q
  have h₂ := topologicalKrullDim_fiber_of_isPullback ((ratio_isPullback b x).map (Over.forget _)) q
  exact h₁.symm.trans h₂

end Families

private theorem generic_dimension {K : Type u} [Field K] {X Y : Scheme.{u}} [IrreducibleSpace X]
    (p : Y ⟶ Spec (CommRingCat.of K)) (f : X ⟶ Y) [LocallyOfFiniteType p] [LocallyOfFiniteType f] :
    topologicalKrullDim X = topologicalKrullDim (closure (Set.range f)) +
      topologicalKrullDim (f.fiber (f (genericPoint X))) := by
  let ξ := genericPoint X
  have hη : closure ({f ξ} : Set Y) = closure (Set.range f) := by
    simpa only [Set.image_univ] using ((genericPoint_spec X).image f.continuous).def
  have hη' : closure ({f.asFiber ξ} : Set (f.fiber (f ξ))) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    rw [← specializes_iff_mem_closure, ← (f.fiberι (f ξ)).isEmbedding.isInducing.specializes_iff,
      f.fiberι_asFiber]
    exact genericPoint_specializes _
  have h := pointClosureFiberDimension K X Y p f inferInstance inferInstance ξ
  rw [hη, hη', show closure ({ξ} : Set X) = Set.univ from genericPoint_closure X,
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph] at h
  exact h

open TopologicalSpace

private theorem dim_eq_height {Y : Type u} [TopologicalSpace Y] (W : IrreducibleCloseds Y) :
    topologicalKrullDim (W : Set Y) = (Order.height W : WithBot ℕ∞) := by
  refine le_antisymm ?_ (height_le_topologicalKrullDim W)
  rw [Order.height_eq_krullDim_Iic]
  let f : IrreducibleCloseds (W : Set Y) → Set.Iic W := fun A =>
    ⟨IrreducibleCloseds.map Subtype.val continuous_subtype_val A,
      closure_minimal (by rintro _ ⟨a, _, rfl⟩; exact a.property) W.isClosed⟩
  exact Order.krullDim_le_of_strictMono f fun _ _ h =>
    IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal h

private theorem eq_closed_of_dim {Y : Type u} [TopologicalSpace Y] {A B : Set Y}
    (hA : IsIrreducible A) (hB : IsIrreducible B) (hAc : IsClosed A) (hBc : IsClosed B)
    (hab : A ⊆ B) {d r : ℕ} (ha : topologicalKrullDim A + (r : WithBot ℕ∞) = d)
    (hb : topologicalKrullDim B + (r : WithBot ℕ∞) = d) : A = B := by
  let U : IrreducibleCloseds Y := ⟨A, hA, hAc⟩
  let V : IrreducibleCloseds Y := ⟨B, hB, hBc⟩
  have hu : Order.height U + (r : ℕ∞) = d := by
    apply WithBot.coe_eq_coe.mp
    rw [WithBot.coe_add, ← dim_eq_height]
    exact ha
  have hv : Order.height V + (r : ℕ∞) = d := by
    apply WithBot.coe_eq_coe.mp
    rw [WithBot.coe_add, ← dim_eq_height]
    exact hb
  have he := ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top r) (hu.trans hv.symm)
  have hfin : Order.height U < ⊤ := by
    apply lt_of_le_of_lt (le_add_right (le_refl _) : Order.height U ≤ Order.height U + r)
    rw [hu]
    exact ENat.natCast_lt_top _
  by_contra h
  have hlt : U < V := lt_of_le_of_ne hab fun huv => h (congrArg (fun W : IrreducibleCloseds Y => (W : Set Y)) huv)
  exact (Order.height_strictMono hlt hfin).ne he

section Geometric

variable {k K : Type u} [Field k] [Field K] {G : GroupScheme (Spec (CommRingCat.of k))}
  {Z : Over (Spec (CommRingCat.of k))} {j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
  (b : SchemeAction G Z) (x y : Over.mk j ⟶ Z)

private theorem orbitOver_comp_snd :
    (orbitOver b x).left ≫ pullback.snd Z.hom j = pullback.snd G.X.hom j :=
  congrArg (fun a => a.left) (lift_snd (sectionOrbit b x) (snd G.X (Over.mk j)))

private theorem orbitOver_dim [Smooth G.X.hom] [GeometricallyIrreducible G.X.hom]
    [LocallyOfFiniteType Z.hom] {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom) :
    topologicalKrullDim (closure (Set.range (orbitOver b x).left)) +
      topologicalKrullDim ((stabProj b).left.fiber (x.left (IsLocalRing.closedPoint K))) =
      (d : WithBot ℕ∞) := by
  let T := Over.mk j
  let X := (G.X ⊗ T).left
  let f := (orbitOver b x).left
  have : IrreducibleSpace X := inferInstanceAs (IrreducibleSpace (pullback G.X.hom j : Scheme.{u}))
  have : LocallyOfFiniteType (f ≫ pullback.snd Z.hom j) := by
    rw [orbitOver_comp_snd]
    infer_instance
  have := locallyOfFiniteType_of_comp f (pullback.snd Z.hom j)
  let q := genericPoint X
  have he : (snd G.X T).left q = IsLocalRing.closedPoint K :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  have hf := orbitOver_fiber b x q
  rw [he] at hf
  rw [← hf]
  refine (generic_dimension (pullback.snd Z.hom j) f).symm.trans ?_
  exact ReducedBaseSmooth.topologicalKrullDim_eq_of_smoothOfRelativeDimension K X
    (pullback.snd G.X.hom j) d

/-- Two orbits with stabilizers of the same finite dimension cannot be strictly
ordered by inclusion of their closures. -/
theorem orbitOver_closure_eq [Smooth G.X.hom] [GeometricallyIrreducible G.X.hom]
    [LocallyOfFiniteType Z.hom] {d r : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hx : topologicalKrullDim ((stabProj b).left.fiber (x.left (IsLocalRing.closedPoint K))) = r)
    (hy : topologicalKrullDim ((stabProj b).left.fiber (y.left (IsLocalRing.closedPoint K))) = r)
    (h : Set.range (orbitOver b x).left ⊆ closure (Set.range (orbitOver b y).left)) :
    closure (Set.range (orbitOver b x).left) = closure (Set.range (orbitOver b y).left) := by
  have hirr : IrreducibleSpace (G.X ⊗ Over.mk j).left :=
    inferInstanceAs (IrreducibleSpace (pullback G.X.hom j : Scheme.{u}))
  have hcl (z : Over.mk j ⟶ Z) : IsIrreducible (closure (Set.range (orbitOver b z).left)) := by
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ (orbitOver b z).left.continuous.continuousOn).closure
  have h₁ := orbitOver_dim b x hd
  have h₂ := orbitOver_dim b y hd
  rw [hx] at h₁
  rw [hy] at h₂
  exact eq_closed_of_dim (hcl x) (hcl y) isClosed_closure isClosed_closure
    (closure_minimal h isClosed_closure) h₁ h₂

end Geometric

end Langlands.Ngo
