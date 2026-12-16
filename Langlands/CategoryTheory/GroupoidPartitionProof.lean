import Langlands.CategoryTheory.GroupoidPartition
import Mathlib.CategoryTheory.HomCongr

/-! # Additivity of weighted cardinality over a finite partition -/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe v u t w
variable {C : Type u} [Category.{v} C] {I : Type t}

private theorem parts_bijective (P : I → ObjectProperty C)
    (hu : ∀ x : C, ∃! i, P i x)
    (hi : ∀ (i : I) {x y : C}, (x ≅ y) → P i x → P i y) :
    Function.Bijective (fun z : Σ i, Skeleton (P i).FullSubcategory =>
      (P z.1).ι.mapSkeleton.obj z.2) := by
  constructor
  · rintro ⟨i, s⟩ ⟨j, t⟩ h
    let x := (fromSkeleton (P i).FullSubcategory).obj s
    let y := (fromSkeleton (P j).FullSubcategory).obj t
    have he : toSkeleton x.obj = toSkeleton y.obj := h
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp he
    have hij := (hu y.obj).unique (hi i e x.property) y.property
    subst j
    exact congrArg (Sigma.mk i) ((P i).ι.mapSkeleton_injective h)
  · intro s
    obtain ⟨i, h, _⟩ := hu ((fromSkeleton C).obj s)
    refine ⟨⟨i, toSkeleton ⟨_, h⟩⟩, ?_⟩
    exact ((P i).ι.mapSkeleton_obj_toSkeleton _).trans (toSkeleton_fromSkeleton_obj s)

private theorem summand_part (P : ObjectProperty C) {K : Type w} [Field K] (a : Weight C K)
    (s : Skeleton P.FullSubcategory) :
    let x := (fromSkeleton P.FullSubcategory).obj s
    let y := (fromSkeleton C).obj (P.ι.mapSkeleton.obj s)
    a.val y / (Nat.card (y ⟶ y) : K) =
      (a.pullback P.ι).val x / (Nat.card (x ⟶ x) : K) := by
  intro x y
  let e : y ≅ x.obj := fromSkeletonToSkeletonIso x.obj
  have hc : Nat.card (x ⟶ x) = Nat.card (y ⟶ y) :=
    Nat.card_congr (P.fullyFaithfulι.homEquiv.trans (e.symm.homCongr e.symm))
  rw [a.invariant e.hom, hc]
  rfl

/-- A finite partition into isomorphism-closed full subgroupoids preserves finiteness
and splits the weighted sum over any field. -/
theorem partition : PartitionStatement.{v,u,t,w} := by
  classical
  intro C _ hC I _ P hu hi h
  let e := Equiv.ofBijective _ (parts_bijective P hu hi)
  let _ (i : I) : Finite (Skeleton (P i).FullSubcategory) := (h i).classes
  let _ (i : I) := Fintype.ofFinite (Skeleton (P i).FullSubcategory)
  have hs := Finite.of_surjective _ e.surjective
  have ha (x : C) : Finite (x ⟶ x) := by
    obtain ⟨i, hx, _⟩ := hu x
    let y : (P i).FullSubcategory := ⟨x, hx⟩
    have := (h i).automorphisms y
    exact Finite.of_equiv (y ⟶ y) (P i).fullyFaithfulι.homEquiv
  refine ⟨⟨hC, hs, ha⟩, fun K _ a => ?_⟩
  let _ := Fintype.ofFinite (Skeleton C)
  unfold weightedCard
  rw [← e.sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun s _ => summand_part (P i) a s

end Langlands.GroupoidCardinality
