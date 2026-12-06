import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Algebra.HarishChandra.SplitCartanProduct

/-! # Ordered products in enveloping algebras of finite products of Lie algebras -/

noncomputable section

open scoped TensorProduct LieAlgebra.Pi

universe u v w

namespace Langlands.Algebra.LieEnvelopingEquiv

variable (k : Type u) [Field k]

local notation "U" => UniversalEnvelopingAlgebra k
local notation "Z(" A ")" => Subalgebra.center k (U A)

section Coordinates

variable {d : ℕ} (L : Fin d → Type v) [∀ i, LieRing (L i)] [∀ i, LieAlgebra k (L i)]

/-- Inclusion of one factor into a dependent product of Lie algebras. -/
def dependentCoordinateLieInclusion (i : Fin d) : L i →ₗ⁅k⁆ (∀ j, L j) :=
  { LinearMap.single k L i with
    map_lie' := by
      intro x y
      funext j
      change (Pi.single i ⁅x, y⁆ : ∀ l, L l) j =
        ⁅(Pi.single i x : ∀ l, L l) j, (Pi.single i y : ∀ l, L l) j⁆
      by_cases hj : j = i
      · subst j
        simp only [Pi.single_eq_same]
      · simp only [Pi.single_eq_of_ne hj, zero_lie] }

/-- Multiply the images of one operator from each factor in index order. -/
def orderedEnvelopingProduct (D : ∀ i, U (L i)) : U (∀ i, L i) :=
  (List.ofFn fun i => map (dependentCoordinateLieInclusion k L i) (D i)).prod

end Coordinates

section HeadTail

variable {d : ℕ} (L : Fin (d + 1) → Type v) [∀ i, LieRing (L i)] [∀ i, LieAlgebra k (L i)]

local notation "T" => (fun i : Fin d => L (Fin.succ i))

private def finHeadTailLieEquiv : (∀ i, L i) ≃ₗ⁅k⁆ (L 0 × (∀ i, T i)) where
  toFun X := (X 0, Fin.tail X)
  invFun X := Fin.cons X.1 X.2
  left_inv X := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.tail]
  right_inv X := by
    apply Prod.ext
    · change Fin.cons (α := L) X.1 X.2 0 = X.1
      exact Fin.cons_zero _ _
    · funext i
      change Fin.cons (α := L) X.1 X.2 i.succ = X.2 i
      exact Fin.cons_succ _ _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private def finTailLieInclusion : (∀ i, T i) →ₗ⁅k⁆ (∀ i, L i) :=
  (finHeadTailLieEquiv k L).symm.toLieHom.comp (LieHom.inr k (L 0) (∀ i, T i))

private theorem split_inl :
    (finHeadTailLieEquiv k L).symm.toLieHom.comp (LieHom.inl k (L 0) (∀ i, T i)) =
      dependentCoordinateLieInclusion k L 0 := by
  ext x j
  change Fin.cons x 0 j = Pi.single 0 x j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp

private theorem finTailLieInclusion_comp_coordinate (i : Fin d) :
    (finTailLieInclusion k L).comp (dependentCoordinateLieInclusion k T i) =
      dependentCoordinateLieInclusion k L i.succ := by
  ext x j
  change Fin.cons 0 (Pi.single i x) j = Pi.single i.succ x j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun he => h (Fin.succ_injective _ he))]

private theorem orderedEnvelopingProduct_cons (x : U (L 0)) (y : ∀ i, U (T i)) :
    orderedEnvelopingProduct k L (Fin.cons x y) =
      map (dependentCoordinateLieInclusion k L 0) x *
        map (finTailLieInclusion k L) (orderedEnvelopingProduct k T y) := by
  rw [orderedEnvelopingProduct, List.ofFn_succ, List.prod_cons, Fin.cons_zero]
  apply congrArg (map (dependentCoordinateLieInclusion k L 0) x * ·)
  rw [orderedEnvelopingProduct, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change map (dependentCoordinateLieInclusion k L i.succ) (y i) =
    ((map (finTailLieInclusion k L)).comp (map (dependentCoordinateLieInclusion k T i))) (y i)
  rw [map_comp, finTailLieInclusion_comp_coordinate]

private theorem cons_mul_mem_span {C : Fin (d + 1) → Type w} (c : ∀ i, C i → U (L i))
    (a : C 0) {b : U (∀ i, T i)}
    (hb : b ∈ Submodule.span k (Set.range fun t : ∀ i : Fin d, C i.succ =>
      orderedEnvelopingProduct k T (fun i => c i.succ (t i)))) :
    map (dependentCoordinateLieInclusion k L 0) (c 0 a) * map (finTailLieInclusion k L) b ∈
      Submodule.span k (Set.range fun t : ∀ i, C i =>
        orderedEnvelopingProduct k L (fun i => c i (t i))) := by
  let f := (LinearMap.mulLeft k (map (dependentCoordinateLieInclusion k L 0) (c 0 a))).comp
    (map (finTailLieInclusion k L)).toLinearMap
  let S := Submodule.span k (Set.range fun t : ∀ i, C i =>
    orderedEnvelopingProduct k L (fun i => c i (t i)))
  change f b ∈ S
  refine (Submodule.span_le.mpr ?_ : _ ≤ S.comap f) hb
  rintro _ ⟨t, rfl⟩
  change _ ∈ S
  have ht : (fun i => c i (Fin.cons a t i)) = Fin.cons (c 0 a) (fun i => c i.succ (t i)) := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  have hmem := Submodule.subset_span (R := k)
    (s := Set.range fun t : ∀ i, C i => orderedEnvelopingProduct k L (fun i => c i (t i)))
    (Set.mem_range_self (Fin.cons a t))
  rw [ht, orderedEnvelopingProduct_cons] at hmem
  exact hmem

end HeadTail

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_algebraMap_eq {L : Type v} [LieRing L] [LieAlgebra k L] [Subsingleton L]
    (D : U L) : ∃ c, algebraMap k (U L) c = D := by
  let f := UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k)
  let g := Algebra.ofId k (U L)
  have h : g.comp f = AlgHom.id k (U L) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    rw [Subsingleton.elim X 0]
    simp only [map_zero]
  exact ⟨f D, DFunLike.congr_fun h D⟩

/-- Ordered products of factor operators linearly span the full enveloping algebra. -/
theorem mem_span_orderedEnvelopingProduct {d : ℕ} (L : Fin d → Type v)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra k (L i)] (D : U (∀ i, L i)) :
    D ∈ Submodule.span k (Set.range (orderedEnvelopingProduct k L)) := by
  induction d with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq k D
    have h1 : (1 : U (∀ i, L i)) ∈ Submodule.span k (Set.range (orderedEnvelopingProduct k L)) :=
      Submodule.subset_span ⟨fun _ => 1, rfl⟩
    simpa only [Algebra.smul_def, mul_one] using Submodule.smul_mem _ c h1
  | succ d ih =>
    let T (i : Fin d) := L i.succ
    let E := (envelopingProduct k (L 0) (∀ i, T i)).symm.trans
      (enveloping (finHeadTailLieEquiv k L).symm)
    obtain ⟨x, rfl⟩ := E.surjective D
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change enveloping (finHeadTailLieEquiv k L).symm
        ((envelopingProduct k (L 0) (∀ i, T i)).symm (a ⊗ₜ[k] b)) ∈ _
      rw [envelopingProduct_symm_tmul, map_mul]
      change (((map (finHeadTailLieEquiv k L).symm.toLieHom).comp
        (map (LieHom.inl k (L 0) (∀ i, T i)))) a) * (((map (finHeadTailLieEquiv k L).symm.toLieHom).comp
        (map (LieHom.inr k (L 0) (∀ i, T i)))) b) ∈ _
      rw [map_comp, map_comp, split_inl]
      exact cons_mul_mem_span k L (fun _ => id) a (ih T b)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- Elements of the centre are linear combinations of ordered products of factor-central
operators. The products are written in the full enveloping algebra. -/
theorem center_val_mem_span_orderedEnvelopingProduct {d : ℕ} (L : Fin d → Type v)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra k (L i)] (D : Z(∀ i, L i)) :
    D.val ∈ Submodule.span k (Set.range fun z : ∀ i, Z(L i) =>
      orderedEnvelopingProduct k L (fun i => (z i).val)) := by
  induction d with
  | zero =>
    obtain ⟨c, hc⟩ := exists_algebraMap_eq k D.val
    have h1 : (1 : U (∀ i, L i)) ∈ Submodule.span k (Set.range fun z : ∀ i, Z(L i) =>
        orderedEnvelopingProduct k L (fun i => (z i).val)) :=
      Submodule.subset_span ⟨fun _ => 1, rfl⟩
    rw [← hc]
    simpa only [Algebra.smul_def, mul_one] using Submodule.smul_mem _ c h1
  | succ d ih =>
    let T (i : Fin d) := L i.succ
    let E := (envelopingProductCenter k (L 0) (∀ i, T i)).symm.trans
      (center (enveloping (finHeadTailLieEquiv k L).symm))
    obtain ⟨x, rfl⟩ := E.surjective D
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change enveloping (finHeadTailLieEquiv k L).symm
        ((envelopingProductCenter k (L 0) (∀ i, T i)).symm (a ⊗ₜ[k] b)).val ∈ _
      rw [envelopingProductCenter_symm_tmul_val, map_mul]
      change (((map (finHeadTailLieEquiv k L).symm.toLieHom).comp
        (map (LieHom.inl k (L 0) (∀ i, T i)))) a.val) *
        (((map (finHeadTailLieEquiv k L).symm.toLieHom).comp
        (map (LieHom.inr k (L 0) (∀ i, T i)))) b.val) ∈ _
      rw [map_comp, map_comp, split_inl]
      have hb := ih T b
      exact cons_mul_mem_span k L (C := fun i => Z(L i)) (fun _ z => z.val) a hb
    | add x y hx hy =>
      rw [map_add, Subalgebra.coe_add]
      exact Submodule.add_mem _ hx hy

end Langlands.Algebra.LieEnvelopingEquiv
