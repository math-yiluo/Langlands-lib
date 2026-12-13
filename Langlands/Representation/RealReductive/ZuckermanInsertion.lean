import Langlands.Representation.RealReductive.ZuckermanCoefficientActions
import Langlands.Representation.Archimedean.InvariantInsertionHomotopy

/-! # The insertion homotopy for the two compact Lie actions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open private insertionHomotopy insertionHomotopy_apply from
  Langlands.Representation.Archimedean.InvariantInsertionHomotopy

attribute [local instance 100] LieRing.ofAssociativeRing

section Insertion

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]

local notation "E" => Module.End ℂ M

/-- The invariance identity for a sum of insertion operators, tested against linear maps. -/
def IsInsertion {n : ℕ} (π : L →ₗ⁅ℂ⁆ Module.End ℂ M) (a : Fin n → L)
    (b : Fin n → Module.End ℂ M) : Prop :=
  ∀ (y : L) (g : L →ₗ[ℂ] M), (∑ r, π y (b r (g (a r)))) =
    (∑ r, b r (π y (g (a r)))) - (∑ r, b r (g ⁅y, a r⁆))

-- Adapt the calculation in InvariantInsertionHomotopy to operator-valued evaluation.
private theorem insertionHomotopy_identity {n : ℕ} {a : Fin n → L} {b : Fin n → E}
    {π : L →ₗ⁅ℂ⁆ E}
    (hinv : IsInsertion π a b)
    (T : E) (heval : ∀ m : M, ∑ r, b r (π (a r) m) = T m)
    (q : ℕ) (f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (insertionHomotopy a b q f) x +
      ∑ r, b r (chevalleyEilenbergDifferential π (q + 1) f (Fin.cons (a r) x)) = T (f x) := by
  have key (j : Fin (q + 1)) :
      ∑ r, π (x j) (b r (f (Fin.cons (a r) (Fin.removeNth j x)))) =
        ∑ r, b r (π (x j) (f (Fin.cons (a r) (Fin.removeNth j x)))) +
          ∑ r, b r (f (Fin.cons ⁅a r, x j⁆ (Fin.removeNth j x))) := by
    have h := hinv (x j) (consLinearMap f (Fin.removeNth j x))
    simp only [consLinearMap_apply] at h
    rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← lie_skew (a r) (x j),
      ← consLinearMap_apply f (Fin.removeNth j x) (-⁅x j, a r⁆),
      map_neg, map_neg, consLinearMap_apply]
  have hH : ∑ r, b r (chevalleyEilenbergDifferential π (q + 1) f (Fin.cons (a r) x)) =
      T (f x) - ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (∑ r, b r (π (x j) (f (Fin.cons (a r) (Fin.removeNth j x)))) +
          (∑ r, b r (f (Fin.cons ⁅a r, x j⁆ (Fin.removeNth j x))) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
              ∑ r, b r (f (Fin.cons (a r)
                (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆))))) := by
    simp only [chevalleyEilenbergDifferential_cons, map_sub, map_sum, map_zsmul, map_add,
      Finset.sum_sub_distrib, heval]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := Finset.univ)]
  have hd : chevalleyEilenbergDifferential π q (insertionHomotopy a b q f) x =
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ r, π (x j) (b r (f (Fin.cons (a r) (Fin.removeNth j x)))) +
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        ∑ i ∈ Finset.univ.filter (fun i : Fin q => (i : ℕ) < j),
          ∑ r, b r (f (Fin.cons (a r)
            (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆))) := by
    rw [chevalleyEilenbergDifferential_apply]
    simp only [insertionHomotopy_apply, map_sum, Finset.smul_sum]
  rw [hd, hH]
  simp only [key, smul_add, Finset.sum_add_distrib]
  abel

private theorem insertionHomotopy_mem_relativeCochains
    {n : ℕ} {a : Fin n → L} {b : Fin n → E} {π : L →ₗ⁅ℂ⁆ E}
    (hinv : IsInsertion π a b)
    (k : LieSubalgebra ℂ L) {q : ℕ} {f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M}
    (hf : f ∈ relativeCochains π k (q + 1)) :
    insertionHomotopy a b q f ∈ relativeCochains π k q := by
  rw [mem_relativeCochains_iff] at hf ⊢
  refine ⟨fun x i hx => ?_, fun y hy x => ?_⟩
  · rw [insertionHomotopy_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hf.1 (Fin.cons (a r) x) i.succ (by rwa [Fin.cons_succ]), map_zero]
  · have h := hinv y (consLinearMap f x)
    simp only [consLinearMap_apply] at h
    rw [insertionHomotopy_apply, map_sum, h]
    simp only [hf.2 y hy, Fin.sum_univ_succ (n := q), Fin.cons_zero, Fin.cons_succ,
      Fin.update_cons_zero, ← Fin.cons_update, map_add, map_sum, Finset.sum_add_distrib,
      insertionHomotopy_apply, add_sub_cancel_left]
    exact Finset.sum_comm

/-- An endomorphism evaluated by an invariant insertion sum sends each relative cocycle
into relative coboundaries, provided the image is again a relative cocycle. -/
theorem IsInsertion.mem_relativeCoboundaries {n : ℕ} {a : Fin n → L} {b : Fin n → E}
    {π : L →ₗ⁅ℂ⁆ E} (hinv : IsInsertion π a b) (T : E)
    (heval : ∀ m : M, ∑ r, b r (π (a r) m) = T m)
    {t : LieSubalgebra ℂ L} {q : ℕ} (z w : relativeCocycles π t q)
    (hw : ∀ x, w.val x = T (z.val x)) : w ∈ relativeCoboundaries π t q := by
  have hz := (Submodule.mem_inf.mp z.property).1
  have hd := LinearMap.mem_ker.mp (Submodule.mem_inf.mp z.property).2
  cases q with
  | zero =>
    rw [relativeCoboundaries, Submodule.mem_bot]
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    have h (r : Fin n) : chevalleyEilenbergDifferential π 0 z.val (Fin.cons (a r) x) =
        π (a r) (z.val x) := by
      simp only [chevalleyEilenbergDifferential_apply, Fin.sum_univ_succ,
        Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, Fin.val_zero, pow_zero,
        one_smul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, add_zero]
    rw [hw, ← heval]
    simp only [← h, hd, Pi.zero_apply, map_zero, Finset.sum_const_zero]
    rfl
  | succ q =>
    refine ⟨insertionHomotopy a b q z.val, insertionHomotopy_mem_relativeCochains hinv t hz, ?_⟩
    funext x
    rw [hw]
    have h := insertionHomotopy_identity hinv T heval q z.val x
    simpa only [hd, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] using h

end Insertion

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "𝔨" => R.kAlgebra
variable {R} {V : Type w} [AddCommGroup V] [Module ℂ V]
variable (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The compact adjoint module on the complexified compact Lie algebra. -/
abbrev compactAdjoint (R : RealReductiveGroup A G) : ModuleRep.{v, u, u} R.compactPair where
  Space := R.kAlgebra
  groupAction := R.compactPair.ad
  lieAction := LieAlgebra.ad ℂ R.kAlgebra
  isGKModule := by
    refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X h x ℓ => ?_, fun k X x => ?_⟩
    · unfold FiniteVectors.IsFiniteVector
      infer_instance
    · obtain ⟨φ, hφ⟩ := ℓ.exists_extend (p := R.kAlgebra.toSubmodule)
      rw [← hφ]
      exact (adjointModule R).isGKModule.2.1 x φ
    · obtain ⟨φ, hφ⟩ := ℓ.exists_extend (p := R.kAlgebra.toSubmodule)
      rw [← hφ]
      exact (adjointModule R).isGKModule.2.2.1 γ X h x φ
    · exact R.compactPair.ad_lie k X x

/-- The scalar multiplier by a coordinate of the compact adjoint action. -/
def coordinate (V : Type w) [AddCommGroup V] [Module ℂ V] (ℓ : Module.Dual ℂ 𝔨) (X : 𝔨) :
    Module.End ℂ (functions R V) :=
  multiplier (compactAdjoint R) (ℓ.smulRight (LinearMap.id : Module.End ℂ V)) X

@[simp] theorem coordinate_apply (ℓ : Module.Dual ℂ 𝔨) (X : 𝔨) (f : functions R V) (k : K) :
    (coordinate V ℓ X f).val k = ℓ (R.compactPair.ad k X) • f.val k := rfl

theorem diagonal_coordinate (ℓ : Module.Dual ℂ 𝔨) (X Y : 𝔨) (f : functions R V) (k : K) :
    (diagonal ρ Y (coordinate V ℓ X f)).val k =
      ℓ (R.compactPair.ad k X) • (diagonal ρ Y f).val k -
      ℓ ⁅Y, R.compactPair.ad k X⁆ • f.val k := by
  have h : (leftLie R V Y (coordinate V ℓ X f)).val k =
      ℓ (R.compactPair.ad k X) • (leftLie R V Y f).val k -
      ℓ ⁅Y, R.compactPair.ad k X⁆ • f.val k :=
    leftLie_multiplier_apply (compactAdjoint R) (ℓ.smulRight LinearMap.id) X Y f k
  rw [diagonal_apply, h, coordinate_apply, map_smul, diagonal_apply, smul_add]
  abel

variable {n : ℕ} (a : Module.Basis (Fin n) ℂ R.kAlgebra)

private theorem expansion (g : 𝔨 →ₗ[ℂ] functions R V) (X : 𝔨) (k : K) :
    ∑ i, a.coord i X • (g (a i)).val k = (g X).val k := by
  have h := congrArg (fun f : functions R V => f.val k) (congrArg g (a.sum_repr X))
  simpa only [map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, Module.Basis.coord_apply] using h

theorem isInsertion_coordinate (X : 𝔨) :
    IsInsertion (diagonal ρ) a (fun i => coordinate V (a.coord i) X) := by
  intro Y g
  apply functions_ext
  intro k
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_sub, Pi.sub_apply,
    diagonal_coordinate, coordinate_apply, Finset.sum_sub_distrib]
  congr 1
  rw [expansion a g]
  exact (expansion a (g.comp (LieAlgebra.ad ℂ 𝔨 Y)) (R.compactPair.ad k X) k).symm

theorem coordinate_evaluation (X : 𝔨) (f : functions R V) :
    ∑ i, coordinate V (a.coord i) X (diagonal ρ (a i) f) =
      (twisted ρ X - rightLie R V X) f := by
  apply functions_ext
  intro k
  rw [LinearMap.sub_apply, twisted_sub_rightLie_apply]
  simp only [Submodule.coe_sum, Finset.sum_apply, coordinate_apply]
  exact expansion a ((diagonal ρ).toLinearMap.flip f) (R.compactPair.ad k X) k

/-- On relative cocycles of the diagonal compact Lie action, the difference between the
restricted twisted action and the right differential has coboundary values. -/
theorem twisted_sub_rightLie_mem_relativeCoboundaries (X : 𝔨) {t : LieSubalgebra ℂ 𝔨}
    {q : ℕ} (z w : relativeCocycles (diagonal ρ) t q)
    (hw : ∀ x, w.val x = twisted ρ X (z.val x) - rightLie R V X (z.val x)) :
    w ∈ relativeCoboundaries (diagonal ρ) t q := by
  let e := Module.finBasis ℂ 𝔨
  exact (isInsertion_coordinate ρ e X).mem_relativeCoboundaries _
    (coordinate_evaluation ρ e X) z w hw

end Langlands.RealReductive.Zuckerman
