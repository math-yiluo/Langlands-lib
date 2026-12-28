import Langlands.Endoscopy.Rigid.Global.LevelFirstCohomology
import Langlands.Endoscopy.Rigid.Global.CharacterH1Vanishing

/-! # Arithmetic inputs for the limit of degree-one cokernels

The cokernel of the principal map has two distinct roles in the proof of
Kaletha's Lemma 3.5.3. Compactness gives vanishing of its first derived limit.
Detection by character cocycles, together with eventual principality of those
cocycles, gives vanishing of its ordinary limit.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

/-- The quotient of the adelic degree-one classes by the global image. -/
abbrev Coker := adelicH ι i ⧸ (compare ι i).range

/-- Projection to the cokernel of the principal map. -/
def projC : adelicH ι i →* Coker ι i := QuotientGroup.mk' _

theorem projC_surjective : Function.Surjective (projC ι i) := QuotientGroup.mk'_surjective _

theorem projC_eq_one (x : adelicH ι i) : projC ι i x = 1 ↔ ∃ z, compare ι i z = x :=
  QuotientGroup.eq_one_iff _

variable {i} {j k : Index F}

/-- The transition on the cokernels is induced by that on adelic classes. -/
def downC (h : i ≤ j) : Coker ι j →* Coker ι i :=
  QuotientGroup.map _ _ (downH ι h) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (downH_compare h z).symm⟩)

variable {ι}

theorem downC_projC (h : i ≤ j) (x : adelicH ι j) :
    downC ι h (projC ι j x) = projC ι i (downH ι h x) := rfl

theorem downC_trans (h : i ≤ j) (h' : j ≤ k) (h'' : i ≤ k) (x : Coker ι k) :
    downC ι h (downC ι h' x) = downC ι h'' x := by
  obtain ⟨y, rfl⟩ := projC_surjective ι k x
  obtain ⟨z, rfl⟩ := cls_surjective ι k y
  refine congrArg (fun t => projC ι i (cls ι i t)) (show downZ ι h (downZ ι h' z) = downZ ι h'' z from ?_)
  apply Subtype.ext
  exact Prod.ext (funext fun σ => downT_trans ι (GeometricAdeles F) h h' h'' (z.val.1 σ))
    (downU_trans ι (GeometricAdeles F) h h' h'' z.val.2)

theorem downC_self (h : i ≤ i) (x : Coker ι i) : downC ι h x = x := by
  obtain ⟨y, rfl⟩ := projC_surjective ι i x
  obtain ⟨z, rfl⟩ := cls_surjective ι i y
  refine congrArg (fun t => projC ι i (cls ι i t)) (show downZ ι h z = z from ?_)
  apply Subtype.ext
  exact Prod.ext (funext fun σ => downT_self ι (GeometricAdeles F) h (z.val.1 σ))
    (downU_self ι (GeometricAdeles F) h z.val.2)

/-- Compact Hausdorff group topologies making all transitions continuous.
These topologies are independent of the discrete topology on cochains. -/
def CokernelCompactnessStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F)),
    ∃ t : ∀ i : Index F, TopologicalSpace (Coker ι i),
      letI : ∀ i : Index F, TopologicalSpace (Coker ι i) := t
      (∀ i, CompactSpace (Coker ι i)) ∧ (∀ i, T2Space (Coker ι i)) ∧
      (∀ i, IsTopologicalGroup (Coker ι i)) ∧
      ∀ (i j : Index F) (h : i ≤ j), Continuous (downC ι h)

/-- For each nonidentity class there is a character cocycle whose inflation
remains nonprincipal at every level from which the class lifts. -/
def CokernelDetectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i : Index F) (x : Coker ι i), x ≠ 1 →
    ∃ z : Gal(AlgebraicClosure F/F) → M ι i,
      Continuous z ∧ (∀ σ τ, z (σ * τ) = z σ + σ • z τ) ∧
      ∀ (j : Index F) (h : i ≤ j) (y : Coker ι j), downC ι h y = x →
        ¬ ∃ p : M ι j, ∀ σ, inflate ι h (z σ) = σ • p - p

/-- The two arithmetic inputs on the cokernel in the derived-limit comparison. -/
def CokernelArithmeticStatement : Prop :=
  CokernelCompactnessStatement.{u} ∧ CokernelDetectionStatement.{u}

/-- Inflation kills a detecting character, so a nonidentity class misses the
image of at least one refinement. -/
theorem exists_not_liftable (hd : CokernelDetectionStatement.{u})
    (x : Coker ι i) (hx : x ≠ 1) :
    ∃ (j : Index F) (h : i ≤ j), ∀ y : Coker ι j, downC ι h y ≠ x := by
  obtain ⟨z, hc, hz, h⟩ := hd F ι i x hx
  obtain ⟨j, hij, p, hp⟩ := exists_character_coboundary z hc hz
  exact ⟨j, hij, fun y he => h j hij y he ⟨p, hp⟩⟩

/-- The ordinary inverse limit vanishes under the detection hypothesis. -/
theorem compatible_eq_one (hd : CokernelDetectionStatement.{u}) (S : Tower F)
    (x : ∀ n, Coker ι (S.stage n))
    (hx : ∀ n, downC ι (S.mono (Nat.le_succ n)) (x (n + 1)) = x n) (n : ℕ) : x n = 1 := by
  have hmn (m : ℕ) (h : n ≤ m) : downC ι (S.mono h) (x m) = x n := by
    induction m, h using Nat.le_induction with
    | base => exact downC_self _ _
    | succ m h ih => rw [← downC_trans (S.mono h) (S.mono (Nat.le_succ m)), hx, ih]
  by_contra h
  obtain ⟨j, hij, hj⟩ := exists_not_liftable hd (x n) h
  obtain ⟨m, hm⟩ := S.covers j
  have hjk := Index.trans hm (S.mono (Nat.le_max_left m n))
  apply hj (downC ι hjk (x (max m n)))
  rw [downC_trans hij hjk (S.mono (Nat.le_max_right m n)), hmn _ (Nat.le_max_right m n)]

end Langlands.Endoscopy.Rigid.Global.LevelFirst
