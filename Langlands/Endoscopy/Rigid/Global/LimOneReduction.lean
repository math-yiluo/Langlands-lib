import Langlands.Endoscopy.Rigid.Global.LevelFirstKernel
import Langlands.Endoscopy.Rigid.Global.LevelFirstCokernel

/-! # Reduction of the first derived limit comparison to the degree-one cokernel

The diagram chase uses compactness twice, first on finite fibres and then on
the cokernels. In the surjectivity argument we adjust cocycle representatives
by a recursively chosen family of adelic zero-cochains.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.LevelFirst

open Galois Resolution AdelicComplex

universe u v

/-- An inverse sequence of nonempty compact Hausdorff spaces has a thread. -/
theorem exists_compatible (X : ℕ → Type v) [∀ n, TopologicalSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)]
    (f : ∀ n, X (n + 1) → X n) (hf : ∀ n, Continuous (f n)) :
    ∃ x : ∀ n, X n, ∀ n, x n = f n (x (n + 1)) := by
  let P (n : ℕ) : Set (∀ i, X i) := {x | x n = f n (x (n + 1))}
  let T (k : ℕ) := ⋂ (n : ℕ) (_ : n < k), P n
  have closed (k : ℕ) : IsClosed (T k) := isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply n) ((hf n).comp (continuous_apply (n + 1)))
  have mono {k l : ℕ} (h : k ≤ l) : T l ⊆ T k := by
    intro x hx
    simp only [T, Set.mem_iInter] at hx ⊢
    exact fun n hn => hx n (lt_of_lt_of_le hn h)
  have dir : Directed (· ⊇ ·) T := fun k l =>
    ⟨max k l, mono (le_max_left _ _), mono (le_max_right _ _)⟩
  let w : ℕ → ∀ n, X n := Nat.rec (motive := fun _ => ∀ n, X n)
    (fun _ => Classical.arbitrary _) (fun _ x n => f n (x (n + 1)))
  have ne (k : ℕ) : (T k).Nonempty := by
    refine ⟨fun n => w (k - n) n, ?_⟩
    simp only [T, Set.mem_iInter]
    intro n hn
    change w (k - n) n = f n (w (k - (n + 1)) (n + 1))
    rw [show k - n = k - (n + 1) + 1 by omega]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T dir ne (fun k => (closed k).isCompact) closed
  simp only [T, Set.mem_iInter] at hx
  exact ⟨x, fun n => hx (n + 1) n (Nat.lt_succ_self n)⟩

/-- For finite fibres use the discrete topology. -/
theorem exists_compatible_finite (X : ℕ → Type v) [∀ n, Nonempty (X n)] [∀ n, Finite (X n)]
    (f : ∀ n, X (n + 1) → X n) :
    ∃ x : ∀ n, X n, ∀ n, x n = f n (x (n + 1)) := by
  let : ∀ n, TopologicalSpace (X n) := fun _ => ⊥
  let : ∀ n, DiscreteTopology (X n) := fun _ => ⟨rfl⟩
  exact exists_compatible X f fun _ => continuous_of_discreteTopology

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}

/-- The set of global cocycles representing a fixed adelic class is finite. -/
theorem finite_fibre (x : adelicH ι i) (p : globalZ ι i) (hp : compare ι i p = x) :
    Finite {z : globalZ ι i // compare ι i z = x} := by
  let := finite_ker ι i
  let f : {z : globalZ ι i // compare ι i z = x} → (compare ι i).ker := fun z =>
    ⟨z.val / p, by rw [MonoidHom.mem_ker, map_div, hp, z.property, div_self']⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (div_left_inj.mp (congrArg Subtype.val e))

/-- Lift a successor boundary of adelic classes to one of actual global cocycles. -/
theorem lift_global_boundary (hd : CokernelDetectionStatement.{u}) (S : Tower F)
    (d : ∀ n, globalZ ι (S.stage n)) (x : ∀ n, adelicH ι (S.stage n))
    (hx : ∀ n, x n = compare ι _ (d n) * downH ι (S.mono (Nat.le_succ n)) (x (n + 1))) :
    ∃ z : ∀ n, globalZ ι (S.stage n),
      ∀ n, z n = d n * downGlobal ι (S.mono (Nat.le_succ n)) (z (n + 1)) := by
  have hc (n : ℕ) : downC ι (S.mono (Nat.le_succ n)) (projC ι _ (x (n + 1))) =
      projC ι _ (x n) := by
    have h : projC ι _ (compare ι _ (d n)) = 1 := (projC_eq_one _ _ _).mpr ⟨_, rfl⟩
    rw [downC_projC, hx n, map_mul, h]
    exact (one_mul (projC ι _ (downH ι (S.mono (Nat.le_succ n)) (x (n + 1))))).symm
  have ex (n : ℕ) := (projC_eq_one ι _ (x n)).mp
    (compatible_eq_one hd S (fun m => projC ι _ (x m)) hc n)
  let X (n : ℕ) := {z : globalZ ι (S.stage n) // compare ι _ z = x n}
  let : ∀ n, Nonempty (X n) := fun n => ⟨⟨_, (ex n).choose_spec⟩⟩
  let : ∀ n, Finite (X n) := fun n => finite_fibre _ _ (ex n).choose_spec
  let f (n : ℕ) (z : X (n + 1)) : X n :=
    ⟨d n * downGlobal ι (S.mono (Nat.le_succ n)) z.val, by
      rw [map_mul, ← downH_compare, z.property, ← hx]⟩
  obtain ⟨z, hz⟩ := exists_compatible_finite X f
  exact ⟨fun n => (z n).val, fun n => congrArg Subtype.val (hz n)⟩

theorem injectivity_of_detection (hd : CokernelDetectionStatement.{u}) :
    LimOneInjectivityStatement.{u} := by
  intro F _ _ ι S _ δ E hδ hcross ht hu
  let d (n : ℕ) : globalZ ι (S.stage n) := ⟨δ n, hδ n, hcross n⟩
  have he (n : ℕ) : ofCocycle (E n) = embedZ ι _ (d n) *
      downZ ι (S.mono (Nat.le_succ n)) (ofCocycle (E (n + 1))) := by
    apply Subtype.ext
    refine Prod.ext (funext (ht n)) ?_
    exact (hu n).symm.trans (one_mul _).symm
  obtain ⟨z, hz⟩ := lift_global_boundary hd S d (fun n => cls ι _ (ofCocycle (E n)))
    (fun n => by rw [he n, map_mul]; rfl)
  refine ⟨fun n => (z n).val, fun _ => 1, fun n => (z n).property.1,
    fun n => (z n).property.2, fun n σ => ?_⟩
  have e : (z n).val σ = δ n σ *
      LevelPoints.transition ι (AlgebraicClosure F) (S.mono (Nat.le_succ n)) ((z (n + 1)).val σ) :=
    congrArg (fun w : globalZ ι (S.stage n) => w.val σ) (hz n)
  dsimp only
  rw [smul_one, mul_one, mul_one, e, mul_inv_cancel_right]

/-- Twisted inverse-limit equations on the cokernels. -/
theorem coker_boundary (hc : CokernelCompactnessStatement.{u}) (S : Tower F)
    (b : ∀ n, Coker ι (S.stage n)) :
    ∃ x : ∀ n, Coker ι (S.stage n),
      ∀ n, x n = b n * downC ι (S.mono (Nat.le_succ n)) (x (n + 1)) := by
  obtain ⟨t, hcomp, ht, hgrp, hdown⟩ := hc F ι
  let : ∀ i, TopologicalSpace (Coker ι i) := t
  let : ∀ i, CompactSpace (Coker ι i) := hcomp
  let : ∀ i, T2Space (Coker ι i) := ht
  let : ∀ i, IsTopologicalGroup (Coker ι i) := hgrp
  exact exists_compatible (fun n => Coker ι (S.stage n))
    (fun n x => b n * downC ι (S.mono (Nat.le_succ n)) x)
    (fun n => continuous_const.mul (hdown _ _ _))

/-- The difference map on sequences of adelic zero-cochains is onto. -/
theorem zero_cochain_boundary (S : Tower F) (a : ∀ n, AdelicT ι (S.stage n)) :
    ∃ r : ∀ n, AdelicT ι (S.stage n),
      ∀ n, r n = a n * downT ι (GeometricAdeles F) (S.mono (Nat.le_succ n)) (r (n + 1)) := by
  let step (n : ℕ) (t : AdelicT ι (S.stage n)) :=
    (downT_surjective ι (GeometricAdeles F) (S.mono (Nat.le_succ n)) ((a n)⁻¹ * t)).choose
  let r : ∀ n, AdelicT ι (S.stage n) := Nat.rec (motive := fun n => AdelicT ι (S.stage n)) 1 step
  refine ⟨r, fun n => ?_⟩
  have e : downT ι (GeometricAdeles F) (S.mono (Nat.le_succ n)) (r (n + 1)) =
      (a n)⁻¹ * r n := (downT_surjective ι (GeometricAdeles F) (S.mono (Nat.le_succ n)) _).choose_spec
  rw [e, mul_inv_cancel_left]

/-- A cocycle whose cokernel image vanishes is the product of a global image
and an actual total coboundary. -/
theorem exists_global_mul_boundary (t : adelicZ ι i) (h : projC ι i (cls ι i t) = 1) :
    ∃ z : globalZ ι i, ∃ a : AdelicT ι i, t = embedZ ι i z * boundary ι i a := by
  obtain ⟨z, hz⟩ := (projC_eq_one _ _ _).mp h
  obtain ⟨a, ha⟩ := (cls_eq t (embedZ ι i z)).mp hz.symm
  exact ⟨z, a, by rw [ha, mul_comm, div_mul_cancel]⟩

/-- Lift a solution on the cokernels, absorbing the discrepancy of representatives
by total coboundaries. -/
theorem lift_adelic_boundary (hc : CokernelCompactnessStatement.{u}) (S : Tower F)
    (L : ∀ n, adelicZ ι (S.stage n)) :
    ∃ (z : ∀ n, globalZ ι (S.stage n)) (E : ∀ n, adelicZ ι (S.stage n)),
      ∀ n, L n = embedZ ι _ (z n) * E n / downZ ι (S.mono (Nat.le_succ n)) (E (n + 1)) := by
  obtain ⟨x, hx⟩ := coker_boundary hc S (fun n => projC ι _ (cls ι _ (L n)))
  choose y hy using fun n => projC_surjective ι _ (x n)
  choose w hw using fun n => cls_surjective ι _ (y n)
  let t (n : ℕ) := L n * downZ ι (S.mono (Nat.le_succ n)) (w (n + 1)) / w n
  have ht (n : ℕ) : projC ι _ (cls ι _ (t n)) = 1 := by
    unfold t
    rw [map_div, map_mul, ← downH_cls, hw, hw, map_div,
      map_mul, ← downC_projC, hy, hy, ← hx, div_self']
  choose z a ha using fun n => exists_global_mul_boundary (t n) (ht n)
  obtain ⟨r, hr⟩ := zero_cochain_boundary S a
  refine ⟨z, fun n => w n * boundary ι _ (r n), fun n => ?_⟩
  have he := div_eq_iff_eq_mul.mp (ha n)
  dsimp only
  symm
  apply div_eq_iff_eq_mul.mpr
  symm
  rw [map_mul, downZ_boundary, hr n, map_mul, ← mul_assoc, he]
  ac_rfl

theorem surjectivity_of_compactness (hc : CokernelCompactnessStatement.{u}) :
    LimOneSurjectivityStatement.{u} := by
  intro F _ _ ι S _ L
  obtain ⟨z, E, h⟩ := lift_adelic_boundary hc S (fun n => ofCocycle (L n))
  refine ⟨fun n => (z n).val, fun n => toCocycle (E n), fun n => (z n).property.1,
    fun n => (z n).property.2, fun n σ => ?_, fun n => ?_⟩
  · exact congrArg (fun w : adelicZ ι (S.stage n) => w.val.1 σ) (h n)
  · have e := congrArg (fun w : adelicZ ι (S.stage n) => w.val.2) (h n)
    change (L n).u = 1 * (toCocycle (E n)).u /
      ((toCocycle (E (n + 1))).down (S.mono (Nat.le_succ n))).u at e
    rwa [one_mul] at e

/-- The first derived-limit comparison follows from compactness and detection
for the cokernel of the principal map in degree one. -/
def LimOneReductionStatement : Prop :=
  CokernelArithmeticStatement.{u} → LimOneComparisonStatement.{u}

theorem limOneReduction : LimOneReductionStatement.{u} := fun h =>
  ⟨injectivity_of_detection h.2, surjectivity_of_compactness h.1⟩

end Langlands.Endoscopy.Rigid.Global.LevelFirst
