import Langlands.Endoscopy.Tempered.RelativeWeightsStatement
import Langlands.Endoscopy.Generic.Sl2WeightsProof
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.SkewAdjoint

/-! # Matching defining and adjoint filtration steps under scalar restriction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix Module Generic
namespace RelativeWeights

variable {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι]
  {L : Submodule F (Matrix ι ι E)} (h : L)

private abbrev W (i : ℤ) := Module.End.eigenspace h.val.mulVecLin (i : E)
private abbrev Part {V : Type} [AddCommGroup V] [Module F V]
    (A : ℤ → Submodule F V) (s : Set ℤ) := ⨆ i : s, A i.val

private theorem split {V : Type} [AddCommGroup V] [Module F V]
    {A : ℤ → Submodule F V} (ht : (⨆ i, A i) = ⊤) (k : ℤ) (z : V) :
    ∃ u ∈ Part A (Set.Ici k), ∃ v ∈ Part A (Set.Iio k), u + v = z := by
  apply Submodule.mem_sup.mp
  suffices (⨆ i, A i) ≤ Part A (Set.Ici k) ⊔ Part A (Set.Iio k) from this (by rw [ht]; trivial)
  refine iSup_le fun i => ?_
  rcases le_or_gt k i with hi|hi
  · exact le_sup_of_le_left (le_iSup (fun j : Set.Ici k => A j.val) ⟨i,hi⟩)
  exact le_sup_of_le_right (le_iSup (fun j : Set.Iio k => A j.val) ⟨i,hi⟩)

private theorem maps {z : L} {a i : ℤ} (he : h.val * z.val - z.val * h.val = (a : F) • z.val)
    {v : ι → E} (hv : v ∈ W h i) : z.val *ᵥ v ∈ W h (i + a) := by
  have hj : h.val *ᵥ v = (i : E) • v := Module.End.mem_eigenspace_iff.mp hv
  rw [Int.cast_smul_eq_zsmul, ← Int.cast_smul_eq_zsmul E] at he
  apply Module.End.mem_eigenspace_iff.mpr
  change h.val *ᵥ (z.val *ᵥ v) = _
  rw [mulVec_mulVec, sub_eq_iff_eq_add.mp he, add_mulVec, smul_mulVec, ← mulVec_mulVec, hj,
    mulVec_smul, Int.cast_add, add_smul, add_comm]

private theorem homogeneous {z : L} {a k : ℤ} (ha : k ≤ a)
    (he : h.val * z.val - z.val * h.val = (a : F) • z.val) : z.val ∈ weightMaps (W h) k := by
  intro i u hu
  refine Submodule.iSup_induction _ (motive := fun v =>
    z.val *ᵥ v ∈ gradeAtLeast (W h) (i + k)) hu ?_ (by simp) ?_
  · intro j v hv
    have hd : W h (j.val + a) ≤ gradeAtLeast (W h) (i + k) :=
      le_iSup (fun r : {r : ℤ // i + k ≤ r} => W h r.val) ⟨j.val+a,add_le_add j.property ha⟩
    exact hd (maps h he hv)
  · intro v w hv hw
    rw [mulVec_add]
    exact Submodule.add_mem _ hv hw

variable {A : ℤ → Submodule F L}
  (ha : ∀ a : ℤ, ∀ z ∈ A a, h.val * z.val - z.val * h.val = (a : F) • z.val)
include ha

private theorem high (k : ℤ) (z : L) (hz : z ∈ Part A (Set.Ici k)) :
    z.val ∈ weightMaps (W h) k := by
  refine Submodule.iSup_induction _ (motive := fun u : L => u.val ∈ weightMaps (W h) k)
    hz ?_ (Submodule.zero_mem _) ?_
  · exact fun i u hu => homogeneous h i.property (ha _ _ hu)
  · exact fun _ _ hu hv => Submodule.add_mem _ hu hv

private theorem low (ht : (⨆ i, W h i) = ⊤) (hi : iSupIndep (W h))
    (k : ℤ) (z : L) (hz : z ∈ Part A (Set.Iio k)) (hk : z.val ∈ weightMaps (W h) k) : z = 0 := by
  apply Subtype.ext
  apply mulVec_injective
  funext u
  change z.val *ᵥ u = (0 : Matrix ι ι E) *ᵥ u
  rw [zero_mulVec]
  refine Submodule.iSup_induction _ (motive := fun v => z.val *ᵥ v = 0)
    (show u ∈ ⨆ i, W h i by rw [ht]; trivial) ?_ (mulVec_zero _) ?_
  · intro i v hv
    have hd : Disjoint (Part (W h) (Set.Ici (i+k))) (Part (W h) (Set.Iio (i+k))) := by
      unfold Part
      rw [iSup_subtype, iSup_subtype]
      exact hi.disjoint_biSup_biSup (Set.disjoint_left.mpr fun j h₁ h₂ => not_lt_of_ge (show i+k ≤ j from h₁) h₂)
    have hv' : W h i ≤ gradeAtLeast (W h) i :=
      le_iSup (fun r : {r : ℤ // i ≤ r} => W h r.val) ⟨i,le_rfl⟩
    apply Submodule.disjoint_def.mp hd _ (hk _ v (hv' hv))
    refine Submodule.iSup_induction _ (motive := fun y : L =>
      y.val *ᵥ v ∈ Part (W h) (Set.Iio (i+k))) hz ?_ (by simp) ?_
    · intro j y hy
      have hj : W h (i + j.val) ≤ Part (W h) (Set.Iio (i+k)) :=
        le_iSup (fun r : Set.Iio (i+k) => W h r.val) ⟨i+j.val,add_lt_add_right j.property i⟩
      exact hj (maps h (ha _ _ hy) hv)
    · intro y w hy hw
      rw [Submodule.coe_add, add_mulVec]
      exact Submodule.add_mem _ hy hw
  · intro v w hv hw
    rw [mulVec_add, hv, hw, zero_add]

private theorem step (ht : (⨆ i, W h i) = ⊤) (hi : iSupIndep (W h))
    (ht' : (⨆ i, A i) = ⊤) (k : ℤ) (z : L) :
    z.val ∈ weightMaps (W h) k ↔ z ∈ Part A (Set.Ici k) := by
  refine ⟨fun hz => ?_,high h ha k z⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := split ht' k z
  have he := (weightMaps (W h) k).sub_mem hz (high h ha k u hu)
  rw [Submodule.coe_add, add_sub_cancel_left] at he
  rw [low h ha ht hi k v hv he, add_zero]
  exact hu

variable [CharZero E]

private theorem orthogonal {s r : Set ℤ} (hs : ∀ a ∈ s, ∀ b ∈ r, a+b ≠ 0)
    (z : L) (hz : z ∈ Part A s) (y : L) (hy : y ∈ Part A r) : (z.val * y.val).trace = 0 := by
  refine Submodule.iSup_induction _ (motive := fun u : L => (u.val * y.val).trace = 0)
    hz ?_ (by simp) (by intros; simp_all only [Submodule.coe_add, add_mul, trace_add, add_zero])
  intro a u hu
  refine Submodule.iSup_induction _ (motive := fun v : L => (u.val * v.val).trace = 0)
    hy ?_ (by simp) (by intros; simp_all only [Submodule.coe_add, mul_add, trace_add, add_zero])
  intro b v hv
  have he := ha _ _ hu
  have hf := ha _ _ hv
  rw [Int.cast_smul_eq_zsmul, ← Int.cast_smul_eq_zsmul E] at he hf
  have hc : ((h.val * u.val - u.val * h.val) * v.val).trace =
      -(u.val * (h.val * v.val - v.val * h.val)).trace := by
    rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
      trace_mul_cycle u.val v.val h.val, neg_sub]
  rw [he, hf, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul, ← add_eq_zero_iff_eq_neg, ← add_mul, ← Int.cast_add] at hc
  exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr (hs _ a.property _ b.property))

private theorem duality (ht : (⨆ i, W h i) = ⊤) (hi : iSupIndep (W h))
    (ht' : (⨆ i, A i) = ⊤) (t : E →ₗ[F] F)
    (hn : ∀ z ∈ L, (∀ y ∈ L, t (z * y).trace = 0) → z = 0)
    (k : ℤ) (z : Matrix ι ι E) (hz : z ∈ L) : z ∈ weightMaps (W h) k ↔
      ∀ y ∈ L, y ∈ weightMaps (W h) (1 - k) → t (z * y).trace = 0 := by
  have hp (u : L) (hu : u ∈ Part A (Set.Ici k)) (v : L) (hv : v ∈ Part A (Set.Ici (1-k))) :
      t (u.val * v.val).trace = 0 := by
    rw [orthogonal h ha (fun a (ha : k ≤ a) b (hb : 1-k ≤ b) => by omega) u hu v hv, map_zero]
  constructor
  · exact fun hzk y hy hyk => hp ⟨z,hz⟩ ((step h ha ht hi ht' k _).mp hzk)
      ⟨y,hy⟩ ((step h ha ht hi ht' _ _).mp hyk)
  intro hz'
  obtain ⟨u,hu,v,hv,he⟩ := split ht' k (⟨z,hz⟩ : L)
  have he' : u.val + v.val = z := congrArg Subtype.val he
  have hv₀ : v.val = 0 := by
    apply hn _ v.property
    intro y hy
    obtain ⟨b,hb,c,hc,hy'⟩ := split ht' (1-k) (⟨y,hy⟩ : L)
    have hb' := hz' _ b.property (high h ha _ b hb)
    rw [← he', add_mul, trace_add, map_add, hp u hu b hb, zero_add] at hb'
    have hc' := orthogonal h ha (fun a (ha : a < k) d (hd : d < 1-k) => by omega) v hv c hc
    rw [← show b.val + c.val = y from congrArg Subtype.val hy', mul_add, trace_add, hc', add_zero]
    exact hb'
  rw [← he', hv₀, add_zero]
  exact high h ha k u hu

omit [CharZero E] in
private theorem lift (ht : (⨆ i, W h i) = ⊤) (hi : iSupIndep (W h))
    (ht' : (⨆ i, A i) = ⊤) (x : L) (D : Module.End F L)
    (hd : ∀ y : L, (D y).val = x.val * y.val - y.val * x.val)
    (hm : ∀ j : ℤ, -1 ≤ j → (A j).map D = A (j+2))
    (k : ℤ) (hk : 0 < k) (z : Matrix ι ι E) (hz : z ∈ L) (hzk : z ∈ weightMaps (W h) k) :
    ∃ y ∈ L, y ∈ weightMaps (W h) (k - 2) ∧ x.val * y - y * x.val = z := by
  have hl : Part A (Set.Ici k) ≤ (Part A (Set.Ici (k-2))).map D := by
    refine iSup_le fun i => ?_
    have hki : k ≤ i.val := i.property
    have he := hm (i.val - 2) (by omega)
    rw [sub_add_cancel] at he
    rw [← he]
    exact Submodule.map_mono (le_iSup (fun j : Set.Ici (k-2) => A j.val) ⟨i.val-2,by
      change k-2 ≤ i.val-2; omega⟩)
  obtain ⟨y,hy,he⟩ := hl ((step h ha ht hi ht' k ⟨z,hz⟩).mp hzk)
  exact ⟨y.val,y.property,high h ha _ y hy,(hd y).symm.trans (congrArg Subtype.val he)⟩

end RelativeWeights

open RelativeWeights
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1000000 in
/-- Apply the two weight decompositions for the same triple. -/
theorem relativeWeights : RelativeWeightsStatement := by
  intro F E ι _ _ _ _ _ _ _ L t hl hn x h f hx hxf hhx hhf W
  let M : Matrix ι ι E ≃ₐ[E] Module.End E (ι → E) := Matrix.toLinAlgEquiv'
  have h₁ : M x.val * M f.val - M f.val * M x.val = M h.val := by
    rw [← map_mul, ← map_mul, ← map_sub, hxf]
  have h₂ : M h.val * M x.val - M x.val * M h.val = (2 : E) • M x.val := by
    rw [← map_mul, ← map_mul, ← map_sub, hhx, two_smul, map_add, two_smul]
  have h₃ : M h.val * M f.val - M f.val * M h.val = -((2 : E) • M f.val) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhf, two_smul, map_neg, map_add, two_smul]
  obtain ⟨ht,hi,_⟩ := sl2Weights (M x.val) (M h.val) (M f.val) (hx.map M) h₁ h₂ h₃
  refine ⟨ht,hi,homogeneous h (a := 2) le_rfl (by simpa using hhx),?_⟩
  let B : LieSubalgebra F (Matrix ι ι E) := ⟨L,fun hu hv => hl _ hu _ hv⟩
  let X : B := ⟨x.val,x.property⟩
  let H : B := ⟨h.val,h.property⟩
  let Y : B := ⟨f.val,f.property⟩
  let D := LieAlgebra.ad F B
  have hnil : IsNilpotent (D X) := B.isNilpotent_ad_of_isNilpotent_ad
    (LieAlgebra.ad_nilpotent_of_nilpotent hx)
  have h₄ : D X * D Y - D Y * D X = D H := by
    rw [← Ring.lie_def, ← D.map_lie, show ⁅X,Y⁆ = H from Subtype.ext hxf]
  have h₅ : D H * D X - D X * D H = (2 : F) • D X := by
    rw [← Ring.lie_def, ← D.map_lie, show ⁅H,X⁆ = (2 : F) • X from Subtype.ext hhx, map_smul]
  have h₆ : D H * D Y - D Y * D H = -((2 : F) • D Y) := by
    rw [← Ring.lie_def, ← D.map_lie, show ⁅H,Y⁆ = -((2 : F) • Y) from Subtype.ext hhf,
      map_neg, map_smul]
  obtain ⟨ht',-, -,hm⟩ := sl2Weights (D X) (D H) (D Y) hnil h₄ h₅ h₆
  let A : ℤ → Submodule F L := fun j => (D H).eigenspace (j : F)
  have ha (j : ℤ) (z : L) (hz : z ∈ A j) : h.val * z.val - z.val * h.val = (j : F) • z.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hz)
  exact ⟨duality h ha ht hi ht' t hn, lift h ha ht hi ht' x (D X) (fun _ => rfl) hm⟩

end Langlands.Endoscopy.Tempered
