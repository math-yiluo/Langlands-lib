import Langlands.Endoscopy.Classification.OrthogonalTests
import Langlands.Endoscopy.Classical.EvenOrthogonalNonsplitIwasawaProof
import Langlands.Endoscopy.Classical.EvenOrthogonalSeparatingPoints
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof

/-! # Proof of the criterion for exceptional identity subgroups -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField _root_.Matrix

universe u
local instance : NeZero (SplitBC.size .sp (0 + 1)) := ⟨by decide⟩

section Algebra
variable {F : Type u} [Field F] [CharZero F] (d : Fˣ)

private theorem not_commute {m : ℕ} (i : Fin m) : ¬ ∀ x y : points m d, x * y = y * x := by
  let v : Space m F := Pi.single (.inl (some i)) 1
  let w : Space m F := Pi.single (.inr (some i)) 1
  let y : Space m F := Pi.single (.inl none) 1
  have hv (x : Space m F) : form m d x v = x (.inr (some i)) := by
    change pairing m d x v = _
    simp [pairing, v, Pi.single_apply]
  have hw (x : Space m F) : form m d x w = x (.inl (some i)) := by
    change pairing m d x w = _
    simp [pairing, w, Pi.single_apply]
  have hy (x : Space m F) : form m d x y = 2 * x (.inl none) := by
    change pairing m d x y = _
    simp [pairing, y]
  obtain ⟨g,hg⟩ := Separation.shift_exists d v y (by rw [hv]; simp [v]) (by rw [hv]; simp [y])
  obtain ⟨k,hk⟩ := Separation.shift_exists d w y (by rw [hw]; simp [w]) (by rw [hw]; simp [y])
  intro hc
  have he : g * k = k * g := (Comparison.specialEquiv m d).injective (by rw [map_mul,map_mul,hc])
  have eq : g.val.val (k.val.val w) (.inl none) = k.val.val (g.val.val w) (.inl none) :=
    congrArg (fun z : special m d => z.val.val w (.inl none)) he
  rw [hg,hk,hk,hg] at eq
  norm_num [hv, hw, hy, v, w, y, Pi.single_apply] at eq

private theorem binary_form (x y : Coord 0 → F) : gramForm 0 d x y =
    2 * (x 0 * y 0 - d * x 1 * y 1) := by
  rw [gramForm_eq]
  simp only [halfPair, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, zero_add]
  rfl

private theorem binary_entries (g : points 0 d) :
    g.val.val 0 1 = d.val * g.val.val 1 0 ∧ g.val.val 1 1 = g.val.val 0 0 := by
  let A : Matrix (Fin 2) (Fin 2) F := g.val.val
  have hdet : A.det = 1 := by
    have hd := g.property.2
    change g.val.val.det = 1
    simpa [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply] using hd
  rw [Matrix.det_fin_two] at hdet
  have hi := (mem_ofForm_iff_gramForm d g.val).mp g.2.1
  have h₁ := hi (Pi.single 0 1) (Pi.single 0 1)
  have h₂ := hi (Pi.single 0 1) (Pi.single 1 1)
  simp only [binary_form, Matrix.mulVec_single, mul_one, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Coord 0) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Coord 0) ≠ 0 by decide), mul_zero, sub_zero,
    MulOpposite.op_one, one_smul] at h₁ h₂
  have hn : A 0 0 * A 0 0 - d.val * A 1 0 * A 1 0 = 1 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
    rw [mul_one]
    exact h₁
  have ho : A 0 0 * A 0 1 - d.val * A 1 0 * A 1 1 = 0 := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
    rw [mul_zero]
    exact h₂
  change A 0 1 = d.val * A 1 0 ∧ A 1 1 = A 0 0
  constructor
  · linear_combination A 0 0 * ho + d.val * A 1 0 * hdet - A 0 1 * hn
  · linear_combination A 0 0 * hdet + A 1 0 * ho - A 1 1 * hn

private theorem binary_commute (g k : points 0 d) : g * k = k * g := by
  apply Subtype.ext
  apply Units.ext
  change (g.val.val * k.val.val : Matrix (Fin 2) (Fin 2) F) = k.val.val * g.val.val
  obtain ⟨h₁,h₂⟩ := binary_entries d g
  obtain ⟨h₃,h₄⟩ := binary_entries d k
  let A : Matrix (Fin 2) (Fin 2) F := g.val.val
  let B : Matrix (Fin 2) (Fin 2) F := k.val.val
  change A 0 1 = d.val * A 1 0 at h₁
  change A 1 1 = A 0 0 at h₂
  change B 0 1 = d.val * B 1 0 at h₃
  change B 1 1 = B 0 0 at h₄
  change A * B = B * A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,h₁,h₂,h₃,h₄] <;> ring

end Algebra

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {d : F.Carrierˣ}

theorem binary_compact (hd : ∀ t : F.Carrier, t ^ 2 ≠ d.val) : CompactSpace (points 0 d) := by
  have hm (g : points 0 d) : g.val.val ∈ normEndomorphisms 0 d.val hd := by
    apply mem_normEndomorphisms.mpr
    intro x hx
    have he := (mem_ofForm_iff_gramForm d g.val).mp g.2.1 x x
    rw [gramForm_self, gramForm_self] at he
    simp only [halfPair, Nat.not_lt_zero, ite_false, Finset.sum_const_zero, zero_add] at he
    have hq := mul_left_cancel₀ two_ne_zero he
    apply mem_normVectors.mpr
    refine ⟨?_, ?_⟩
    · intro i hi hj
      exact False.elim (by revert hi hj; change i ≠ 0 → i ≠ 1 → False; revert i; decide)
    · simp only [normPlane, Set.mem_ofPred_eq, hq]
      exact (mem_normVectors.mp hx).2
  have hu : (normModel F 0 hd : Set (points 0 d)) = Set.univ := by
    exact Set.eq_univ_of_forall fun g => ⟨hm g, hm g⁻¹⟩
  exact ⟨hu ▸ isCompact_normModel F 0 hd⟩

theorem points_commute_iff (d : F.Carrierˣ) (m : ℕ) :
    (∀ x y : points m d, x * y = y * x) ↔ m = 0 := by
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  cases m with
  | zero => exact iff_of_true (binary_commute d) rfl
  | succ m => exact iff_of_false (not_commute d 0) (Nat.succ_ne_zero _)

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel

namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField

universe u v w i h o a g
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private theorem subgroup_not_two {H : LocalGroup.{g}} (h : ∀ x, x ∈ H.identity) :
    ¬ H.AbelianIndexTwo := by
  have hu : H.identity.toSubgroup = ⊤ := top_unique fun x _ => h x
  intro ha
  have he := ha.1
  rw [hu, Subgroup.index_top] at he
  contradiction

private theorem orthogonal_cases (G : Index (Quadratic (localWeilGroup F))) (H : LocalGroup.{g})
    (he : H.OrthogonalIdentity F G)
    (hconn : G.kind ≠ .evenO → ∀ x, x ∈ H.identity)
    (hindex : 0 < G.degree → H.identity.toSubgroup.index = G.kind.index) :
    (H.AbelianIndexTwo ↔ G.Binary) ∧
      (G.Binary → G ≠ binaryIndex F → IsCompact (H.identity : Set H.X)) := by
  by_cases hk : G.kind = .evenO
  · cases G with
    | oddSO | sp | unitary => contradiction
    | evenO n η hv =>
      cases n with
      | zero =>
        have : Subsingleton H.X := he
        have hs : ¬ H.AbelianIndexTwo := subgroup_not_two fun x => by
          rw [Subsingleton.elim x 1]
          exact H.identity.one_mem
        exact ⟨iff_of_false hs (fun h => by have := h.2; contradiction),
          fun h => by have := h.2; contradiction⟩
      | succ m =>
        obtain ⟨d,hd,⟨e⟩⟩ := he
        constructor
        · have hi := hindex (by simp [Index.degree])
          constructor
          · intro ha
            have hm := (points_commute_iff F d m).mp fun x y => e.injective (by
              rw [map_mul, map_mul]; exact ha.2 (e x) (e y))
            subst m
            exact ⟨rfl, rfl⟩
          · intro hb
            have hm : m = 0 := by
              have he' : 2 * (m + 1) = 2 := hb.2
              omega
            refine ⟨hi, fun x y => ?_⟩
            obtain ⟨x,rfl⟩ := e.surjective x
            obtain ⟨y,rfl⟩ := e.surjective y
            rw [← map_mul, ← map_mul, (points_commute_iff F d m).mpr hm x y]
        · intro hb hs
          have hm : m = 0 := by
            have he' : 2 * (m + 1) = 2 := hb.2
            omega
          subst m
          have hn : ∀ t : F.Carrier, t ^ 2 ≠ d.val := by
            intro t ht
            have hη := hd.mpr ⟨t,ht⟩
            subst η
            exact hs rfl
          have := binary_compact F hn
          have : CompactSpace H.identity.toSubgroup := e.toHomeomorph.compactSpace
          exact isCompact_iff_compactSpace.mpr inferInstance
  · have hn : ¬ G.Binary := fun hb => hk hb.1
    exact ⟨iff_of_false (subgroup_not_two (hconn hk)) hn, fun hb => (hn hb).elim⟩

theorem orthogonalTests : OrthogonalTestsStatement.{u,v,w,i,h,o,a} := by
  intro p _ F
  refine ⟨fun d => ⟨points_commute_iff F d, binary_compact F⟩, ?_⟩
  intro L G ψ B x H he
  have hk : B.C.kind (B.P x).group = G.kind := (B.kind _).trans (congrArg Index.kind (B.group_eq x))
  have hi (hg : 0 < G.degree) : H.identity.toSubgroup.index = G.kind.index := by
    rw [← hk]
    exact B.components _ (by rw [B.group_eq x]; exact hg)
  obtain ⟨ha,hc⟩ := orthogonal_cases F G H he (fun hn => B.Y.connected _ (hk ▸ hn)) hi
  refine ⟨ha,hc,fun ht hs => ⟨fun h => ht (mt ha.mpr h), fun h => ?_⟩⟩
  by_cases hq : G = binaryIndex F
  · obtain ⟨e,he⟩ := hs hq
    exact .inr ⟨hq,e,he⟩
  · exact .inl (hc (ha.mp h) hq)

end Langlands.Endoscopy.Classification
