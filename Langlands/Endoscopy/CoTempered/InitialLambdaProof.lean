import Langlands.Endoscopy.Parameter.BlockLambdaProof
import Langlands.Endoscopy.CoTempered.InitialLambda
import Langlands.Endoscopy.CoTempered.InitialSegmentsProof
import Langlands.Endoscopy.Parameter.BlockLambda
import Langlands.Correspondence.CharacterSumConverse

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u w
variable {W : Type w}

private def expandTwist (t : W × ℤ × ℕ) : Multiset (W × ℤ × ℕ) :=
  (Finset.univ : Finset (Fin t.2.2)).val.map fun k : Fin t.2.2 =>
    (t.1, expandedExponent t.2.1 t.2.2 k, 1)

private theorem split_weights (y : ℕ) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    (∑ k : Fin (y+1), f (2*y - 2*(k : ℕ))) + (∑ k : Fin (y+1), f (-2*(k : ℕ))) =
      f 0 + ∑ k : Fin (2*y+1), f (2*(y : ℤ) - 2*(k : ℕ)) := by
  rw [show 2*y+1 = y + (y+1) by omega, Fin.sum_univ_add (a := y) (b := y+1),
    Fin.sum_univ_castSucc (n := y)]
  simp only [Fin.val_last, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd, Nat.cast_add,
    sub_self]
  have he (i : ℕ) : 2*(y : ℤ) - 2*((y : ℤ) + i) = -2*(i : ℤ) := by ring
  simp_rw [he]
  ac_rfl

private theorem map_as_sum {I : Type*} [Fintype I] {Y : Type*} (f : I → Y) :
    Finset.univ.val.map f = ∑ i, ({f i} : Multiset Y) := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map f),
    Multiset.map_map]
  rfl

private theorem expand_pair (b : W) (y : ℕ) :
    (shiftedPair b y).bind expandTwist = initialStrings (removedPair b y) := by
  simp only [shiftedPair, removedPair, initialStrings, Multiset.insert_eq_cons,
    Multiset.cons_bind, Multiset.singleton_bind, expandTwist, expandedExponent,
    map_as_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  simpa only [Finset.univ_unique, Finset.sum_singleton, Fin.val_eq_zero, Nat.cast_zero,
    mul_zero, sub_zero, sub_self, add_sub_cancel_right, neg_add_cancel_left,
    show (y : ℤ) + (y + 1) - 1 = 2*y by ring, show ∀ i : ℕ, (0 : ℤ) - 2*i = -2*i by
      intro i; ring] using
    split_weights y (fun z => ({(b,z,1)} : Multiset (W × ℤ × ℕ)))

private theorem expand_sum (Y : W → ℕ) (A : Finset W) :
    (∑ c ∈ A, shiftedPair c (Y c)).bind expandTwist =
      initialStrings (∑ c ∈ A, removedPair c (Y c)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [initialStrings]
  | @insert b A hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Multiset.add_bind, expand_pair, ih]
    unfold initialStrings
    rw [Multiset.add_bind]

private theorem expand_twists [DecidableEq W] (φ : Multiset (W × ℕ)) (A : Finset W)
    (hp : ∀ b d, (b,1) ∈ φ → (b,d) ∈ φ → Odd d) (ha : A ⊆ initialEven φ) :
    (initialTwists φ A).bind expandTwist = initialStrings φ := by
  rw [initialTwists, Multiset.add_bind, Multiset.bind_map, expand_sum]
  have hz (t : W × ℕ) : expandTwist (zeroTwist t) =
      (Finset.univ : Finset (Fin t.2)).val.map
        (fun i : Fin t.2 => (t.1, (t.2 : ℤ) - 1 - 2 * (i : ℕ), 1)) := by
    simp only [zeroTwist, expandTwist, expandedExponent, zero_add]
    rfl
  simp_rw [hz]
  unfold initialStrings
  rw [← Multiset.add_bind, initialRest_add hp A ha]

private theorem expand_family {r : ℕ} (b : Fin r → W) (c : Fin r → ℤ) (d : Fin r → ℕ+) :
    (Finset.univ.val.map (fun i => (b i, c i, (d i : ℕ)))).bind expandTwist =
      Finset.univ.val.map (fun k : Σ i, Fin (d i) =>
        (b k.1, expandedExponent (c k.1) (d k.1) k.2, (1 : ℕ))) := by
  rw [Multiset.bind_map]
  change _ = Multiset.map _ (Finset.univ.val.bind (fun i : Fin r =>
    (Finset.univ : Finset (Fin (d i))).val.map (Sigma.mk i)))
  rw [Multiset.map_bind]
  apply Multiset.bind_congr
  intro i _
  rw [Multiset.map_map]
  rfl

theorem initialLambda_of_blocks (hL : BlockLambdaStatement.{u}) :
    InitialLambdaStatement.{u,w} := by
  intro W inst p hprime F E N χ χ' m ρ φ A hp ha hχ hχ'
  obtain ⟨r,b,c,d,e,g,hm,hg⟩ := hχ'
  obtain ⟨R,b',c',d',e',g',hm',hg'⟩ := hχ
  rw [← expand_twists φ A hp ha, hm, expand_family] at hm'
  obtain ⟨σ,hσ⟩ := exists_equiv_of_map_univ_eq hm'.symm
  have hb : b' = fun k => b (σ k).1 :=
    funext fun k => (congrArg Prod.fst (hσ k)).symm
  have hc : c' = fun k => expandedExponent (c (σ k).1) (d (σ k).1) (σ k).2 :=
    funext fun k => (congrArg (fun x => x.2.1) (hσ k)).symm
  have hd : d' = fun _ => 1 :=
    funext fun k => Subtype.ext (congrArg (fun x => x.2.2) (hσ k)).symm
  subst b' c' d'
  obtain ⟨G,hG⟩ := hL F E χ' χ (fun i => ρ (b i)) c d e g σ e' g' hg hg'
  refine ⟨G⁻¹, fun w => ?_⟩
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hG w, mul_assoc, mul_inv_cancel, mul_one]

theorem initialLambda : InitialLambdaStatement.{u,w} :=
  initialLambda_of_blocks blockLambda

end Langlands.Endoscopy.CoTempered
