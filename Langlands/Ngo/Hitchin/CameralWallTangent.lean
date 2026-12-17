import Langlands.Ngo.ToralJacobianProof
import Langlands.Ngo.ToralPolynomialityProof
import Mathlib.Algebra.DualNumber

/-! # A complementary direction to the toral quotient at a general wall point -/

noncomputable section
open MvPolynomial RootPairing
namespace Langlands.Ngo.Hitchin.Wall

variable {k : Type*} [Field k]

private lemma supplement {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (d : V →ₗ[k] V) (h : V →ₗ[k] k) (inj : ∀ v, d v = 0 → h v = 0 → v = 0) :
    ∃ a : V, ∀ y : V, ∃ (c : k) (v : V), d v = y + c • a := by
  have hi : Function.Injective (h.domRestrict (LinearMap.ker d)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact Subtype.ext (inj v v.property hv)
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at hl
  let Q := LinearMap.range d
  have hq : Module.finrank k (V ⧸ Q) ≤ 1 := by
    have := d.finrank_range_add_finrank_ker
    have h' := Q.finrank_quotient_add_finrank
    unfold Q at *
    omega
  by_cases hn : Nontrivial (V ⧸ Q)
  · obtain ⟨w, hw⟩ := exists_ne (0 : V ⧸ Q)
    obtain ⟨a, rfl⟩ := Q.mkQ_surjective w
    refine ⟨a, fun y => ?_⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (Q.mkQ a) hw).mp
      (le_antisymm hq (Module.finrank_pos (R := k))) (-Q.mkQ y)
    have hm : y + c • a ∈ Q := by
      rw [← Q.ker_mkQ, LinearMap.mem_ker, map_add, map_smul, hc, add_neg_cancel]
    obtain ⟨v, hv⟩ := hm
    exact ⟨c, v, hv⟩
  · have := not_nontrivial_iff_subsingleton.mp hn
    refine ⟨0, fun y => ?_⟩
    have hm : y ∈ Q := by rw [← Q.ker_mkQ, LinearMap.mem_ker]; exact Subsingleton.elim _ _
    obtain ⟨v, hv⟩ := hm
    exact ⟨0, v, by simpa using hv⟩

section Coordinates
variable {R S n : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (e : MvPolynomial n k ≃ₐ[k] S) (x : S →ₐ[k] k)

def coordJet (v : n → k) : S →ₐ[k] DualNumber k :=
  (aeval (S₁ := DualNumber k) (fun i => (⟨x (e (X i)), v i⟩ : DualNumber k))).comp e.symm.toAlgHom

@[simp] lemma coordJet_X (v : n → k) (i : n) : coordJet e x v (e (X i)) = ⟨x (e (X i)), v i⟩ := by
  simp [coordJet]
  exact aeval_X (S₁ := DualNumber k) _ _

lemma ext_coord {T : Type*} [CommRing T] [Algebra k T] {f g : S →ₐ[k] T}
    (h : ∀ i, f (e (X i)) = g (e (X i))) : f = g := by
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := MvPolynomial.algHom_ext h
  ext s
  obtain ⟨p, rfl⟩ := e.surjective s
  exact DFunLike.congr_fun he p

@[simp] lemma coordJet_fst (v : n → k) (s : S) : (coordJet e x v s).fst = x s := by
  have he : (TrivSqZeroExt.fstHom k k k).comp (coordJet e x v) = x := by
    apply ext_coord e
    intro i
    rw [AlgHom.comp_apply, coordJet_X]
    rfl
  exact DFunLike.congr_fun he s

lemma coordJet_linear (s : S) : ∃ l : (n → k) →ₗ[k] k, ∀ v, l v = (coordJet e x v s).snd := by
  obtain ⟨p, rfl⟩ := e.surjective s
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun v => ?_⟩
    rw [show C c = algebraMap k _ c from rfl, e.commutes, AlgHom.commutes]
    rfl
  | add p q hp hq =>
    obtain ⟨l, hl⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨l + m, fun v => by simp [hl, hm]⟩
  | mul_X p i hp =>
    obtain ⟨l, hl⟩ := hp
    refine ⟨x (e p) • LinearMap.proj i + x (e (X i)) • l, fun v => ?_⟩
    rw [map_mul, map_mul, TrivSqZeroExt.snd_mul, coordJet_fst, coordJet_fst, coordJet_X]
    simp [hl, mul_comm]


/-- A tangent whose multiples, together with the directions lifted through `p`,
span the tangent space to the target. -/
def Supplement (p : R →ₐ[k] S) (x : S →ₐ[k] k) (t : R →ₐ[k] DualNumber k) : Prop :=
  (∀ r, (t r).fst = x (p r)) ∧ ∀ z : R →ₐ[k] DualNumber k,
    (∀ r, (z r).fst = x (p r)) → ∃ (c : k) (w : S →ₐ[k] DualNumber k),
      (∀ s, (w s).fst = x s) ∧ ∀ r, (w (p r)).snd = (z r).snd + c * (t r).snd

private lemma snd_ext {A : Type*} [CommRing A] [Algebra k A]
    (b : MvPolynomial n k ≃ₐ[k] A) (f g h : A →ₐ[k] DualNumber k) (c : k)
    (hg : ∀ r, (g r).fst = (f r).fst) (hh : ∀ r, (h r).fst = (f r).fst)
    (he : ∀ i, (f (b (X i))).snd = (g (b (X i))).snd + c * (h (b (X i))).snd) :
    ∀ r, (f r).snd = (g r).snd + c * (h r).snd := by
  intro r
  obtain ⟨p, rfl⟩ := b.surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show C a = algebraMap k _ a from rfl, b.commutes, f.commutes, g.commutes, h.commutes]
    change (0 : k) = 0 + c * 0
    simp
  | add p q hp hq => simp only [map_add, TrivSqZeroExt.snd_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul, hg, hh, hp, he]
    ring

set_option maxHeartbeats 600000 in
include e in
lemma exists_supplement [Finite n] (a : S) (b : MvPolynomial n k ≃ₐ[k] R) (p : R →ₐ[k] S)
    (inj : ∀ w : S →ₐ[k] DualNumber k, (∀ s, (w s).fst = x s) →
      (∀ r, (w (p r)).snd = 0) → (w a).snd = 0 → ∀ s, (w s).snd = 0) :
    ∃ t, Supplement p x t := by
  choose l hl using coordJet_linear e x
  let d := LinearMap.pi (fun i => l (p (b (X i))))
  have hi (v : n → k) (hd : d v = 0) (ha : l a v = 0) : v = 0 := by
    let w := coordJet e x v
    let g := (TrivSqZeroExt.inlAlgHom k k k).comp (x.comp p)
    have he : w.comp p = g := by
      apply ext_coord b
      intro i
      apply TrivSqZeroExt.ext
      · exact coordJet_fst e x v (p (b (X i)))
      · exact (hl (p (b (X i))) v).symm.trans (congrFun hd i)
    have hv := inj w (coordJet_fst _ _ _) (fun r => by
      change ((w.comp p) r).snd = _
      rw [he]; rfl) ((hl _ v).symm.trans ha)
    funext i
    simpa [w] using hv (e (X i))
  obtain ⟨v, hv⟩ := supplement d (l a) hi
  let t := coordJet b (x.comp p) v
  refine ⟨t, coordJet_fst _ _ _, fun z hz => ?_⟩
  obtain ⟨c, u, hu⟩ := hv (fun i => (z (b (X i))).snd)
  let w := coordJet e x u
  refine ⟨c, w, coordJet_fst _ _ _, snd_ext b (w.comp p) z t c
    (fun r => (hz r).trans (coordJet_fst e x u _).symm)
    (fun r => (coordJet_fst b (x.comp p) v r).trans (coordJet_fst e x u _).symm) ?_⟩
  intro i
  rw [show t = coordJet b (x.comp p) v from rfl, coordJet_X]
  exact (hl (p (b (X i))) u).symm.trans (congrFun hu i)

end Coordinates
open ToralWeyl
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  {P : RootDatum ι M N}

local notation "S" => toralAlgebra k M

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N] in
/-- The linear function defining a wall detects any tangent killed by the
quotient at a point with just the corresponding inertia. -/
private lemma detects [Finite P.weylGroup] (i : ι)
    (hu : IsUnit (Nat.card P.weylGroup : S)) (x : S →ₐ[k] k)
    (hI : ∀ g : P.weylGroup, (∀ s : S, g • s - s ∈ RingHom.ker x.toRingHom) ↔
      g = 1 ∨ g = weylGroup.ofIdx P i)
    (w : S →ₐ[k] DualNumber k) (hw : ∀ s, (w s).fst = x s)
    (h0 : ∀ r : toralInvariants k P, (w r.val).snd = 0)
    (ha : (w (toralLinear k (P.root i))).snd = 0) : ∀ s, (w s).snd = 0 := by
  classical
  let := Fintype.ofFinite P.weylGroup
  let := x.toRingHom.toModule
  let d : S →+ k := {
    toFun := fun s => (w s).snd
    map_zero' := by simp
    map_add' := by intros; simp }
  have hd (s t : S) : d (s*t) = s • d t + t • d s := by
    change (w (s*t)).snd = x s * (w t).snd + x t * (w s).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hw, hw]
    simp [mul_comm]
  have ht (s : S) : (∑ g : P.weylGroup, d (g • s)) ∈ (⊥ : Submodule S k) := by
    rw [← map_sum]
    apply h0 ⟨_, ?_⟩
    intro g
    change g • (∑ w : P.weylGroup, w • s) = ∑ w : P.weylGroup, w • s
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun w => (mul_smul g w s).symm)
  let r := weylGroup.ofIdx P i
  let H : Finset P.weylGroup := {1, r}
  have h2 := two_unit k P i hu
  have : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hb, he⟩ := GradientInterpolation.interpolate d _ hd (by change (w 1).snd = 0; simp)
    ht (RingHom.ker x.toRingHom) H (by
      intro g
      simp only [H, Finset.mem_insert, Finset.mem_singleton]
      exact (hI g).symm)
    (by simpa [H, r, Ne.symm (reflection_ne P i)] using h2)
  have hh (s : S) (hs : r • s = s) : d s = 0 := by
    have hd' : x b * d s = 0 := he s (by
      intro g hg
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact one_smul _ _
      · exact hs)
    exact (mul_eq_zero.mp hd').resolve_left hb
  have eq : w = (TrivSqZeroExt.inlAlgHom k k k).comp x := by
    apply toralAlgHom_ext
    intro m
    apply TrivSqZeroExt.ext
    · exact hw _
    let y := toralLinear k m
    have h := hh (y + r • y) (by
      rw [smul_add, ← mul_smul, ← sq, show r ^ 2 = 1 from reflection_sq P i, one_smul, add_comm])
    have h' : r • y = y - (P.coroot' i m) • toralLinear k (P.root i) := by
      change toralAction k P r (toralLinear k m) = _
      rw [toralAction_linear, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        reflection_apply]
      change toralLinearMap k M _ = _
      rw [map_sub, map_zsmul]
      rfl
    rw [h', map_add, map_sub, map_zsmul, show d (toralLinear k (P.root i)) = 0 from ha,
      smul_zero, sub_zero, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by simpa [← one_add_one_eq_two] using (h2.map x).ne_zero)
  rw [eq]
  exact fun _ => rfl

/-- On a dense principal open in each reflection hyperplane, one tangent
suffices to supplement the image of the differential of the quotient. -/
lemma wall_supplement [Finite ι] [P.IsReduced] (b : P.Base) (h : GoodCharacteristic k b)
    (i : ι) : ∃ d : S, ¬toralLinear k (P.root i) ∣ d ∧ ∀ x : S →ₐ[k] k,
      x (toralLinear k (P.root i)) = 0 → x d ≠ 0 →
      ∃ t, Supplement (toralInvariants k P).val x t := by
  classical
  obtain ⟨hf, hu⟩ := weylOrderUnit k ι M N P b h
  obtain ⟨ha, hs⟩ := toralRootPrime k ι M N P b h
  have hw := toralWeylFree k ι M N P b h
  have hunit : IsUnit (Nat.card P.weylGroup : S) := by
    simpa using hu.map (algebraMap k S)
  let := faithful k P (fun i => (ha i).ne_zero) hw
  let := Fintype.ofFinite P.weylGroup
  let a := toralLinear k (P.root i)
  have hi := inertia k P i (ha i).ne_zero hunit (fun j => (hs i j).mp)
  have aux (g : P.weylGroup) : ∃ d : S, ¬ a ∣ d ∧
      (∀ x : S →ₐ[k] k, (∀ s : S, g • s - s ∈ RingHom.ker x.toRingHom) →
        x d ≠ 0 → g = 1 ∨ g = weylGroup.ofIdx P i) := by
    by_cases hg : g = 1 ∨ g = weylGroup.ofIdx P i
    · exact ⟨1, (ha i).not_dvd_one, fun _ _ _ => hg⟩
    obtain ⟨s, h'⟩ := not_forall.mp (mt (hi g).mp hg)
    exact ⟨_, h', fun _ hx hn => (hn (hx s)).elim⟩
  choose d hd hfix using aux
  refine ⟨∏ g, d g, ?_, ?_⟩
  · intro h'
    obtain ⟨g, _, hg⟩ := ((ha i).dvd_finsetProd_iff d).mp h'
    exact hd g hg
  intro x hx h'
  rw [map_prod, Finset.prod_ne_zero_iff] at h'
  have hI (g : P.weylGroup) : (∀ s : S, g • s - s ∈ RingHom.ker x.toRingHom) ↔
      g = 1 ∨ g = weylGroup.ofIdx P i := by
    refine ⟨fun hg => hfix g x hg (h' g (Finset.mem_univ _)), fun hg s => ?_⟩
    obtain ⟨w, hw⟩ := (hi g).mpr hg s
    change x (g • s - s) = 0
    rw [hw, map_mul, hx, zero_mul]
  obtain ⟨F⟩ := toralPolynomiality k ι M N P b h
  exact exists_supplement (toralCoordinates k (Module.finBasis ℤ M)).symm x a F.equiv
    (toralInvariants k P).val (detects i hunit x hI)

end Langlands.Ngo.Hitchin.Wall
