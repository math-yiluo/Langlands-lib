import Langlands.Stabilization.Descent.DescentInvolution

/-! # Fixed roots and parities for a based involution -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

universe u v w

namespace BasedInvolution

variable {I : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [AddCommGroup N]
  {P : RootDatum I M N} {B : P.Base} {σ : Equiv.Perm I}

private lemma reflectLeft (i x y : I) :
    P.pairing (P.reflectionPerm i x) y = P.pairing x y - P.pairing x i * P.pairing i y := by
  change P.coroot' y (P.root _) = _
  rw [P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul, smul_eq_mul]
  rfl

private lemma reflectRight (i x y : I) :
    P.pairing x (P.reflectionPerm i y) = P.pairing x y - P.pairing x i * P.pairing i y := by
  rw [P.pairing_reflectionPerm, reflectLeft]

private lemma heightReflect (B : P.Base) (i x : I) :
    B.height (P.reflectionPerm i x) = B.height x - P.pairing x i * B.height i := by
  have e := P.reflection_apply_root i x
  rw [← P.root_reflectionPerm, sub_eq_add_neg, ← neg_smul] at e
  rw [B.height_add_zsmul e, Int.zsmul_eq_mul, neg_mul, sub_eq_add_neg]

private lemma pairingInt (i j : I) : P.pairingIn ℤ i j = P.pairing i j := by
  simpa using P.algebraMap_pairingIn ℤ i j

variable [Finite I] [P.IsReduced]

/-- Extend symmetry first against every simple root, then against every root. -/
private lemma symmetry (B : P.Base)
    (hs : ∀ i j : B.support, P.pairing i.val j.val = P.pairing j.val i.val) :
    ∀ x y, P.pairing x y = P.pairing y x := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have simple (x : I) : ∀ y ∈ B.support, P.pairing x y = P.pairing y x := by
    apply B.induction_reflect x
    · intro z hz y hy
      rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, hz y hy]
    · exact fun i hi j hj => hs ⟨i, hi⟩ ⟨j, hj⟩
    · intro z i hz hi y hy
      have hiy : P.pairing i y = P.pairing y i := hs ⟨i, hi⟩ ⟨y, hy⟩
      rw [reflectLeft, reflectRight, hz y hy, hz i hi, hiy, mul_comm]
  intro x y
  apply B.induction_reflect x (p := fun z => P.pairing z y = P.pairing y z)
  · intro z hz
    rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, hz]
  · exact fun i hi => (simple y i hi).symm
  · intro z i hz hi
    rw [reflectLeft, reflectRight, hz, simple z i hi, simple y i hi, mul_comm]

private lemma bounds (hs : ∀ x y, P.pairing x y = P.pairing y x) (x y : I) :
    -2 ≤ P.pairing x y ∧ P.pairing x y ≤ 2 := by
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed x y
  rw [pairingInt, pairingInt, hs y x] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

omit [P.IsReduced] in
private lemma mapReflect (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j) (i x : I) :
    σ (P.reflectionPerm i x) = P.reflectionPerm (σ i) (σ x) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have h (y : I) : P.pairing (σ (P.reflectionPerm i x)) y =
      P.pairing (P.reflectionPerm (σ i) (σ x)) y := by
    obtain ⟨z, rfl⟩ := σ.surjective y
    rw [hp, reflectLeft, reflectLeft, hp, hp, hp]
  exact (P.pairing_two_two_iff _ _).mp
    ⟨(h _).trans (P.pairing_same _), (h _).symm.trans (P.pairing_same _)⟩

private lemma heightMap (hb : ∀ i, σ i ∈ B.support ↔ i ∈ B.support)
    (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j) (x : I) :
    B.height (σ x) = B.height x := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have hs (i) (hi : i ∈ B.support) : B.height (σ i) = B.height i :=
    (B.height_one_of_mem_support ((hb i).mpr hi)).trans (B.height_one_of_mem_support hi).symm
  apply B.induction_reflect x
  · intro z hz
    rw [mapReflect hp, heightReflect, heightReflect, hp, hz]
  · exact hs
  · intro z i hz hi
    rw [mapReflect hp, heightReflect, heightReflect, hp, hz, hs i hi]

omit [Finite I] [P.IsReduced] in
private lemma commute {i j : I} (hij : P.pairing i j = 0) (hji : P.pairing j i = 0) (x : I) :
    P.reflectionPerm i (P.reflectionPerm j x) = P.reflectionPerm j (P.reflectionPerm i x) := by
  apply P.root.injective
  rw [P.root_reflectionPerm, P.reflection_apply_root, P.root_reflectionPerm j x,
    P.reflection_apply_root, P.root_reflectionPerm j, P.reflection_apply_root,
    P.root_reflectionPerm, P.reflection_apply_root, reflectLeft, reflectLeft, hij, hji,
    mul_zero, mul_zero, sub_zero, sub_zero]
  abel

omit [P.IsReduced] in
private lemma mapPair (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    {i : I} (hi : P.pairing i (σ i) = 0) (x : I) :
    σ (P.reflectionPerm (σ i) (P.reflectionPerm i x)) =
      P.reflectionPerm (σ i) (P.reflectionPerm i (σ x)) := by
  rw [mapReflect hp, mapReflect hp, hσ, commute hi ((hs _ _).trans hi)]

/-- When the two descents are adjacent, reflecting one simple root in the other
produces a root pairing to two with the original root. -/
private lemma adjacent (hs : ∀ x y, P.pairing x y = P.pairing y x)
    {i j x : I} (hi : P.pairing i x = 1) (hj : P.pairing j x = 1)
    (hij : P.pairing i j < 0) : P.root x = P.root i + P.root j := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have h := (bounds hs (P.reflectionPerm i j) x).2
  have e := reflectLeft (P := P) i j x
  rw [hj, hi, hs j i, mul_one] at e
  have he : P.pairing (P.reflectionPerm i j) x = 2 := by omega
  have hx := (P.pairing_two_two_iff _ _).mp ⟨he, (hs _ _).trans he⟩
  have hji : P.pairing j i = -1 := (hs _ _).trans (by omega)
  rw [← hx, P.root_reflectionPerm, P.reflection_apply_root, hji, neg_one_smul,
    sub_neg_eq_add, add_comm]

/-- Induction along the positive fixed roots. The steps use a single fixed
simple reflection or a commuting pair exchanged by the involution. -/
private lemma fixedInduction (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hb : ∀ i, σ i ∈ B.support ↔ i ∈ B.support)
    (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j) (p : I → Prop)
    (simple : ∀ i ∈ B.support, σ i = i → p i)
    (sum : ∀ x i, P.root x = P.root i + P.root (σ i) → p x)
    (single : ∀ i ∈ B.support, σ i = i → ∀ z, p z → p (P.reflectionPerm i z))
    (pair : ∀ i, P.pairing i (σ i) = 0 → ∀ z, σ z = z → p z →
      p (P.reflectionPerm (σ i) (P.reflectionPerm i z)))
    (neg : ∀ z, p z → p (P.reflectionPerm z z)) (x : I) (hx : σ x = x) : p x := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have pos (z : I) (hz : σ z = z) (hz' : B.IsPos z) : p z := by
    generalize hn : (B.height z).toNat = n
    induction n using Nat.strongRecOn generalizing z with
    | ind n ih =>
      obtain ⟨i, hi, hiz⟩ := hz'.exists_mem_support_pos_pairingIn
      rw [pairingInt] at hiz
      by_cases h : i = z
      · exact simple z (h ▸ hi) hz
      have hone : P.pairing i z = 1 := by
        have hne : P.pairing i z ≠ 2 := fun e =>
          h ((P.pairing_two_two_iff i z).mp ⟨e, (hs z i).trans e⟩)
        have := (bounds hs i z).2
        omega
      have ht : B.IsPos (P.reflectionPerm i z) := hz'.reflectionPerm hi (Ne.symm h)
      have he : B.height (P.reflectionPerm i z) = B.height z - 1 := by
        rw [heightReflect, hs z i, hone, B.height_one_of_mem_support hi, mul_one]
      by_cases hfix : σ i = i
      · have hft : σ (P.reflectionPerm i z) = P.reflectionPerm i z := by
          rw [mapReflect hp, hfix, hz]
        have hlt : (B.height (P.reflectionPerm i z)).toNat < n := by
          rw [B.isPos_iff] at ht
          omega
        simpa only [P.reflectionPerm_self] using
          single i hi hfix _ (ih _ hlt _ hft ht rfl)
      have hj := (hb i).mpr hi
      have hjz : P.pairing (σ i) z = 1 := by
        simpa only [hz, hone] using hp i z
      have hle := B.pairingIn_le_zero_of_ne (Ne.symm hfix) hi hj
      rw [pairingInt] at hle
      rcases hle.eq_or_lt with ho | ha
      · have hji : P.pairing (σ i) i = 0 := (hs _ _).trans ho
        have htj : P.pairing (P.reflectionPerm i z) (σ i) = 1 := by
          rw [reflectLeft, ho, mul_zero, sub_zero, hs, hjz]
        have hne : P.reflectionPerm i z ≠ σ i := by
          intro e
          rw [e, P.pairing_same] at htj
          contradiction
        have hu := ht.reflectionPerm hj hne
        have hfu : σ (P.reflectionPerm (σ i) (P.reflectionPerm i z)) =
            P.reflectionPerm (σ i) (P.reflectionPerm i z) := by
          rw [mapPair hs hσ hp ho, hz]
        have hlt : (B.height (P.reflectionPerm (σ i) (P.reflectionPerm i z))).toNat < n := by
          rw [B.isPos_iff] at ht
          rw [heightReflect, htj, B.height_one_of_mem_support hj, mul_one]
          omega
        have e := pair i ho _ hfu (ih _ hlt _ hfu hu rfl)
        rwa [commute ho hji, P.reflectionPerm_self, P.reflectionPerm_self] at e
      · exact sum z i (adjacent hs hone hjz ha)
  let := P.indexNeg
  rcases RootPairing.Base.IsPos.or_neg B x with h | h
  · exact pos x hx h
  · have hf : σ (-x) = -x := by
      change σ (P.reflectionPerm x x) = P.reflectionPerm x x
      rw [mapReflect hp, hx]
    have e : p (- -x) := neg _ (pos _ hf h)
    rwa [neg_neg] at e

private lemma fixedSum (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hb : ∀ i, σ i ∈ B.support ↔ i ∈ B.support)
    (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    (hm : ∀ i ∈ B.support, σ i ≠ i) (x : I) (hx : σ x = x) :
    ∃ y, P.root x = P.root y + P.root (σ y) := by
  refine fixedInduction hs hσ hb hp (fun z => ∃ y, P.root z = P.root y + P.root (σ y))
    (fun i hi e => (hm i hi e).elim) (fun _ i e => ⟨i, e⟩)
    (fun i hi e => (hm i hi e).elim) ?_ ?_ x hx
  · rintro i ho z _ ⟨y, hy⟩
    refine ⟨P.reflectionPerm (σ i) (P.reflectionPerm i y), ?_⟩
    simp only [mapPair hs hσ hp ho, P.root_reflectionPerm, hy, map_add]
  · rintro z ⟨y, hy⟩
    refine ⟨P.reflectionPerm y y, ?_⟩
    simp only [mapReflect hp, P.root_reflectionPerm, P.reflection_apply_self]
    rw [hy, neg_add]

/-- Against a fixed root, evenness on fixed simples extends to all fixed roots. -/
private lemma fixedEven (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hb : ∀ i, σ i ∈ B.support ↔ i ∈ B.support)
    (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    (y : I) (hy : σ y = y) (he : ∀ i ∈ B.support, σ i = i → Even (P.pairing i y))
    (x : I) (hx : σ x = x) : Even (P.pairing x y) := by
  have hey (i : I) : P.pairing (σ i) y = P.pairing i y := by simpa only [hy] using hp i y
  refine fixedInduction hs hσ hb hp (fun z => Even (P.pairing z y)) he ?_ ?_ ?_ ?_ x hx
  · intro z i h
    rw [RootPairing.pairing_eq_add_of_root_eq_add h, hey]
    exact ⟨_, rfl⟩
  · intro i hi hfi z hz
    rw [reflectLeft]
    exact hz.sub ((he i hi hfi).mul_left _)
  · intro i ho z hfz hz
    have hzi : P.pairing z (σ i) = P.pairing z i := by simpa only [hfz] using hp z i
    rw [reflectLeft, reflectLeft, reflectLeft, ho, mul_zero, sub_zero, hzi, hey,
      sub_sub]
    exact hz.sub ⟨_, rfl⟩
  · intro z hz
    rw [P.pairing_reflectionPerm_self_left]
    exact hz.neg

omit [Finite I] [P.IsReduced] in
private lemma twistedSymm (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    (x y : I) : P.pairing x (σ y) = P.pairing y (σ x) := by
  rw [hs, ← hp (σ y) x, hσ]

/-- The twisted diagonal changes by an even number under every simple reflection. -/
private lemma twistedEven (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    (ho : ∀ i ∈ B.support, σ i ≠ i → P.pairing i (σ i) = 0) (x : I) :
    Even (P.pairing x (σ x)) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  apply B.induction_reflect x (p := fun z => Even (P.pairing z (σ z)))
  · intro z hz
    rw [mapReflect hp, P.pairing_reflectionPerm_self_left,
      P.pairing_reflectionPerm_self_right, neg_neg]
    exact hz
  · intro i hi
    by_cases h : σ i = i
    · rw [h, P.pairing_same]
      exact even_two
    · rw [ho i hi h]
      exact Even.zero
  · intro z i hz hi
    rw [mapReflect hp]
    by_cases h : σ i = i
    · rw [h, P.pairing_reflectionPerm, P.reflectionPerm_self]
      exact hz
    · rw [reflectLeft, reflectRight, reflectRight, hp, ho i hi h, zero_mul, sub_zero,
        twistedSymm hs hσ hp i z, hs i z, mul_comm (P.pairing z i), sub_sub]
      exact hz.sub ⟨_, rfl⟩

private lemma movedOrthogonal (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hb : ∀ i, σ i ∈ B.support ↔ i ∈ B.support)
    (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    (ho : ∀ i ∈ B.support, σ i ≠ i → P.pairing i (σ i) = 0) (x : I) (hx : σ x ≠ x) :
    P.pairing x (σ x) = 0 := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have hne : P.pairing x (σ x) ≠ 2 := fun h =>
    hx ((P.pairing_two_two_iff _ _).mp ⟨(hs _ _).trans h, h⟩)
  have hneg : P.pairing x (σ x) ≠ -2 := by
    intro h
    have he := (P.pairing_neg_two_neg_two_iff _ _).mp ⟨(hs _ _).trans h, h⟩
    have e : σ x = P.reflectionPerm x x := P.root.injective (by
      rw [P.root_reflectionPerm, P.reflection_apply_self, he])
    have ht := heightMap hb hp x
    rw [e, heightReflect, P.pairing_same] at ht
    exact B.height_ne_zero x (by omega)
  obtain ⟨k, hk⟩ := twistedEven hs hσ hp ho x
  have := bounds hs x (σ x)
  omega

private lemma evenOrbitLeft (B : P.Base) (y : I)
    (he : ∀ i ∈ B.support, Even (P.pairing i y + P.pairing i (σ y))) (x : I) :
    Even (P.pairing x y + P.pairing x (σ y)) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  apply B.induction_reflect x
  · intro z hz
    rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_left, ← neg_add]
    exact hz.neg
  · exact he
  · intro z i hz hi
    rw [reflectLeft, reflectLeft, sub_add_sub_comm, ← mul_add]
    exact hz.sub ((he i hi).mul_left _)

private lemma evenOrbit (hs : ∀ x y, P.pairing x y = P.pairing y x)
    (hσ : Function.Involutive σ) (hp : ∀ i j, P.pairing (σ i) (σ j) = P.pairing i j)
    (ho : ∀ i ∈ B.support, σ i ≠ i → P.pairing i (σ i) = 0)
    (hu : ∀ i j, i ∈ B.support → j ∈ B.support → σ i ≠ i → σ j ≠ j → i = j ∨ σ i = j)
    (x y : I) : Even (P.pairing x y + P.pairing x (σ y)) := by
  refine evenOrbitLeft B y ?_ x
  intro i hi
  rw [hs i y, twistedSymm hs hσ hp i y]
  refine evenOrbitLeft B i ?_ y
  intro j hj
  by_cases h : σ i = i
  · rw [h]
    exact ⟨_, rfl⟩
  by_cases k : σ j = j
  · rw [twistedSymm hs hσ hp, k, hs i j]
    exact ⟨_, rfl⟩
  rcases hu i j hi hj h k with rfl | rfl
  · rw [P.pairing_same, ho i hi h, add_zero]
    exact even_two
  · rw [hs (σ i) i, ho i hi h, P.pairing_same, zero_add]
    exact even_two

end BasedInvolution

open BasedInvolution in
/-- Pairings, fixed roots and the parity restrictions for the three simple-orbit cases. -/
theorem descentInvolution : DescentInvolutionStatement.{u, v, w} := by
  intro I _ M N _ _ P _ B σ hsimple hσ hb hp
  have hs := symmetry B hsimple
  refine ⟨hs, fixedSum hs hσ hb hp, ?_, fun ho =>
    ⟨movedOrthogonal hs hσ hb hp ho, evenOrbit hs hσ hp ho⟩⟩
  intro hu x y hx hy
  refine fixedEven hs hσ hb hp y hy ?_ x hx
  intro i hi hfi
  rw [hs i y]
  refine fixedEven hs hσ hb hp i hfi ?_ y hy
  intro j hj hfj
  rw [hu j i hj hi hfj hfi, P.pairing_same]
  exact even_two

end Langlands.Stabilization.Descent
