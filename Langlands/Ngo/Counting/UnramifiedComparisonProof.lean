import Langlands.Ngo.Counting.UnramifiedComparison
import Langlands.Ngo.Counting.CyclicCocycleProof

namespace Langlands.Ngo.Counting

open Function GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {A : Type v} [CommGroup A]
  [MulDistribMulAction Γ A]

private def change (z : Cocycle Γ A) (b : A) : Cocycle Γ A :=
  ⟨fun g => b⁻¹ * z.val g * (g • b), fun g k => by
    dsimp only
    rw [z.property, mul_smul, smul_mul', smul_mul', smul_inv']
    group⟩

private lemma corrected (I : Subgroup Γ)
    (ha : ∀ a : A, IsLocallyConstant (fun γ : Γ => γ • a))
    (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) (b : A)
    (hb : ∀ i : I, z.val i.val = b * (i.val • b)⁻¹) :
    IsLocallyConstant (change z b).val ∧ (∀ i : I, (change z b).val i.val = 1) ∧
      Quotient.mk (cohomologySetoid Γ A) (change z b) = Quotient.mk _ z := by
  refine ⟨((IsLocallyConstant.const b⁻¹).mul hz).mul (ha b), ?_,
    Eq.symm (Quotient.sound ⟨b, fun _ => rfl⟩)⟩
  intro i
  change b⁻¹ * z.val i.val * (i.val • b) = 1
  rw [hb]
  group

private def Represents (I : Subgroup Γ) (F : Γ) (x : LocallyConstantH1 Γ A)
    (a : fixedGroup I A) : Prop :=
  ∃ z : Cocycle Γ A, IsLocallyConstant z.val ∧ (∀ i : I, z.val i.val = 1) ∧
    Quotient.mk (cohomologySetoid Γ A) z = x.val ∧ z.val F = a.val

private lemma represents_mul {I : Subgroup Γ} {F : Γ} {x y : LocallyConstantH1 Γ A}
    {a b : fixedGroup I A} (hx : Represents I F x a) (hy : Represents I F y b) :
    Represents I F (x*y) (a*b) := by
  obtain ⟨z, hz, hi, he, hf⟩ := hx
  obtain ⟨t, ht, hk, hd, hg⟩ := hy
  refine ⟨mulCocycle z t, hz.mul ht, fun i => ?_, ?_, ?_⟩
  · change z.val i.val * t.val i.val = 1
    rw [hi, hk, mul_one]
  · exact congrArg₂ (· * ·) he hd
  · exact congrArg₂ (· * ·) hf hg

private lemma represents_same {I : Subgroup Γ} {F : Γ} {x : LocallyConstantH1 Γ A}
    {a b : fixedGroup I A} (hx : Represents I F x a) (hy : Represents I F x b)
    (ρ : fixedGroup I A ≃* fixedGroup I A) (hr : ∀ d, (ρ d).val = F • d.val) :
    ∃ d, b = d⁻¹ * a * ρ d := by
  obtain ⟨z, -, hi, he, hf⟩ := hx
  obtain ⟨t, -, hk, hd, hg⟩ := hy
  obtain ⟨d, h⟩ := Quotient.exact (he.trans hd.symm)
  have hm : d ∈ fixedGroup I A := by
    intro i
    have e := h i.val
    rw [hi, hk, mul_one, eq_comm, inv_mul_eq_one] at e
    exact e.symm
  refine ⟨⟨d, hm⟩, Subtype.ext ?_⟩
  change b.val = d⁻¹ * a.val * (ρ ⟨d, hm⟩).val
  rw [hr, ← hf, ← hg]
  exact h F

private lemma represents_trivial [IsTopologicalGroup Γ] [CompactSpace Γ] (I : Subgroup Γ)
    [I.Normal] (F : Γ) (hF : IsFrobeniusLift I F)
    (ha : ∀ a : A, IsLocallyConstant (fun γ : Γ => γ • a))
    {x : LocallyConstantH1 Γ A} {a : fixedGroup I A} (hx : Represents I F x a)
    (b : fixedGroup I A) (he : a.val = b.val * (F • b.val)⁻¹) : x = 1 := by
  obtain ⟨z, hz, hi, hc, hf⟩ := hx
  have hb : ∀ i : I, z.val i.val = b.val * (i.val • b.val)⁻¹ := by
    intro i
    rw [hi, show i.val • b.val = b.val from b.property i, mul_inv_cancel]
  obtain ⟨ht, hti, hte⟩ := corrected I ha z hz b.val hb
  have htf : (change z b.val).val F = 1 := by
    change b.val⁻¹ * z.val F * (F • b.val) = 1
    rw [hf, he]
    group
  let o : Cocycle Γ A := ⟨fun _ => 1, fun _ _ => by simp⟩
  have hu := (cyclicCocycle Γ I F hF A ha).2 1 (one_mem _) 1 Nat.one_pos (by simp [frobeniusNorm])
  have eq : change z b.val = o := hu.unique ⟨ht, hti, htf⟩ ⟨IsLocallyConstant.one, fun _ => rfl, rfl⟩
  apply Subtype.ext
  rw [← hc, ← hte, eq]
  rfl

/-- Evaluate at Frobenius after trivializing inertia, and invert by lifting
finite norms and reconstructing the corresponding cyclic cocycle. -/
theorem unramifiedComparison : UnramifiedComparisonStatement.{u,v,w,r} := by
  intro Γ _ _ _ _ I _ F hF A _ _ ha hv U ρ hr T _ σ j hj hej hper P _ s φ hs he hp hl
  obtain ⟨hc, hu⟩ := cyclicCocycle Γ I F hF A ha
  obtain ⟨ht, hb⟩ := loopNorm T P σ s φ hs he hp hl
  have hex (x : LocallyConstantH1 Γ A) : ∃ a : U, Represents I F x a := by
    obtain ⟨z, hz, hzx⟩ := x.property
    obtain ⟨b, hbi⟩ := hv z hz
    obtain ⟨hw, hi, hwz⟩ := corrected I ha z hz b hbi
    exact ⟨⟨_, (hc _ hw hi).1⟩, change z b, hw, hi, hwz.trans hzx, rfl⟩
  have hnA (a : U) (n : ℕ) : (frobeniusNorm ρ a n).val =
      frobeniusNorm (MulDistribMulAction.toMulEquiv A F) a.val n :=
    frobeniusNorm_map ρ (MulDistribMulAction.toMulEquiv A F) U.subtype hr a n
  have hnT (a : U) (n : ℕ) : j (frobeniusNorm ρ a n) = frobeniusNorm σ (j a) n :=
    frobeniusNorm_map ρ σ j hej a n
  have hn {x : LocallyConstantH1 Γ A} {a : U} (h : Represents I F x a) :
      ∃ n : ℕ, 0 < n ∧ frobeniusNorm σ (j a) n = 1 := by
    obtain ⟨z, hz, hi, -, hf⟩ := h
    obtain ⟨n, hpos, hnorm⟩ := (hc z hz hi).2
    rw [hf, ← hnA] at hnorm
    have e : frobeniusNorm ρ a n = 1 := Subtype.ext hnorm
    exact ⟨n, hpos, by rw [← hnT, e, map_one]⟩
  choose q hq using hex
  let f (x : LocallyConstantH1 Γ A) : CommGroup.torsion (TwistCoinvariants s) :=
    ⟨twistClass s (φ (j (q x))), by
      obtain ⟨n, hpos, hnorm⟩ := hn (hq x)
      exact (ht _).2 ⟨_, n, rfl, hpos, hnorm, periodic_of_frobeniusNorm _ _ _ hnorm⟩⟩
  have eval {x : LocallyConstantH1 Γ A} {a : U} (h : Represents I F x a) :
      (f x).val = twistClass s (φ (j a)) := by
    obtain ⟨d, hd⟩ := represents_same (hq x) h ρ hr
    change twistClass s (φ (j (q x))) = _
    simp only [hd, map_mul, map_inv, hej, he, twistClass_apply]
    rw [mul_comm (_ : TwistCoinvariants s)⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
  have hmul (x y : LocallyConstantH1 Γ A) : f (x*y) = f x * f y := by
    apply Subtype.ext
    rw [eval (represents_mul (hq x) (hq y)), map_mul, map_mul, map_mul]
    rfl
  let g := MonoidHom.mk' f hmul
  have hgin : Injective g := by
    apply (MonoidHom.ker_eq_bot_iff g).mp
    apply le_bot_iff.mp
    intro x hx
    have e : twistClass s (φ (j (q x))) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    obtain ⟨n, hpos, hnorm⟩ := hn (hq x)
    obtain ⟨d, hd, hdp⟩ := (hb _ n hnorm).1 e
    obtain ⟨b, rfl⟩ := hper d n hpos hdp
    have eq : q x = b * (ρ b)⁻¹ := hj (by rw [hd, map_mul, map_inv, hej])
    apply Subgroup.mem_bot.mpr
    apply represents_trivial I F hF ha (hq x) b
    rw [eq, Subgroup.coe_mul, Subgroup.coe_inv, hr]
  have hgs : Surjective g := by
    intro y
    obtain ⟨p, heq⟩ := QuotientGroup.mk'_surjective (twistChange s).range y.val
    change twistClass s p = y.val at heq
    have hfin : IsOfFinOrder (twistClass s p) := heq.symm ▸ (CommGroup.mem_torsion _).1 y.property
    obtain ⟨t, n, rfl, hpos, hnorm, htp⟩ := (ht p).1 hfin
    obtain ⟨a, rfl⟩ := hper t n hpos htp
    have hnorm' : frobeniusNorm ρ a n = 1 := hj (by rw [hnT, hnorm, map_one])
    obtain ⟨z, ⟨hz, hi, hf⟩, -⟩ := hu a.val a.property n hpos (by rw [← hnA, hnorm']; rfl)
    have hrep : Represents I F (lcClass z hz) a := ⟨z, hz, hi, rfl, hf⟩
    exact ⟨lcClass z hz, Subtype.ext ((eval hrep).trans heq)⟩
  refine ⟨MulEquiv.ofBijective g ⟨hgin, hgs⟩, ?_, ?_⟩
  · intro z hz b hbi a hfa
    obtain ⟨hw, hi, hwz⟩ := corrected I ha z hz b hbi
    exact eval (x := lcClass z hz) (a := a) ⟨change z b, hw, hi, hwz, hfa.symm⟩
  · intro e h
    apply MulEquiv.ext
    intro x
    obtain ⟨z, hz, hi, heq, hf⟩ := hq x
    have hxc : x = lcClass z hz := Subtype.ext heq.symm
    apply Subtype.ext
    change (e x).val = twistClass s (φ (j (q x)))
    conv_lhs => rw [hxc]
    exact h z hz 1 (fun i => by rw [hi]; simp) (q x) (by simp [hf])

end Langlands.Ngo.Counting
