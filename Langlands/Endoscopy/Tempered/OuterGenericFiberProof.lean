import Langlands.Endoscopy.Tempered.OuterGenericFiberStatement
import Langlands.Endoscopy.Tempered.OuterPairingProof

/-! # The two generic full occurrences over a connected even orthogonal packet

A Whittaker functional on a full occurrence restricts nontrivially to some summand of
its splitting, so strong genericity of the connected models makes the full character
trivial on the determinant kernel. The value at `s` then determines the character,
which gives at most two generic occurrences. ECR2 at the smaller residual key, applied
to the detecting combination, excludes fewer than two. The last conclusion is
`outerPairing`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker

universe u v w i g r o a j t

/-- A nonzero element of `ZMod 2` is one. -/
private theorem zmod_two_eq_one_of_ne {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl h
  · rfl

/-- Of three signs, if the first differs from the other two, these two agree. -/
private theorem sign_eq_of_ne {p q r : ℂ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (hr : r = 1 ∨ r = -1) (hpq : p ≠ q) (hpr : p ≠ r) : q = r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    first | rfl | exact absurd rfl hpq | exact absurd rfl hpr

/-- An eigenvalue of an involution on a nonzero functional squares to one. -/
private theorem mul_self_eq_one_of_comp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (hT : T * T = 1) (ℓ : Module.Dual ℂ V) (hℓ : ℓ ≠ 0)
    (c : ℂ) (h : ℓ.comp T = c • ℓ) : c * c = 1 := by
  have h2 : ℓ.comp (T * T) = (c * c) • ℓ := by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h, LinearMap.smul_comp, h,
      smul_smul]
  rw [hT, Module.End.one_eq_id, LinearMap.comp_id] at h2
  by_contra hne
  apply hℓ
  have h3 : (c * c - 1) • ℓ = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
  exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)

/-- A product of two signs is a sign. -/
private theorem sign_mul_sign {p q : ℂ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    p * q = 1 ∨ p * q = -1 := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num

/-- `Langlands.Endoscopy.Tempered.OuterGenericFiberStatement` holds in all its universes:
the residual degree is smaller, exactly two full occurrences are generic, and
`⟨s, π⟩ π(ε)` fixes every Whittaker functional on every full occurrence. -/
theorem outerGenericFiber : OuterGenericFiberStatement.{u,v,w,i,g,r,o,a,j,t} := by
  intro W _ _ K B D G M hECR x hxG _ htemp hkind hpaired harthur hinj s ε hs hε hε2
    N ψ U χ h hsurj hh hχ hdet S J V _ _ ρ tag label hequiv hlabel hgen
  -- The residual index is strictly smaller, so ECR2 holds at `x`.
  have hsmall : x.G.Smaller G := hxG ▸ ((standardDescent (Quadratic W)).2 G M).1
  have hECRx : D.ECR2 x := hECR x hxG hsmall htemp
  obtain ⟨a₀, -, huniq, hone⟩ := hgen
  -- A generic full occurrence has trivial character on the determinant kernel.
  have hplus : ∀ d, Nontrivial (functionals N ψ (packetRep B x d)) →
      ∀ t ∈ (B.P x).family.plus, B.sign x d t = 1 := by
    intro d hd t ht
    obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals N ψ (packetRep B x d))
    have hℓ' : ℓ.val ≠ 0 := fun h0 => hℓ (Subtype.ext h0)
    -- Some summand of the splitting is not killed by `ℓ`.
    obtain ⟨k, hk⟩ : ∃ k, ℓ.val ∘ₗ ((S d).inc k).toLinearMap ≠ 0 := by
      by_contra hall
      apply hℓ'
      ext v
      rw [← (S d).total v, map_sum, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk0 : ℓ.val ∘ₗ ((S d).inc k).toLinearMap = 0 :=
        not_not.mp fun hne => hall ⟨k, hne⟩
      exact LinearMap.congr_fun hk0 _
    -- Transport the restricted functional to the connected model.
    obtain ⟨e⟩ := hequiv d k
    let φ := ((S d).inc k).comp e.symm.toIntertwiningMap
    let ℓ' : functionals U χ (ρ (tag d k)) :=
      ⟨ℓ.val ∘ₗ φ.toLinearMap, by
        intro u y
        obtain ⟨n, rfl⟩ := hsurj u
        change ℓ.val (φ (ρ (tag d k) (h n : residualGroup B x) y)) =
          (χ (h n) : ℂ) * ℓ.val (φ y)
        rw [φ.isIntertwining]
        have hv : residualRep B x d (h n : residualGroup B x) (φ y) =
            packetRep B x d (n : (B.group x).X) (φ y) := by
          rw [← hh n]
          rfl
        rw [hv, ℓ.property n, hχ]⟩
    have hnt : Nontrivial (functionals U χ (ρ (tag d k))) := by
      refine ⟨⟨ℓ', 0, fun h0 => hk ?_⟩⟩
      ext y
      have hy := LinearMap.congr_fun (congrArg Subtype.val h0) (e y)
      change ℓ.val ((S d).inc k (e.symm (e y))) = 0 at hy
      rw [Representation.Equiv.symm_apply_apply] at hy
      exact hy
    rw [← hlabel d k ⟨t, fun _ => ht⟩, huniq _ hnt]
    exact hone _
  -- Outside the determinant kernel the determinant is one.
  have hdet1 : ∀ t, t ∉ (B.P x).family.plus → (B.P x).family.det t = 1 := by
    intro t ht
    refine zmod_two_eq_one_of_ne fun h0 => ht ?_
    simpa only [GoodFamily.plus, LinearMap.mem_ker] using h0
  -- Two generic occurrences with the same sign at `s` coincide.
  have hpair : ∀ a b, Nontrivial (functionals N ψ (packetRep B x a)) →
      Nontrivial (functionals N ψ (packetRep B x b)) →
      B.sign x a s = B.sign x b s → a = b := by
    intro a b ha hb hab
    apply hinj
    ext y
    obtain ⟨t, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective y
    change B.sign x a t = B.sign x b t
    by_cases ht : t ∈ (B.P x).family.plus
    · rw [hplus a ha t ht, hplus b hb t ht]
    · have hts : t - s ∈ (B.P x).family.plus := by
        simp only [GoodFamily.plus, LinearMap.mem_ker, map_sub, hdet1 t ht, hdet1 s hs,
          sub_self]
      have hsplit : ∀ c, B.sign x c t = B.sign x c s * B.sign x c (t - s) := by
        intro c
        simp only [PacketTable.sign]
        rw [← AddChar.map_add_eq_mul, ← map_add, add_sub_cancel]
      rw [hsplit a, hsplit b, hplus a ha _ hts, hplus b hb _ hts, hab]
  -- Of any three generic occurrences, two coincide.
  have hthree : ∀ a b c, Nontrivial (functionals N ψ (packetRep B x a)) →
      Nontrivial (functionals N ψ (packetRep B x b)) →
      Nontrivial (functionals N ψ (packetRep B x c)) → a = b ∨ a = c ∨ b = c := by
    intro a b c ha hb hc
    by_cases hab : B.sign x a s = B.sign x b s
    · exact Or.inl (hpair a b ha hb hab)
    by_cases hac : B.sign x a s = B.sign x c s
    · exact Or.inr (Or.inl (hpair a c ha hc hac))
    exact Or.inr (Or.inr (hpair b c hb hc
      (sign_eq_of_ne (hpaired.2 a s) (hpaired.2 b s) (hpaired.2 c s) hab hac)))
  -- ECR2 for the detecting combination excludes fewer than two generic occurrences.
  have hcount : ∃ a b : (B.packet x).Occ, a ≠ b ∧ ∀ d,
      Nontrivial (functionals N ψ (packetRep B x d)) ↔ d = a ∨ d = b := by
    obtain ⟨m, c, f, hT, hfh, hsum, htr⟩ := hdet
    -- The detected scalar at each occurrence.
    let τ : (B.packet x).Occ → ℂ := fun j =>
      ∑ k, c k * B.S.theta (B.P x).group ((B.packet x).label j) (f k)
    have htr' : ∀ j, (Subsingleton (functionals N ψ (packetRep B x j)) → τ j = 0) ∧
        ∀ ℓ : functionals N ψ (packetRep B x j),
          ℓ.val.comp (packetRep B x j ε) = τ j • ℓ.val := htr
    -- ECR2 at each matched pair, with index two and zero Arthur element.
    have hval : ∀ k, (D.E x s).value (hT k) = (2 : ℂ)⁻¹ *
        ∑ j, B.sign x j s * B.S.theta (B.P x).group ((B.packet x).label j) (f k) := by
      intro k
      rw [hECRx s (f k) (hfh k).1 (hT k) (hfh k).2]
      simp only [ECR.Spectrum.distribution, hkind, harthur, add_zero, ECR.Kind.index,
        PacketTable.sign]
      norm_num
    -- The weighted sum of ECR2.
    have htotal : ∑ j, B.sign x j s * τ j = 2 := by
      have e : ∑ k, c k * (D.E x s).value (hT k) =
          (2 : ℂ)⁻¹ * ∑ j, B.sign x j s * τ j := by
        simp only [hval, τ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [e] at hsum
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      field_simp at hsum
      linear_combination hsum
    -- Nongeneric occurrences contribute zero, generic ones a sign.
    have hzero : ∀ j, ¬ Nontrivial (functionals N ψ (packetRep B x j)) →
        B.sign x j s * τ j = 0 := by
      intro j hj
      rw [(htr' j).1 (not_nontrivial_iff_subsingleton.mp hj), mul_zero]
    have hsign : ∀ j, Nontrivial (functionals N ψ (packetRep B x j)) →
        B.sign x j s * τ j = 1 ∨ B.sign x j s * τ j = -1 := by
      intro j hj
      obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals N ψ (packetRep B x j))
      have hℓ' : ℓ.val ≠ 0 := fun h0 => hℓ (Subtype.ext h0)
      have hT2 : packetRep B x j ε * packetRep B x j ε = 1 := by
        rw [← map_mul, ← sq, hε2, map_one]
      exact sign_mul_sign (hpaired.2 j s) (mul_self_eq_one_iff.mp
        (mul_self_eq_one_of_comp _ hT2 ℓ.val hℓ' (τ j) ((htr' j).2 ℓ)))
    -- Some occurrence is generic.
    by_cases hex : ∃ a, Nontrivial (functionals N ψ (packetRep B x a))
    swap
    · rw [Finset.sum_eq_zero fun j _ => hzero j (not_exists.mp hex j)] at htotal
      norm_num at htotal
    obtain ⟨a, ha⟩ := hex
    -- A second one is generic.
    by_cases hex2 : ∃ b, b ≠ a ∧ Nontrivial (functionals N ψ (packetRep B x b))
    swap
    · rw [Fintype.sum_eq_single a fun j hj => hzero j fun hg => hex2 ⟨j, hj, hg⟩]
        at htotal
      rcases hsign a ha with h1 | h1 <;> rw [h1] at htotal <;> norm_num at htotal
    obtain ⟨b, hba, hb⟩ := hex2
    refine ⟨a, b, fun hab => hba hab.symm, fun d => ⟨fun hd => ?_, ?_⟩⟩
    · rcases hthree a b d ha hb hd with h1 | h1 | h1
      · exact absurd h1.symm hba
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  exact ⟨hsmall, hcount,
    outerPairing B x D s ε N ψ hkind htemp hpaired harthur hs hε hε2 hECRx hdet hcount⟩

end Langlands.Endoscopy.Tempered
