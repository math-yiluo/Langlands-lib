import Langlands.Endoscopy.Real.RealEllipticCharacterStatement

/-! # Sign labels for compact elliptic extension fibres -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil Parameter SemidirectProduct

variable {m : ℕ}

/-- The character that reads the product of the signs on the negative coordinates of `z`. -/
def readSigns (z : PairSigns m) : PairSigns m →* ℂˣ where
  toFun s := ∏ i, if z i = 1 then 1 else ellipticSigns m s i
  map_one' := by simp
  map_mul' s t := by
    simp only [map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp

theorem readSigns_comm (z s : PairSigns m) : readSigns z s = readSigns s z := by
  unfold readSigns
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  rcases Int.units_eq_one_or (z i) with hz|hz <;>
    rcases Int.units_eq_one_or (s i) with hs|hs <;> simp [ellipticSigns, hz, hs]

/-- Coordinate pairing between the sign groups of the compact torus and its dual. -/
def signLabel (m : ℕ) : PairSigns m →* PairSigns m →* ℂˣ where
  toFun := readSigns
  map_one' := by
    apply MonoidHom.ext
    intro s
    rw [readSigns_comm, map_one]
    rfl
  map_mul' z w := by
    apply MonoidHom.ext
    intro s
    rw [readSigns_comm, map_mul, MonoidHom.mul_apply, readSigns_comm s z, readSigns_comm s w]

theorem signLabel_comm (z s : PairSigns m) : signLabel m z s = signLabel m s z :=
  readSigns_comm z s

theorem signLabel_single (z : PairSigns m) (i : Half m) :
    signLabel m z (Pi.mulSingle i (-1)) = ellipticSigns m z i := by
  rw [signLabel_comm]
  change (∏ j, if (Pi.mulSingle i (-1) : PairSigns m) j = 1 then 1 else ellipticSigns m z j) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.mulSingle_eq_of_ne h]
  · simp

theorem signLabel_injective (m : ℕ) : Function.Injective (signLabel m) := by
  intro z w h
  apply ellipticSigns_injective
  funext i
  rw [← signLabel_single, ← signLabel_single, h]

variable {C : Type*} [Group C] {q : C →* ℤˣ} {p : C →* PairSigns m}

/-- Inflate the sign label along the first projection and restrict to the connected-side
centralizer, the kernel of the component map. -/
def kernelLabel (p : C →* PairSigns m) (q : C →* ℤˣ) : PairSigns m →* q.ker →* ℂˣ where
  toFun z := ((signLabel m z).comp p).comp q.ker.subtype
  map_one' := by rw [map_one]; rfl
  map_mul' z w := by rw [map_mul]; rfl

/-- Divide out the chosen extension of the label. -/
def removeLabel (p : C →* PairSigns m) (q : C →* ℤˣ) (z : PairSigns m) :
    ComponentExtension q (kernelLabel p q z) ≃ ComponentExtension q 1 where
  toFun ρ := ⟨ρ.val / (signLabel m z).comp p, by
    apply MonoidHom.ext
    intro s
    change ρ.val s / signLabel m z (p s) = 1
    exact div_eq_one.mpr (DFunLike.congr_fun ρ.property s)⟩
  invFun ρ := ⟨ρ.val * (signLabel m z).comp p, by
    apply MonoidHom.ext
    intro s
    change ρ.val s * signLabel m z (p s) = signLabel m z (p s)
    rw [show ρ.val s = 1 from DFunLike.congr_fun ρ.property s, one_mul]⟩
  left_inv ρ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro s
    exact div_mul_cancel (ρ.val s) (signLabel m z (p s))
  right_inv ρ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro s
    exact mul_div_cancel_right (ρ.val s) (signLabel m z (p s))

/-- Evaluate at opposite components. The two factors on the right read the sign
and compact coordinates separately. -/
def MatchesLabel (p : C →* PairSigns m) (q : C →* ℤˣ) (z : PairSigns m) (k : Fin m → ℕ)
    (E : ComponentExtension q (kernelLabel p q z) ≃
      EllipticExtension (stableWeight k - torusRho m)) : Prop :=
  ∀ ρ s (t : CompactElliptic m),
    ρ.val s * (E ρ).val ⟨t, (q s)⁻¹⟩ =
      signLabel m z (p s) * ellipticCharacter (stableWeight k - torusRho m) t

/-- Perfect sign labels on the kernel and the unique matching of their extension fibres. -/
def RealEllipticLabelStatement : Prop :=
  ∀ {m : ℕ} {C : Type*} [Group C] (p : C →* PairSigns m) (q : C →* ℤˣ),
    Function.Bijective (p.prod q) → Function.Bijective (kernelLabel p q) ∧
    ∀ (z : PairSigns m) (k : Fin m → ℕ),
      ∃! E : ComponentExtension q (kernelLabel p q z) ≃
        EllipticExtension (stableWeight k - torusRho m), MatchesLabel p q z k E

variable {z : PairSigns m} {k : Fin m → ℕ}
  {E : ComponentExtension q (kernelLabel p q z) ≃ EllipticExtension (stableWeight k - torusRho m)}

theorem matchesLabel_iff : MatchesLabel p q z k E ↔
    MatchesElliptic q k ((removeLabel p q z).symm.trans E) := by
  constructor
  · intro h ρ s w
    have e := h ((removeLabel p q z).symm ρ) s (ellipticNorm w)
    change ρ.val s * signLabel m z (p s) * _ = _ at e
    rw [mul_comm (ρ.val s), mul_assoc, mul_right_inj, ellipticCharacter_pullback] at e
    exact e
  · intro h ρ s t
    obtain ⟨w, rfl⟩ := ellipticNorm_surjective m t
    have e := h (removeLabel p q z ρ) s w
    rw [Equiv.trans_apply, Equiv.symm_apply_apply] at e
    rw [ellipticCharacter_pullback]
    change ρ.val s / signLabel m z (p s) * _ = _ at e
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul] at e
    exact e.trans (mul_comm _ _)

theorem MatchesLabel.component (h : MatchesLabel p q z k E)
    (ρ : ComponentExtension q (kernelLabel p q z)) (s : C) :
    (E ρ).component (q s) = ρ.val s / signLabel m z (p s) := by
  have e := (matchesLabel_iff.mp h).component (removeLabel p q z ρ) s
  rw [Equiv.trans_apply, Equiv.symm_apply_apply] at e
  exact e

theorem MatchesLabel.twist (h : MatchesLabel p q z k E) (hq : Function.Surjective q)
    (ρ : ComponentExtension q (kernelLabel p q z)) (ν : ℤˣ →* ℂˣ)
    (t : CompactElliptic m) (a : ℤˣ) :
    (E (ρ.twist ν)).val ⟨t, a⟩ = (E ρ).val ⟨t, a⟩ * ν a := by
  obtain ⟨s, rfl⟩ := hq a
  rw [EllipticExtension.evaluate, EllipticExtension.evaluate, h.component, h.component]
  change _ * (ν (q s) * ρ.val s / _) = _
  rw [mul_comm (ν _), mul_div_right_comm, mul_assoc]

theorem MatchesLabel.restored (h : MatchesLabel p q z k E)
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (ρ : ComponentExtension q (kernelLabel p q z))
    (s : C) (t : CompactElliptic m) :
    ρ.val s * (restoreElliptic k (E ρ)).val ⟨t, (q s)⁻¹⟩ =
      signLabel m z (p s) * ellipticCharacter (stableWeight k) t := by
  rw [restoreElliptic_apply ha hp, ← mul_assoc, h, mul_assoc, ellipticCharacter_restore ha hp]

variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {f : EllipticLift m χ}
  {hf : IsEllipticLift f} {he : EllipticEquivariant f} {g : dual m}

/-- Read the signs in the actual orthogonal centralizer by transporting to the torus lift. -/
theorem RealEllipticLabelStatement.of_centralizer (h : RealEllipticLabelStatement.{0})
    (hc : HasTorusCentralizer φ hf he g) (k : Fin m → ℕ) :
    ∃ p : fullParameterCentralizer φ.toFull →* PairSigns m,
      (∀ s, g.val * s.val = assemble m 1
        (hf.signExtension he (p s, parameterComponent φ.toFull s)) * g.val) ∧
      Function.Bijective (kernelLabel p (parameterComponent φ.toFull)) ∧
      ∀ z, ∃! E : ComponentExtension (parameterComponent φ.toFull)
          (kernelLabel p (parameterComponent φ.toFull) z) ≃
          EllipticExtension (stableWeight k - torusRho m),
        MatchesLabel p (parameterComponent φ.toFull) z k E := by
  obtain ⟨e, heq⟩ := hc
  let p := (MonoidHom.fst (PairSigns m) ℤˣ).comp e.symm.toMonoidHom
  have hp (s : fullParameterCentralizer φ.toFull) :
      (p s, parameterComponent φ.toFull s) = e.symm s := by
    have hq := (heq (e.symm s)).2
    rw [e.apply_symm_apply] at hq
    exact Prod.ext rfl hq
  have hb : Function.Bijective (p.prod (parameterComponent φ.toFull)) := by
    change Function.Bijective (fun s => (p s, parameterComponent φ.toFull s))
    rw [funext hp]
    exact e.symm.bijective
  obtain ⟨hk, hE⟩ := h p _ hb
  refine ⟨p, ?_, hk, fun z => hE z k⟩
  intro s
  rw [hp]
  simpa only [e.apply_symm_apply] using (heq (e.symm s)).1

end Langlands.Endoscopy.Real
