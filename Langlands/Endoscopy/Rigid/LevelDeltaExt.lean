import Langlands.Endoscopy.Rigid.KottwitzEvaluation

/-! # Detecting equivariant maps on the identity coordinate of a finite level -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

open Classical in
private def deltaR (i : Level F K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) : levelR i :=
  ⟨fun a => if a = 1 then x else 1, fun a => by by_cases h : a = 1 <;> simp [h, hx]⟩

private theorem transition_delta {i j : Level F K} (h : i ≤ j) {x y : Kˣ}
    (hx : x ^ (i.order : ℕ) = 1) (hy : y ^ (j.order : ℕ) = 1)
    (he : y ^ ((j.order : ℕ) / (i.order : ℕ)) = x) :
    transitionU h (levelDelta j y hy) = levelDelta i x hx := by
  classical
  change (QuotientGroup.mk (transitionR h (deltaR j y hy)) : LevelU i) =
    QuotientGroup.mk (deltaR i x hx)
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  funext a
  change transitionMaps h (deltaR j y hy).val a = (deltaR i x hx).val a
  rw [transitionMaps_apply]
  by_cases ha : a = 1
  · subst a
    rw [Finset.prod_eq_single 1]
    · simpa [deltaR] using he
    · intro b _ hb
      simp [deltaR, hb]
    · intro hb
      exact False.elim (hb ((mem_fibre h _ _).mpr (map_one _)))
  · rw [Finset.prod_eq_one]
    · simp [deltaR, ha]
    · intro b hb
      have hn : b ≠ 1 := by
        rintro rfl
        exact ha (((mem_fibre h a 1).mp hb).symm.trans (map_one _))
      simp [deltaR, hn]

/-- The product character reads off a point supported at the identity. -/
theorem levelCharacter_delta (i : Level F K) (ha) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1) :
    levelCharacter i 1 ha (levelDelta i x hx) = x := by
  classical
  change (∏ a, (deltaR i x hx).val a ^ 1) = x
  simp [deltaR]

/-- A point supported at the identity lifts to compatible points supported at the identity. -/
theorem levelDelta_lift [CharZero F] [IsSepClosure F K] (i : Level F K) (x : Kˣ)
    (hx : x ^ (i.order : ℕ) = 1) : ∃ u : U F K, levelProj i u = levelDelta i x hx := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨d, hd⟩ := exists_rational_powers_of_unit x
  let n := (i.order : ℕ)
  let z (j : Level F K) := (d ((n : ℚ) / (j.order : ℕ))).toMul
  have hn (j : Level F K) : ((j.order : ℕ) : ℚ) ≠ 0 := by exact_mod_cast j.order.pos.ne'
  have hz (j : Level F K) : z j ^ (j.order : ℕ) = 1 := by
    unfold z
    rw [← toMul_nsmul, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (hn j)]
    rw [show (n : ℚ) = n • (1 : ℚ) by simp, map_nsmul, hd, toMul_nsmul, toMul_ofMul]
    exact hx
  have ht (j k : Level F K) (h : j ≤ k) :
      z k ^ ((k.order : ℕ) / (j.order : ℕ)) = z j := by
    unfold z
    rw [← toMul_nsmul, ← map_nsmul, nsmul_eq_mul, Nat.cast_div h.2 (hn j)]
    congr 2
    field_simp [hn j, hn k]
  let u : U F K := ⟨fun j => levelDelta j (z j) (hz j),
    fun j k h => transition_delta h (hz j) (hz k) (ht j k h)⟩
  refine ⟨u, ?_⟩
  have hi : z i = x := by
    unfold z n
    rw [div_self (hn i), hd, toMul_ofMul]
  change levelDelta i (z i) (hz i) = levelDelta i x hx
  congr 1

open Classical in
private def levelPiece (i : Level F K) (f : levelR i) (a : i.Quot) : levelR i :=
  ⟨fun b => if b = a then f.val a else 1, fun b => by
    by_cases h : b = a <;> simp [h, f.property a]⟩

private theorem levelPiece_prod (i : Level F K) (f : levelR i) :
    ∏ a, levelPiece i f a = f := by
  classical
  apply Subtype.ext
  funext a
  change ((levelR i).subtype (∏ b, levelPiece i f b)) a = _
  rw [map_prod]
  let ev : LevelMaps i →* Kˣ := Pi.evalMonoidHom (fun _ : i.Quot => Kˣ) a
  change ev (∏ b, (levelR i).subtype (levelPiece i f b)) = _
  rw [map_prod]
  change (∏ b, (levelPiece i f b).val a) = f.val a
  simp [levelPiece]

omit [IsGalois F K] in
private theorem levelPiece_eq (i : Level F K) (f : levelR i) (a : i.Quot) :
    ∃ (σ : K ≃ₐ[F] K) (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1),
      (QuotientGroup.mk (levelPiece i f a) : LevelU i) = σ • levelDelta i x hx := by
  classical
  let σ := Quotient.out a
  let x := Units.map (σ.symm : K →* K) (f.val a)
  have hx : x ^ (i.order : ℕ) = 1 := by
    unfold x
    rw [← map_pow, f.property a, map_one]
  refine ⟨σ, x, hx, ?_⟩
  change _ = QuotientGroup.mk (levelRAction i σ (deltaR i x hx))
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  funext b
  change (levelPiece i f a).val b = (σ • (deltaR i x hx).val) b
  rw [LevelMaps.smul_apply]
  have hs : σ • (1 : i.Quot) = a := by
    change (QuotientGroup.mk σ : i.Quot) * 1 = a
    rw [mul_one]
    exact Quotient.out_eq' a
  have he : σ⁻¹ • b = 1 ↔ b = a := by rw [inv_smul_eq_iff, hs]
  by_cases hb : b = a
  · simp only [levelPiece, deltaR]
    rw [ite_eq_left hb, ite_eq_left (he.mpr hb)]
    exact Units.ext (σ.apply_symm_apply _).symm
  · simp [levelPiece, deltaR, he, hb]

/-- Galois translates of identity-coordinate points determine a homomorphism if its
pullback to the inverse limit is equivariant. -/
theorem levelDelta_ext [CharZero F] [IsSepClosure F K]
    {A : Type v} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (i : Level F K) (ψ χ : LevelU i →* A)
    (hψ : ∀ (σ : K ≃ₐ[F] K) (u : U F K), ψ (levelProj i (σ • u)) = σ • ψ (levelProj i u))
    (hχ : ∀ (σ : K ≃ₐ[F] K) (u : U F K), χ (levelProj i (σ • u)) = σ • χ (levelProj i u))
    (h : ∀ (x : Kˣ) (hx : x ^ (i.order : ℕ) = 1), ψ (levelDelta i x hx) = χ (levelDelta i x hx)) :
    ψ = χ := by
  apply MonoidHom.ext
  intro z
  induction z using QuotientGroup.induction_on with
  | H f =>
    let q : levelR i →* LevelU i := QuotientGroup.mk' _
    change ψ (q f) = χ (q f)
    rw [← levelPiece_prod i f, map_prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro a _
    obtain ⟨σ, x, hx, he⟩ := levelPiece_eq i f a
    obtain ⟨u, hu⟩ := levelDelta_lift i x hx
    change ψ (QuotientGroup.mk (levelPiece i f a)) = χ (QuotientGroup.mk (levelPiece i f a))
    rw [he, ← hu, show σ • levelProj i u = levelProj i (σ • u) from rfl, hψ, hχ, hu, h]

end Langlands.Endoscopy.Rigid
