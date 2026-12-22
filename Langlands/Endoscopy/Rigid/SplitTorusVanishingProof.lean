import Langlands.Endoscopy.Rigid.CohomologyStatement
import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Cohomology.Profinite.Cyclic.Profinite
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof

/-! # Kaletha 2016, Proposition 3.5: `H¹(u → W, Z → S) = 0` for split tori

T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.3.
Every rigid cocycle of the canonical extension `W` with values in a split torus is a coboundary.
In the coordinates `S(K) ≅ (Kˣ)ᴵ` it suffices to treat `𝔾_m`: the restriction of a cocycle to
`u` is an invariant character `a · N_{E/F}` of a finite level `u_{E/F,n}`, the canonical class
forces `n ∣ a`, so the restriction is trivial, and Hilbert's Theorem 90 applies. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

namespace SplitTorusVanishing

section Roots

variable {K : Type u} [Field K] [IsSepClosed K] [CharZero K]

/-- Every unit of a separably closed field of characteristic `0` has an `m`-th root. -/
theorem exists_pow_eq (x : Kˣ) {m : ℕ} (hm : 0 < m) : ∃ y : Kˣ, y ^ m = x := by
  have : NeZero (m : K) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (x : K) m
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩

/-- A chain of successive roots: `t₀ = ζ` and `t_{k+1}^{k+1} = t_k`. -/
def rootChain (ζ : Kˣ) : ℕ → Kˣ
  | 0 => ζ
  | k + 1 => Classical.choose (exists_pow_eq (rootChain ζ k) (Nat.succ_pos k))

theorem rootChain_succ_pow (ζ : Kˣ) (k : ℕ) :
    rootChain ζ (k + 1) ^ (k + 1) = rootChain ζ k :=
  Classical.choose_spec (exists_pow_eq (rootChain ζ k) (Nat.succ_pos k))

theorem rootChain_pow_factorial (ζ : Kˣ) (j d : ℕ) :
    rootChain ζ (j + d) ^ ((j + d).factorial / j.factorial) = rootChain ζ j := by
  induction d with
  | zero => simp [Nat.div_self (Nat.factorial_pos j)]
  | succ d ih =>
    have hdvd : j.factorial ∣ (j + d).factorial :=
      Nat.factorial_dvd_factorial (Nat.le_add_right j d)
    have he : (j + (d + 1)).factorial / j.factorial =
        (j + d + 1) * ((j + d).factorial / j.factorial) := by
      rw [← add_assoc, Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
    rw [he, pow_mul, ← add_assoc, rootChain_succ_pow, ih]

theorem rootChain_pow_of_le (ζ : Kˣ) {j k : ℕ} (h : j ≤ k) :
    rootChain ζ k ^ (k.factorial / j.factorial) = rootChain ζ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact rootChain_pow_factorial ζ j d

/-- A compatible system of roots of unity `r m ∈ μ_m(K)` with `r m ^ (m / m') = r m'` for
`m' ∣ m`, passing through a given `ζ ∈ μ_n(K)`. -/
theorem exists_compatible_roots {n : ℕ} (hn : 0 < n) (ζ : Kˣ) (hζ : ζ ^ n = 1) :
    ∃ r : ℕ → Kˣ, r n = ζ ∧ (∀ m, 0 < m → r m ^ m = 1) ∧
      ∀ m m', 0 < m' → m' ∣ m → 0 < m → r m ^ (m / m') = r m' := by
  have ht1 (k : ℕ) : rootChain ζ k ^ (n * k.factorial) = 1 := by
    have h := rootChain_pow_of_le ζ (Nat.zero_le k)
    rw [Nat.factorial_zero, Nat.div_one] at h
    rw [mul_comm, pow_mul, h]
    exact hζ
  have hdvd (m : ℕ) (hm : 0 < m) : m ∣ n * m.factorial :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hm le_rfl) n
  refine ⟨fun m => rootChain ζ m ^ (n * m.factorial / m), ?_, ?_, ?_⟩
  · change rootChain ζ n ^ (n * n.factorial / n) = ζ
    rw [Nat.mul_div_cancel_left _ hn]
    have h := rootChain_pow_of_le ζ (Nat.zero_le n)
    rwa [Nat.factorial_zero, Nat.div_one] at h
  · intro m hm
    change (rootChain ζ m ^ (n * m.factorial / m)) ^ m = 1
    rw [← pow_mul, Nat.div_mul_cancel (hdvd m hm)]
    exact ht1 m
  · intro m m' hm' hmm hm
    change (rootChain ζ m ^ (n * m.factorial / m)) ^ (m / m') =
      rootChain ζ m' ^ (n * m'.factorial / m')
    have hle : m' ≤ m := Nat.le_of_dvd hm hmm
    rw [← rootChain_pow_of_le ζ hle, ← pow_mul, ← pow_mul]
    congr 1
    apply Nat.eq_of_mul_eq_mul_right hm'
    calc n * m.factorial / m * (m / m') * m' = n * m.factorial / m * (m / m' * m') := by
          rw [mul_assoc]
      _ = n * m.factorial := by rw [Nat.div_mul_cancel hmm, Nat.div_mul_cancel (hdvd m hm)]
      _ = n * (m.factorial / m'.factorial * m'.factorial) := by
          rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial hle)]
      _ = m.factorial / m'.factorial * (n * m'.factorial / m' * m') := by
          rw [Nat.div_mul_cancel (hdvd m' hm')]
          ring
      _ = m.factorial / m'.factorial * (n * m'.factorial / m') * m' := by rw [mul_assoc]

end Roots

section Levels

open Classical

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

omit [IsGalois F K] in
theorem levelR_pow {i : Level F K} {f : LevelMaps i} (hf : f ∈ levelR i) (x : i.Quot) :
    f x ^ (i.order : ℕ) = 1 :=
  hf x

/-- The element of `R_{E/F}[n](K)` supported at one coset `τ`, with value `ζ ∈ μ_n(K)`. -/
def singleR (i : Level F K) (τ : i.Quot) (ζ : Kˣ) (hζ : ζ ^ (i.order : ℕ) = 1) : levelR i :=
  ⟨(Pi.mulSingle τ ζ : i.Quot → Kˣ), fun x => by
    by_cases h : x = τ
    · subst h
      rw [Pi.mulSingle_eq_same, hζ]
    · rw [Pi.mulSingle_eq_of_ne h, one_pow]⟩

/-- The transition map (3.2) sends the map supported at the coset of `κ` to the map supported at
the coset of `κ`, raising the value to the power `m / n`. -/
theorem transitionMaps_mulSingle {i j : Level F K} (h : i ≤ j) (κ : K ≃ₐ[F] K) (x y : Kˣ)
    (hxy : x ^ ((j.order : ℕ) / (i.order : ℕ)) = y) :
    transitionMaps h (Pi.mulSingle (κ : j.Quot) x : j.Quot → Kˣ) =
      (Pi.mulSingle (κ : i.Quot) y : i.Quot → Kˣ) := by
  funext a
  change ∏ b ∈ fibre h a, (Pi.mulSingle (κ : j.Quot) x : j.Quot → Kˣ) b ^
    ((j.order : ℕ) / (i.order : ℕ)) = _
  have hpow (b : j.Quot) : (Pi.mulSingle (κ : j.Quot) x : j.Quot → Kˣ) b ^
      ((j.order : ℕ) / (i.order : ℕ)) = (Pi.mulSingle (κ : j.Quot) y : j.Quot → Kˣ) b := by
    by_cases hb : b = κ
    · rw [hb, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hxy]
    · rw [Pi.mulSingle_eq_of_ne hb, Pi.mulSingle_eq_of_ne hb, one_pow]
  rw [Finset.prod_congr rfl fun b _ => hpow b, Finset.prod_pi_mulSingle']
  by_cases hκ : (κ : j.Quot) ∈ fibre h a
  · simp only [hκ, ↓reduceIte]
    have e : ((κ : K ≃ₐ[F] K) : i.Quot) = a := (mem_fibre h a _).mp hκ
    rw [← e, Pi.mulSingle_eq_same]
  · simp only [hκ, ↓reduceIte]
    have e : a ≠ ((κ : K ≃ₐ[F] K) : i.Quot) := fun ha => hκ ((mem_fibre h a _).mpr ha.symm)
    rw [Pi.mulSingle_eq_of_ne e]

variable [IsSepClosed K] [CharZero K]

/-- The class of a map supported at one coset is the image of an element of `u(K)`: the
families supported at the cosets of a fixed `κ`, with values a compatible system of roots of
unity, are compatible under the transition maps. -/
theorem exists_levelProj_eq_single (i : Level F K) (κ : K ≃ₐ[F] K) (ζ : Kˣ)
    (hζ : ζ ^ (i.order : ℕ) = 1) :
    ∃ x : U F K, levelProj i x = QuotientGroup.mk (singleR i (κ : i.Quot) ζ hζ) := by
  obtain ⟨r, hrn, hr1, hrc⟩ := exists_compatible_roots i.order.pos ζ hζ
  let x : ∀ j : Level F K, LevelU j := fun j =>
    QuotientGroup.mk (singleR j (κ : j.Quot) (r (j.order : ℕ)) (hr1 _ j.order.pos))
  have hx : x ∈ uSubgroup F K := by
    show ∀ (k j : Level F K) (h : k ≤ j), transitionU h (x j) = x k
    intro k j h
    show (QuotientGroup.mk (transitionR h (singleR j (κ : j.Quot) (r (j.order : ℕ))
      (hr1 _ j.order.pos))) : LevelU k) =
        QuotientGroup.mk (singleR k (κ : k.Quot) (r (k.order : ℕ)) (hr1 _ k.order.pos))
    congr 1
    exact Subtype.ext (transitionMaps_mulSingle h κ _ _
      (hrc _ _ k.order.pos h.2 j.order.pos))
  refine ⟨⟨x, hx⟩, ?_⟩
  show (QuotientGroup.mk (singleR i (κ : i.Quot) (r (i.order : ℕ)) (hr1 _ i.order.pos)) :
    LevelU i) = QuotientGroup.mk (singleR i (κ : i.Quot) ζ hζ)
  congr 1
  apply Subtype.ext
  change (Pi.mulSingle (κ : i.Quot) (r (i.order : ℕ)) : i.Quot → Kˣ) =
    (Pi.mulSingle (κ : i.Quot) ζ : i.Quot → Kˣ)
  rw [hrn]

omit [IsGalois F K] [IsSepClosed K] [CharZero K] in
theorem smul_mk_singleR (i : Level F K) (σ : K ≃ₐ[F] K) (τ : i.Quot) (ζ : Kˣ)
    (hζ : ζ ^ (i.order : ℕ) = 1) (τ' : i.Quot) (ζ' : Kˣ) (hζ' : ζ' ^ (i.order : ℕ) = 1)
    (hτ : τ' = σ • τ) (hζσ : ζ' = σ • ζ) :
    σ • (QuotientGroup.mk (singleR i τ ζ hζ) : LevelU i) =
      QuotientGroup.mk (singleR i τ' ζ' hζ') := by
  subst hτ hζσ
  change (QuotientGroup.mk (levelRAction i σ (singleR i τ ζ hζ)) : LevelU i) = _
  congr 1
  apply Subtype.ext
  funext x
  change Units.map (σ : K →* K) ((Pi.mulSingle τ ζ : i.Quot → Kˣ) (σ⁻¹ • x)) =
    (Pi.mulSingle (σ • τ) (σ • ζ) : i.Quot → Kˣ) x
  by_cases hx : x = σ • τ
  · rw [hx, inv_smul_smul, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    exact Units.ext rfl
  · have hne : σ⁻¹ • x ≠ τ := fun h => hx (by rw [← h, smul_inv_smul])
    rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hx, map_one]

omit [IsGalois F K] [IsSepClosed K] [CharZero K] in
theorem mk_singleR_pow (i : Level F K) (τ : i.Quot) (ζ : Kˣ) (hζ : ζ ^ (i.order : ℕ) = 1)
    (k : ℕ) (hζk : (ζ ^ k) ^ (i.order : ℕ) = 1) :
    (QuotientGroup.mk (singleR i τ (ζ ^ k) hζk) : LevelU i) =
      (QuotientGroup.mk (singleR i τ ζ hζ) : LevelU i) ^ k := by
  rw [← QuotientGroup.mk_pow]
  congr 1
  apply Subtype.ext
  funext x
  change (Pi.mulSingle τ (ζ ^ k) : i.Quot → Kˣ) x = ((Pi.mulSingle τ ζ : i.Quot → Kˣ) x) ^ k
  by_cases hx : x = τ
  · rw [hx, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hx, Pi.mulSingle_eq_of_ne hx, one_pow]

omit [IsSepClosed K] [CharZero K] in
theorem mk_eq_prod_single (i : Level F K) (f : levelR i) :
    (QuotientGroup.mk f : LevelU i) =
      ∏ τ : i.Quot, (QuotientGroup.mk (singleR i τ (f.val τ) (levelR_pow f.property τ)) :
        LevelU i) := by
  have hf : f = ∏ τ : i.Quot, singleR i τ (f.val τ) (levelR_pow f.property τ) := by
    apply Subtype.ext
    rw [Subgroup.val_finsetProd]
    exact (Finset.univ_prod_mulSingle (f.val : i.Quot → Kˣ)).symm
  exact (congrArg (fun g : levelR i => (QuotientGroup.mk g : LevelU i)) hf).trans
    (QuotientGroup.mk_prod _ _)

omit [IsGalois F K] [IsSepClosed K] [CharZero K] in
theorem levelU_pow_order (i : Level F K) (y : LevelU i) : y ^ (i.order : ℕ) = 1 := by
  induction y using QuotientGroup.induction_on with
  | H f =>
    rw [← QuotientGroup.mk_pow]
    have hf : f ^ (i.order : ℕ) = 1 :=
      Subtype.ext (funext fun x => levelR_pow f.property x)
    rw [hf, QuotientGroup.mk_one]

/-- The Galois-equivariant characters of `u_{E/F,n}`: a homomorphism `ψ : u_{E/F,n}(K) → Kˣ`
that is Galois equivariant on the image of `u(K)` is `a · N_{E/F}` for some `a` with
`n ∣ a [E : F]` (Kaletha, proof of Theorem 3.1). -/
theorem eq_levelCharacter (i : Level F K) (ψ : LevelU i →* Kˣ)
    (hψ : ∀ (σ : K ≃ₐ[F] K) (x : U F K), ψ (σ • levelProj i x) = σ • ψ (levelProj i x)) :
    ∃ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      ψ = levelCharacter i a ha := by
  have hn : 0 < (i.order : ℕ) := i.order.pos
  have : NeZero (i.order : ℕ) := ⟨hn.ne'⟩
  have : NeZero ((i.order : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (i.order : ℕ)
  let z₀ : Kˣ := (hζ₀.isUnit hn.ne').unit
  have hz₀ : IsPrimitiveRoot z₀ (i.order : ℕ) := IsPrimitiveRoot.coe_units_iff.mp hζ₀
  have hequiv : ∀ (σ : K ≃ₐ[F] K) (τ : i.Quot) (ζ : Kˣ) (hζ : ζ ^ (i.order : ℕ) = 1)
      (τ' : i.Quot) (ζ' : Kˣ) (hζ' : ζ' ^ (i.order : ℕ) = 1), τ' = σ • τ → ζ' = σ • ζ →
      ψ (QuotientGroup.mk (singleR i τ' ζ' hζ')) =
        σ • ψ (QuotientGroup.mk (singleR i τ ζ hζ)) := by
    intro σ τ ζ hζ τ' ζ' hζ' hτ hζσ
    obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective τ
    obtain ⟨x, hx⟩ := exists_levelProj_eq_single i κ ζ hζ
    have h := hψ σ x
    rw [hx, smul_mk_singleR i σ _ ζ hζ τ' ζ' hζ' hτ hζσ] at h
    exact h
  have hpow1 : ψ (QuotientGroup.mk (singleR i 1 z₀ hz₀.pow_eq_one)) ^ (i.order : ℕ) = 1 := by
    rw [← map_pow, levelU_pow_order, map_one]
  obtain ⟨a, -, ha⟩ := hz₀.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).mpr hpow1)
  have hA : ∀ (ζ : Kˣ) (hζ : ζ ^ (i.order : ℕ) = 1),
      ψ (QuotientGroup.mk (singleR i 1 ζ hζ)) = ζ ^ a := by
    intro ζ hζ
    obtain ⟨k, -, rfl⟩ := hz₀.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ ζ).mpr hζ)
    rw [mk_singleR_pow i 1 z₀ hz₀.pow_eq_one k hζ, map_pow, ← ha, ← pow_mul, ← pow_mul,
      mul_comm]
  have hB : ∀ (τ : i.Quot) (ζ : Kˣ) (hζ : ζ ^ (i.order : ℕ) = 1),
      ψ (QuotientGroup.mk (singleR i τ ζ hζ)) = ζ ^ a := by
    intro τ ζ hζ
    obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective τ
    have hζ' : (κ⁻¹ • ζ) ^ (i.order : ℕ) = 1 := by rw [← smul_pow', hζ, smul_one]
    have hκ1 : ((κ : K ≃ₐ[F] K) : i.Quot) = κ • (1 : i.Quot) := by
      rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    have h := hequiv κ 1 (κ⁻¹ • ζ) hζ' ((κ : K ≃ₐ[F] K) : i.Quot) ζ hζ hκ1
      (smul_inv_smul κ ζ).symm
    rw [h, hA _ hζ', ← smul_pow', smul_inv_smul]
  have hC : ∀ f : levelR i, ψ (QuotientGroup.mk f) = ∏ τ : i.Quot, f.val τ ^ a := by
    intro f
    rw [mk_eq_prod_single, map_prod]
    exact Finset.prod_congr rfl fun τ _ => hB τ _ _
  have ha' : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index := by
    let d : levelR i := ⟨fun _ => z₀, fun _ => hz₀.pow_eq_one⟩
    have hd : (QuotientGroup.mk d : LevelU i) = 1 :=
      (QuotientGroup.eq_one_iff d).mpr
        (Subgroup.mem_subgroupOf.mpr ⟨z₀, hz₀.pow_eq_one, fun _ => rfl⟩)
    have h := hC d
    change ψ (QuotientGroup.mk d) = ∏ τ : i.Quot, z₀ ^ a at h
    rw [hd, map_one, Finset.prod_const, ← pow_mul, Finset.card_univ] at h
    have h' := hz₀.dvd_of_pow_eq_one _ h.symm
    rw [← Nat.card_eq_fintype_card] at h'
    exact h'
  refine ⟨a, ha', ?_⟩
  apply MonoidHom.ext
  intro y
  induction y using QuotientGroup.induction_on with
  | H f => exact hC f

end Levels

section Core

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

theorem invariant_zero {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) : inv 0 = 0 := by
  cases hinv with
  | nonarchimedean v t hF h0 => exact map_zero _
  | archimedean hF => simp

theorem charZero_of_isLocalInvariant
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) : CharZero K := by
  have : CharZero F := by
    cases hinv with
    | nonarchimedean v t hF h0 => exact h0
    | archimedean hF =>
      rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
      · exact charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  exact charZero_of_injective_algebraMap (algebraMap F K).injective

/-- A `Kˣ`-valued `2`-cocycle that is the coboundary `b(σ) σ(b(τ)) b(στ)⁻¹` of a locally
constant `b` has invariant `0`. -/
theorem hasInvariant_coboundary {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv0 : inv 0 = 0) (b : (K ≃ₐ[F] K) → Kˣ) (hb : IsLocallyConstant b)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hf : ∀ σ τ, f σ τ = b σ * σ • b τ * (b (σ * τ))⁻¹)
    {q : RationalModIntegers} (h : HasInvariant inv f q) : q = 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  have h0 : cohomologyπ (unitsModule F K) 2 c = 0 := by
    rw [cohomologyπ_two_eq_zero_iff]
    refine ⟨fun σ => Additive.ofMul (b σ), hb.comp _, fun g h => ?_⟩
    have e := congrFun hc ![g, h]
    change cochainOf (unitsModule F K) (cocycleι (unitsModule F K) 2 c) ![g, h] = _ at e
    rw [e]
    change Additive.ofMul (f g h) =
      Additive.ofMul (g • b h) - Additive.ofMul (b (g * h)) + Additive.ofMul (b g)
    rw [hf, ← ofMul_div, ← ofMul_mul]
    congr 1
    rw [div_eq_mul_inv]
    ac_rfl
  rw [h0]
  exact hinv0

/-- The case `S = 𝔾_m`: a locally constant `Kˣ`-valued cocycle of a canonical extension `W`
whose restriction to `u` factors through a finite level is a coboundary. -/
theorem gm_coboundary {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (W : UExtension F K) (hW : W.IsCanonical inv)
    (c : Cocycle W.carrier Kˣ) (hc : IsLocallyConstant c.val) (i : Level F K)
    (ψ : LevelU i →* Kˣ) (hcψ : ∀ x, c.val (W.incl x) = ψ (levelProj i x)) :
    ∃ a : Kˣ, ∀ w, c.val w = a⁻¹ * w • a := by
  have : CharZero K := charZero_of_isLocalInvariant hinv
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨s, ξ, hs, hsp, hξ, hcan⟩ := hW
  have hincl (x : U F K) (w : W.carrier) :
      c.val (W.incl x * w) = c.val (W.incl x) * c.val w := by
    rw [c.property, W.smul_def, W.proj_incl, one_smul]
  have hφσ (σ : K ≃ₐ[F] K) (x : U F K) :
      c.val (W.incl (σ • x)) = σ • c.val (W.incl x) := by
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    have h1 := c.property (w * W.incl x) w⁻¹
    have h2 := c.property w (W.incl x)
    have h3 : (w * W.incl x) • c.val w⁻¹ = w • c.val w⁻¹ := by
      rw [mul_smul, W.smul_def (W.incl x), W.proj_incl, one_smul]
    rw [← W.conj_incl, h1, h2, h3, cocycle_smul_inv, mul_comm (c.val w), mul_assoc,
      mul_inv_cancel, mul_one]
    rfl
  have hψ (σ : K ≃ₐ[F] K) (x : U F K) :
      ψ (σ • levelProj i x) = σ • ψ (levelProj i x) := by
    have e : σ • levelProj i x = levelProj i (σ • x) := rfl
    rw [e, ← hcψ, ← hcψ, hφσ]
  obtain ⟨a, ha, hψa⟩ := eq_levelCharacter i ψ hψ
  have hb : IsLocallyConstant fun σ => c.val (s σ) := hc.comp_continuous hs
  have hbξ (σ τ : K ≃ₐ[F] K) : c.val (W.incl (ξ σ τ)) =
      c.val (s σ) * σ • c.val (s τ) * (c.val (s (σ * τ)))⁻¹ := by
    have e1 : s σ * s τ = W.incl (ξ σ τ) * s (σ * τ) := by rw [hξ, inv_mul_cancel_right]
    have e2 := c.property (s σ) (s τ)
    rw [e1, hincl, W.smul_def, hsp] at e2
    rw [← e2, mul_inv_cancel_right]
  have hzero := hasInvariant_coboundary (invariant_zero hinv) (fun σ => c.val (s σ)) hb
    (fun σ τ => by
      change levelCharacter i a ha (levelProj i (ξ σ τ)) = _
      rw [← hψa, ← hcψ, hbξ]) (hcan i a ha)
  have hdvd : (i.order : ℕ) ∣ a := by
    rw [neg_eq_zero,
      Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    have hn : ((i.order : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.order.ne_zero
    have hk' : (k : ℚ) * ((i.order : ℕ) : ℚ) = (a : ℚ) := (eq_div_iff hn).mp hk
    have hk'' : k * ((i.order : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast hk'
    exact Int.natCast_dvd_natCast.mp ⟨k, by rw [← hk'', mul_comm]⟩
  have hφ1 (x : U F K) : c.val (W.incl x) = 1 := by
    rw [hcψ, hψa]
    generalize levelProj i x = y
    induction y using QuotientGroup.induction_on with
    | H f =>
      change ∏ y : i.Quot, f.val y ^ a = 1
      obtain ⟨k, rfl⟩ := hdvd
      exact Finset.prod_eq_one fun y _ => by rw [pow_mul, levelR_pow f.property y, one_pow]
  have hbcoc (σ τ : K ≃ₐ[F] K) : c.val (s (σ * τ)) = c.val (s σ) * σ • c.val (s τ) := by
    have h := hbξ σ τ
    rw [hφ1] at h
    exact (mul_inv_eq_one.mp h.symm).symm
  have hcw (w : W.carrier) : c.val w = c.val (s (W.proj w)) := by
    have hmem : w * (s (W.proj w))⁻¹ ∈ W.incl.range := by
      rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hsp, mul_inv_cancel]
    obtain ⟨y, hy⟩ := hmem
    have e : W.incl y * s (W.proj w) = w := by rw [hy, inv_mul_cancel_right]
    calc c.val w = c.val (W.incl y * s (W.proj w)) := by rw [e]
      _ = c.val (s (W.proj w)) := by rw [hincl, hφ1, one_mul]
  have : Subsingleton (cohomology (unitsModule F K) 1) :=
    subsingleton_cohomology_one_unitsModule
  obtain ⟨a', ha'⟩ := exists_eq_sub_of_crossedHom (unitsModule F K)
    (fun σ => Additive.ofMul (c.val (s σ))) (hb.comp _) (fun g h => by
      change Additive.ofMul (c.val (s (g * h))) =
        Additive.ofMul (c.val (s g)) + Additive.ofMul (g • c.val (s h))
      rw [← ofMul_mul, hbcoc])
  let t : Kˣ := Additive.toMul (α := Kˣ) a'
  refine ⟨t, fun w => ?_⟩
  rw [hcw w]
  have h : Additive.ofMul (c.val (s (W.proj w))) = Additive.ofMul ((W.proj w • t) / t) :=
    (ha' (W.proj w)).trans rfl
  rw [Additive.ofMul.injective h, div_eq_mul_inv, mul_comm]
  rfl

end Core

end SplitTorusVanishing

open SplitTorusVanishing in
/-- Kaletha 2016, Proposition 3.5: for the canonical extension `W`, a split torus `S` and a
finite subgroup `Z`, `H¹(u → W, Z → S)` has at most one element. Every rigid cocycle is a
coboundary: in coordinates `S(K) ≅ (Kˣ)ᴵ` its restriction to `u` vanishes by
`gm_coboundary`, and Hilbert 90 applies. -/
theorem splitTorusVanishing : SplitTorusVanishingStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW S Z z _ hS _
  obtain ⟨I, _, e, he⟩ := GroupScheme.TorusH1.split_coordinates S.toGrp hS K
  have he' (σ : K ≃ₐ[F] K) (x : affinePoints S.toGrp (CommAlgCat.of F K)) (j : I) :
      e (σ • x) j = σ • e x j :=
    he σ x j
  have key (zc : RigidCocycle W (affinePoints S.toGrp (CommAlgCat.of F K)) (pointSubgroup K z)) :
      ∃ t, ∀ w, zc.val.val w = t⁻¹ * w • t := by
    obtain ⟨hlc, φ, ⟨i, ψ, hψ⟩, -, hφ⟩ := zc.property
    have hcoord (j : I) : ∃ a : Kˣ, ∀ w, e (zc.val.val w) j = a⁻¹ * w • a := by
      let cj : Cocycle W.carrier Kˣ := ⟨fun w => e (zc.val.val w) j, fun v w => by
        change e (zc.val.val (v * w)) j = e (zc.val.val v) j * W.proj v • e (zc.val.val w) j
        rw [zc.val.property, map_mul, Pi.mul_apply, W.smul_def, he']⟩
      exact gm_coboundary hinv W hW cj (hlc.comp fun y => e y j) i
        ((Pi.evalMonoidHom (fun _ : I => Kˣ) j).comp (e.toMonoidHom.comp ψ)) (fun x => by
          change e (zc.val.val (W.incl x)) j = e (ψ (levelProj i x)) j
          rw [hφ, hψ]
          rfl)
    choose a ha using hcoord
    refine ⟨e.symm a, fun w => e.injective (funext fun j => ?_)⟩
    rw [ha, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, MulEquiv.apply_symm_apply,
      W.smul_def, W.smul_def, he', MulEquiv.apply_symm_apply]
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | h z₁ =>
  induction y using Quotient.inductionOn with
  | h z₂ =>
  obtain ⟨t₁, ht₁⟩ := key z₁
  obtain ⟨t₂, ht₂⟩ := key z₂
  apply Quotient.sound
  refine ⟨t₁⁻¹ * t₂, fun w => ?_⟩
  change z₂.val.val w = (t₁⁻¹ * t₂)⁻¹ * z₁.val.val w * w • (t₁⁻¹ * t₂)
  rw [ht₁, ht₂, smul_mul', smul_inv']
  group

end Langlands.Endoscopy.Rigid
