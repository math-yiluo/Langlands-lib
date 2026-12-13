import Langlands.KTheory.NormCompatibleSteinbergRadicalStatement
import Langlands.KTheory.NonarchimedeanMooreSymbolProof
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.KTheory.HilbertNormResidueNormProof
import Langlands.ClassFieldTheory.Local.Artin.FiniteArtinNormalization

/-! # Nondegeneracy of norm-compatible Steinberg symbols on field extensions -/

namespace Langlands.KTheory

open Langlands.LocalClassField Langlands.ClassFieldTheory.Local Langlands.LocalField
open Langlands.GaloisCohomology (UnitsModPow unitsPow mem_unitsPow)
open MooreSymbol Module

namespace NormCompatible

variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem root_pow (z : rootsOfUnity n F) : z ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n z.val).mp z.property)

section Local

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

private theorem hilbert_radical (hζ : (primitiveRoots n E).Nonempty) (a : Eˣ)
    (ha : ∀ b, hilbertNormResidue hζ a b = 1) : ∃ w : Eˣ, w ^ n = a := by
  let q := pairingOnUnitPowerQuotient n (hilbertNormResiduePairing hζ)
  have hq : Function.Injective q := (hilbertNormResidue_localLaws hζ).2.1
  have hqa : q (a : UnitsModPow E n) = 1 :=
    QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
  exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))

private theorem symbol_continuous (hζ : (primitiveRoots n E).Nonempty)
    {A : Type} [CommGroup A] [TopologicalSpace A] (s : SteinbergSymbol E A)
    (hexp : ∀ z : A, z ^ n = 1) : Continuous (fun p : Eˣ × Eˣ => s p.1 p.2) := by
  obtain ⟨ζ, hprim⟩ := hζ
  have hn : NeZero (n : E) := ((mem_primitiveRoots (NeZero.pos n)).mp hprim).neZero'
  have hopen : IsOpen (unitsPow E n : Set Eˣ) :=
    GaloisCohomology.Local.isOpen_range_powMonoidHom hn.out
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := s p.1 p.2))
  have h₁ := (continuous_fst.div_const p.1 : Continuous (fun q : Eˣ × Eˣ => q.1 / p.1))
  have h₂ := (continuous_snd.div_const p.2 : Continuous (fun q : Eˣ × Eˣ => q.2 / p.2))
  have hmem (x : Eˣ) : x / x ∈ (unitsPow E n : Set Eˣ) := by
    rw [div_self']; exact (unitsPow E n).one_mem
  filter_upwards [(hopen.preimage h₁).mem_nhds (hmem p.1),
    (hopen.preimage h₂).mem_nhds (hmem p.2)] with q hq₁ hq₂
  obtain ⟨x, hx⟩ := mem_unitsPow.mp (show q.1 / p.1 ∈ unitsPow E n from hq₁)
  obtain ⟨y, hy⟩ := mem_unitsPow.mp (show q.2 / p.2 ∈ unitsPow E n from hq₂)
  rw [← (eq_div_iff_mul_eq'.mp hx), ← (eq_div_iff_mul_eq'.mp hy), s.map_mul_left,
    symbol_pow_left, hexp, one_mul, s.map_mul_right, symbol_pow_right, hexp, one_mul]

/-- The order of the image of a generator of the full torsion group controls
both the exponent and the kernel of any finite Steinberg symbol. -/
private theorem symbol_radical [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hζ : (primitiveRoots n E).Nonempty)
    (s : SteinbergSymbol E (rootsOfUnity n F))
    (hfull : ∀ m : ℕ, m ∣ n → (∀ a b, s a b ^ m = 1) → n ≤ m)
    (a : Eˣ) (ha : ∀ b, s a b = 1) : ∃ w : Eˣ, w ^ n = a := by
  let N := Nat.card (CommGroup.torsion Eˣ)
  obtain ⟨hpos, hprim, -, hmoore⟩ := nonarchimedeanMooreSymbol.{0, 0} E
  have : NeZero N := ⟨hpos.ne'⟩
  have hfac := (hmoore hprim).1
  obtain ⟨f, hf, -⟩ := hfac _ s (symbol_continuous hζ s root_pow)
  obtain ⟨t, ht, -⟩ := hfac _ (hilbertNormResidueSteinbergSymbol hζ)
    (hilbertNormResidue_localLaws hζ).1
  have : Finite (CommGroup.torsion Eˣ) := finite_localTorsionUnits E
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := CommGroup.torsion Eˣ)
  have hdiv : orderOf (f g) ∣ n := orderOf_dvd_iff_pow_eq_one.mpr (root_pow _)
  have hkill (z : CommGroup.torsion Eˣ) : f z ^ orderOf (f g) = 1 := by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg z)
    rw [map_pow, ← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hord : orderOf (f g) = n := le_antisymm (Nat.le_of_dvd (NeZero.pos n) hdiv)
    (hfull _ hdiv fun x y => by rw [hf]; exact hkill _)
  have hker (z : CommGroup.torsion Eˣ) (hz : f z = 1) : t z = 1 := by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg z)
    rw [map_pow] at hz ⊢
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hz
    rw [hord] at hd
    exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (root_pow _)).trans hd)
  apply hilbert_radical hζ a
  intro b
  exact (ht a b).trans (hker _ ((hf a b).symm.trans (ha b)))

end Local

section Extension

open Polynomial IntermediateField

variable [Algebra K E] [FiniteDimensional K E]

private theorem primitive_map (E : Type) [Field E] [Algebra K E]
    (hζ : (primitiveRoots n K).Nonempty) : (primitiveRoots n E).Nonempty := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact ⟨algebraMap K E ζ, (mem_primitiveRoots (NeZero.pos n)).mpr
    (((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective (algebraMap K E).injective)⟩

/-- In an extension without proper intermediate fields, taking an `n`th root of the
`m`th power of a base element, with `m ∣ n`, forces degree at most `n / m` when
the root is not already in the base field. -/
private theorem degree_bound (hζ : (primitiveRoots n K).Nonempty)
    (hsimple : ∀ x : E, x ∉ (⊥ : IntermediateField K E) → K⟮x⟯ = ⊤)
    {m d : ℕ} (hm : m * d = n) (π : Kˣ) (y : Eˣ)
    (hy : y ^ n = Units.map (algebraMap K E) (π ^ m))
    (hout : (y : E) ∉ (⊥ : IntermediateField K E)) : finrank K E ≤ d := by
  have hd : d ≠ 0 := by intro h; exact NeZero.ne n (by rw [← hm, h, mul_zero])
  have hp : (y : E) ^ n = algebraMap K E (π : K) ^ m := by
    simpa using congrArg (fun u : Eˣ => (u : E)) hy
  have hroot : ((y : E) ^ d / algebraMap K E (π : K)) ^ n = 1 := by
    have h : ((y : E) ^ d / algebraMap K E (π : K)) ^ m = 1 := by
      rw [div_pow, ← pow_mul, Nat.mul_comm d, hm, hp, div_self (by simp)]
    rw [← hm, pow_mul, h, one_pow]
  obtain ⟨ζ, hζ⟩ := hζ
  obtain ⟨i, -, hi⟩ := (((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective
    (algebraMap K E).injective).eq_pow_of_pow_eq_one hroot
  let P : K[X] := X ^ d - C (ζ ^ i * (π : K))
  have he : aeval (y : E) P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, map_mul]
    exact sub_eq_zero.mpr ((eq_div_iff (by simp)).mp hi).symm
  have hdeg : P.natDegree = d := natDegree_X_pow_sub_C
  have hne : P ≠ 0 := by intro h; exact hd (by rw [← hdeg, h, natDegree_zero])
  have hle := natDegree_le_of_dvd (minpoly.dvd K (y : E) he) hne
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) (y : E)),
    hsimple _ hout, finrank_top', hdeg] at hle
  exact hle

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem root_in_extension [CharZero K] (hζ : (primitiveRoots n K).Nonempty)
    {m : ℕ} (hN : ∀ a : Eˣ, ∃ w : Kˣ, w ^ n = normUnits K E a ^ m) (π : Kˣ) :
    ∃ y : Eˣ, y ^ n = Units.map (algebraMap K E) (π ^ m) := by
  let := FiniteExtension.normedField K E
  let := FiniteExtension.valuativeRel K E
  have := FiniteExtension.isLocalField K E
  have := Artin.spectral_hasExtension K E
  have hζE := primitive_map E hζ
  apply hilbert_radical hζE
  intro a
  suffices hh : hilbertNormResidue hζE a (Units.map (algebraMap K E) (π ^ m)) = 1 by
    simpa only [hh, mul_one] using hilbertNormResidue_mul_swap hζE
      (Units.map (algebraMap K E) (π ^ m)) a
  obtain ⟨w, hw⟩ := hN a
  have hk : hilbertNormResidue hζ (normUnits K E a) (π ^ m) = 1 := by
    change hilbertNormResidueSteinbergSymbol hζ _ _ = 1
    rw [symbol_pow_right, ← symbol_pow_left, ← hw, symbol_pow_left, root_pow]
  apply Subtype.ext
  apply Units.ext
  exact (hilbertNormResidueNorm K E n hζ hζE a (π ^ m)).trans (by rw [hk]; exact map_one _)

omit [NeZero n] in
private theorem ord_eq (x y : Kˣ) {m : ℕ} (h : x ^ n = y ^ m) :
    (n : ℤ) * normalizedUnitOrder K (.ofMul x) =
      (m : ℤ) * normalizedUnitOrder K (.ofMul y) := by
  simpa only [ofMul_pow, map_nsmul, nsmul_eq_mul] using
    congrArg (fun z : Kˣ => normalizedUnitOrder K (.ofMul z)) h

omit [NeZero n] in
private theorem le_exponent (x y : Kˣ) {m : ℕ} (hm : 0 < m) (h : x ^ n = y ^ m)
    (hy : normalizedUnitOrder K (.ofMul y) = 1) : n ≤ m := by
  have hxy := ord_eq x y h
  rw [hy, mul_one] at hxy
  exact Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp ⟨_, hxy.symm⟩)

/-- The norms in a minimal extension retain full exponent modulo `n`th powers. -/
private theorem norm_exponent [CharZero K] (hζ : (primitiveRoots n K).Nonempty)
    (hsimple : ∀ x : E, x ∉ (⊥ : IntermediateField K E) → K⟮x⟯ = ⊤)
    {m : ℕ} (hm : m ∣ n) (hN : ∀ a : Eˣ, ∃ w : Kˣ, w ^ n = normUnits K E a ^ m) :
    n ≤ m := by
  have hmpos := Nat.pos_of_dvd_of_pos hm (NeZero.pos n)
  let π := localUniformizer K
  have hπ : normalizedUnitOrder K (.ofMul π) = 1 := normalizedUnitOrder_localUniformizer K
  obtain ⟨y, hy⟩ := root_in_extension hζ hN π
  by_cases hmem : (y : E) ∈ (⊥ : IntermediateField K E)
  · obtain ⟨z, hz⟩ := mem_bot.mp hmem
    have hz0 : z ≠ 0 := by intro h; exact y.ne_zero (by rw [← hz, h, map_zero])
    refine le_exponent (Units.mk0 z hz0) π hmpos ?_ hπ
    apply Units.ext
    apply (algebraMap K E).injective
    simpa [hz] using congrArg (fun u : Eˣ => (u : E)) hy
  obtain ⟨d, hd⟩ := hm
  have hle : m * finrank K E ≤ n := by
    have := degree_bound hζ hsimple hd.symm π y hy hmem
    exact (Nat.mul_le_mul_left m this).trans hd.ge
  have hnorm : normUnits K E y ^ n = π ^ (m * finrank K E) := by
    rw [← map_pow, hy, pow_mul]
    exact Units.ext (Algebra.norm_algebraMap (S := E) ((π ^ m : Kˣ) : K))
  have he := ord_eq _ _ hnorm
  rw [hπ, mul_one] at he
  have hpos : (0 : ℤ) < ↑(m * finrank K E) := by
    exact_mod_cast Nat.mul_pos hmpos (Module.finrank_pos (R := K) (M := E))
  have hbound : (↑(m * finrank K E) : ℤ) ≤ n := by exact_mod_cast hle
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have hone : normalizedUnitOrder K (.ofMul (normUnits K E y)) = 1 := by
    have hl := pos_of_mul_pos_right (he.symm ▸ hpos : (0 : ℤ) <
      (n : ℤ) * normalizedUnitOrder K (.ofMul (normUnits K E y))) hn.le
    have hu := le_of_mul_le_mul_left (he.le.trans (hbound.trans (mul_one (n : ℤ)).symm.le)) hn
    omega
  obtain ⟨w, hw⟩ := hN y
  exact le_exponent _ _ hmpos hw hone

end Extension

open IntermediateField

private theorem maximal_intermediate [Algebra F E] [FiniteDimensional F E]
    (hne : (⊥ : IntermediateField F E) ≠ ⊤) :
    ∃ K : IntermediateField F E, finrank F K < finrank F E ∧
      ∀ x : E, x ∉ (⊥ : IntermediateField K E) → K⟮x⟯ = ⊤ := by
  classical
  have hex : ∃ d : ℕ, ∃ K : IntermediateField F E, K ≠ ⊤ ∧ finrank K E = d :=
    ⟨_, ⊥, hne, rfl⟩
  obtain ⟨K, hK, hd⟩ := Nat.find_spec hex
  refine ⟨K, ?_, ?_⟩
  · apply lt_of_not_ge
    intro h
    apply hK
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rwa [finrank_top']
  intro x hx
  let L : IntermediateField F E := (K⟮x⟯).restrictScalars F
  have hlt : K < L := by
    refine lt_of_le_of_ne (fun z hz => (K⟮x⟯).algebraMap_mem (⟨z, hz⟩ : K)) ?_
    intro heq
    have hxL : x ∈ L := mem_adjoin_simple_self K x
    rw [← heq] at hxL
    exact hx (mem_bot.mpr ⟨⟨x, hxL⟩, rfl⟩)
  apply IntermediateField.restrictScalars_eq_top_iff (K := F) |>.mp
  by_contra h
  have hd' : Nat.find hex ≤ finrank L E := Nat.find_min' hex ⟨L, h, rfl⟩
  exact (IntermediateField.finrank_lt_of_gt hlt).not_ge (hd.trans_le hd')

end NormCompatible

open NormCompatible IntermediateField

/-- The radical of a norm-compatible system propagates up every finite tower. -/
theorem normCompatibleSteinbergRadical : NormCompatibleSteinbergRadicalStatement := by
  intro F _ _ _ _ _ n _ hζ s hbase hnorm E _ _ _
  suffices h : ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L],
      ∀ m : ℕ, m ∣ n → (∀ a b, s L a b ^ m = 1) → n ≤ m by
    let := FiniteExtension.normedField F E
    let := FiniteExtension.valuativeRel F E
    have := FiniteExtension.isLocalField F E
    exact symbol_radical (primitive_map E hζ) (s E) (h E)
  intro L _ _ _
  induction hd : finrank F L using Nat.strong_induction_on generalizing L with
  | h d ih =>
    intro m hm hkill
    by_cases htriv : (⊥ : IntermediateField F L) = ⊤
    · apply norm_exponent (E := L) hζ _ hm
      · intro a
        apply hbase
        intro b
        rw [symbol_pow_left, ← hnorm F L a b]
        exact hkill _ _
      · intro x hx
        exact False.elim (hx (by rw [htriv]; exact mem_top))
    obtain ⟨K, hlt, hsimple⟩ := maximal_intermediate htriv
    let := FiniteExtension.normedField F K
    let := FiniteExtension.valuativeRel F K
    have := FiniteExtension.isLocalField F K
    have hζK := primitive_map K hζ
    apply norm_exponent hζK hsimple hm
    intro a
    apply symbol_radical hζK (s K) (ih _ (hlt.trans_eq hd) K rfl)
    intro b
    rw [symbol_pow_left, ← hnorm K L a b]
    exact hkill _ _

end Langlands.KTheory
