import Langlands.BaseChange.TwistedCharacter.CentralSlices
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.IntegralDomain

/-!
# Folding a test function along central translates

Let `d : G → ℤ` be locally constant with `d (z x) = d z + d x` for central `z`. For a finite
set `Q` of central elements with `d = 0`, a central `ϖ` with `d ϖ = n`, a character `χ` of the
centre, a finite set `s ⊂ ℤ` and a residue `j`, `centralFold` is the test function
`ψ_j = ∑_{u ∈ Q} ∑_{k ∈ s, k ≡ j (n)} χ(u ϖ^{(k-j)/n}) · 1_{d = j} · φ(u ϖ^{(k-j)/n} ·)`.

* `twistedDistribution_centralFold`: on a representation with central character `ω`, the
  twisted trace of `ψ_j` is
  `∑_{u ∈ Q} ∑_{k ∈ s, k ≡ j (n)} χ(u ϖ^{(k-j)/n}) ω(u ϖ^{(k-j)/n})⁻¹ · tr (ρ(1_{d = k} φ) ∘ A)`.
* `sum_range_sum_filter_emod`: summing over the residues `j = 0, …, n - 1` recovers the sum
  over `s`.
* `exists_rootOfUnity_twist_sum_ne_zero`: a discrete Fourier inversion over `ℤ / n`. If
  `∑_{k ∈ s, k ≡ j (n)} x^k c_k ≠ 0` and `ζ` is a primitive `n`-th root of unity, then
  `∑_{k ∈ s} (x ζ^{-m})^k c_k ≠ 0` for some `0 ≤ m < n`.

These internal lemmas implement finite central averaging, character orthogonality, and the
Fourier selection of an unramified twist in the central-character reduction
(`Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction`): the central
averaging selects the central character on the units, and the unramified twists `|det|^{s}`
adjust it at a uniformizer.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe uG uV

section Fourier

/-- Summing a function over the elements of `s` in each residue class modulo `n` and then over
the residues `0, …, n - 1` gives its sum over `s`. -/
theorem sum_range_sum_filter_emod {n : ℕ} (hn : 0 < n) (s : Finset ℤ) (a : ℤ → ℂ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ s.filter (fun k => k % (n : ℤ) = (j : ℤ) % n), a k =
      ∑ k ∈ s, a k := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
  have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos _ hn'
  have hiff : ∀ j ∈ Finset.range n,
      (k % (n : ℤ) = (j : ℤ) % n ↔ (k % (n : ℤ)).toNat = j) := by
    intro j hj
    have hj' : (j : ℤ) < n := by exact_mod_cast Finset.mem_range.mp hj
    rw [Int.emod_eq_of_lt (by positivity) hj']
    omega
  rw [Finset.sum_congr rfl fun j hj => if_congr (hiff j hj) rfl rfl, Finset.sum_ite_eq]
  have hmem : (k % (n : ℤ)).toNat ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  simp only [hmem, ↓reduceIte]

/-- The geometric sum of the powers of `ζ^a` for a primitive `n`-th root of unity `ζ`. -/
theorem sum_range_zpow_pow_eq {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (a : ℤ) :
    ∑ m ∈ Finset.range n, (ζ ^ a) ^ m = if (n : ℤ) ∣ a then (n : ℂ) else 0 := by
  split_ifs with ha
  · rw [(hζ.zpow_eq_one_iff_dvd a).mpr ha]
    simp
  · have hne : ζ ^ a ≠ 1 := fun h => ha ((hζ.zpow_eq_one_iff_dvd a).mp h)
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow, sub_self, zero_div]

/-- **Discrete Fourier inversion over `ℤ / n`.** If the part of `∑_k x^k c_k` supported on one
residue class modulo `n` is nonzero, some twist `x ↦ x ζ^{-m}` by an `n`-th root of unity has
nonzero full sum. -/
theorem exists_rootOfUnity_twist_sum_ne_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (x : ℂ) (s : Finset ℤ) (c : ℤ → ℂ) (j : ℤ)
    (h : ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n), x ^ k * c k ≠ 0) :
    ∃ m ∈ Finset.range n, ∑ k ∈ s, (x * (ζ ^ m)⁻¹) ^ k * c k ≠ 0 := by
  classical
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hterm : ∀ (m : ℕ) (k : ℤ), (ζ ^ m) ^ j * ((x * (ζ ^ m)⁻¹) ^ k * c k) =
      (ζ ^ (j - k)) ^ m * (x ^ k * c k) := by
    intro m k
    rw [mul_zpow, inv_zpow, ← zpow_natCast ζ m, ← zpow_mul, ← zpow_mul,
      ← zpow_natCast (ζ ^ (j - k)) m, ← zpow_mul,
      show (j - k) * (m : ℤ) = m * j - m * k by ring, zpow_sub₀ hζ0]
    ring
  have key : ∑ m ∈ Finset.range n, (ζ ^ m) ^ j * ∑ k ∈ s, (x * (ζ ^ m)⁻¹) ^ k * c k =
      (n : ℂ) * ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n), x ^ k * c k := by
    simp_rw [Finset.mul_sum, hterm]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, sum_range_zpow_pow_eq hζ]
    have hiff : (n : ℤ) ∣ j - k ↔ k % (n : ℤ) = j % n :=
      ⟨fun h => (Int.modEq_iff_dvd).mpr h, fun h => Int.ModEq.dvd h⟩
    by_cases hk : k % (n : ℤ) = j % n
    · simp only [hiff.mpr hk, hk, ↓reduceIte]
    · have hk' : ¬ (n : ℤ) ∣ j - k := fun h => hk (hiff.mp h)
      simp only [hk', hk, ↓reduceIte, zero_mul]
  have hne : ∑ m ∈ Finset.range n, (ζ ^ m) ^ j * ∑ k ∈ s, (x * (ζ ^ m)⁻¹) ^ k * c k ≠ 0 := by
    rw [key]
    exact mul_ne_zero (by exact_mod_cast hn.ne') h
  obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨m, hm, right_ne_zero_of_mul hm'⟩

end Fourier

section Fold

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An integer-valued function that is additive under central translation is additive on
integer powers of a central element. -/
theorem apply_zpow_of_central_add (d : G → ℤ)
    (hd : ∀ (z : Subgroup.center G) (x : G), d ((z : G) * x) = d z + d x)
    (z : Subgroup.center G) (a : ℤ) : d ((z ^ a : Subgroup.center G) : G) = a * d z := by
  have h1 : d (1 : G) = 0 := by
    have := hd 1 1
    simp only [OneMemClass.coe_one, mul_one] at this
    linarith
  have hinv : d ((z⁻¹ : Subgroup.center G) : G) = -d z := by
    have := hd z⁻¹ z
    rw [← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one, h1] at this
    linarith
  induction a using Int.induction_on with
  | zero => simpa using h1
  | succ a ih =>
    rw [zpow_add_one, Subgroup.coe_mul, hd, ih]
    ring
  | pred a ih =>
    rw [zpow_sub_one, Subgroup.coe_mul, hd, ih, hinv]
    ring

/-- The central fold `ψ_j` of `φ` (see the module docstring). -/
def centralFold (d : G → ℤ) (hd : IsLocallyConstant d) (n : ℕ) (Q : Finset (Subgroup.center G))
    (ϖ : Subgroup.center G) (χ : Subgroup.center G →* ℂˣ) (s : Finset ℤ) (j : ℤ)
    (φ : SchwartzBruhat G) : SchwartzBruhat G :=
  ∑ u ∈ Q, ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
    (χ (u * ϖ ^ ((k - j) / n)) : ℂ) •
      sliceTest d hd j (Hecke.TestFunction.leftTranslate
        (((u * ϖ ^ ((k - j) / n))⁻¹ : Subgroup.center G) : G) φ)

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)

/-- The twisted trace of the central fold on a representation with central character `ω`. -/
theorem twistedDistribution_centralFold {ω : Subgroup.center G →* ℂˣ}
    (hω : HasCentralCharacterRep ρ ω) (d : G → ℤ) (hd : IsLocallyConstant d)
    (hdmul : ∀ (z : Subgroup.center G) (x : G), d ((z : G) * x) = d z + d x) (n : ℕ)
    (Q : Finset (Subgroup.center G)) (hQ : ∀ u ∈ Q, d u = 0) (ϖ : Subgroup.center G)
    (hϖ : d ϖ = n) (χ : Subgroup.center G →* ℂˣ) (s : Finset ℤ) (j : ℤ)
    (φ : SchwartzBruhat G) :
    twistedDistribution μ ρ hρ A (centralFold d hd n Q ϖ χ s j φ) =
      ∑ u ∈ Q, ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
        (χ (u * ϖ ^ ((k - j) / n)) : ℂ) * (ω (u * ϖ ^ ((k - j) / n))⁻¹ : ℂ) *
          twistedDistribution μ ρ hρ A (sliceTest d hd k φ) := by
  unfold centralFold
  rw [map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, smul_eq_mul, mul_assoc]
  congr 1
  set w : Subgroup.center G := u * ϖ ^ ((k - j) / n) with hw
  have hdvd : (n : ℤ) ∣ k - j :=
    Int.ModEq.dvd ((Finset.mem_filter.mp hk).2).symm
  have hdw : d w = k - j := by
    rw [hw, Subgroup.coe_mul]
    rw [hdmul, hQ u hu, apply_zpow_of_central_add d hdmul, hϖ, zero_add,
      Int.ediv_mul_cancel hdvd]
  have htr : ∀ x : G, d (((w⁻¹ : Subgroup.center G) : G)⁻¹ * x) = d x - (j - k) := by
    intro x
    rw [← Subgroup.coe_inv, inv_inv, hdmul, hdw]
    ring
  rw [sliceTest_leftTranslate d hd htr, sub_sub_cancel,
    twistedDistribution_leftTranslate_of_hasCentralCharacterRep μ ρ hρ A hω]

end Fold

section Orthogonality

variable {C : Type*} [Group C]

/-- A set of representatives in `C` of the finite quotient `Z₀ / U`. -/
def quotientRepresentatives (Z₀ U : Subgroup C) [Finite (Z₀ ⧸ U.subgroupOf Z₀)] : Finset C :=
  open scoped Classical in
  haveI := Fintype.ofFinite (Z₀ ⧸ U.subgroupOf Z₀)
  Finset.univ.image fun x : Z₀ ⧸ U.subgroupOf Z₀ => ((Quotient.out x : Z₀) : C)

theorem mem_of_mem_quotientRepresentatives {Z₀ U : Subgroup C} [Finite (Z₀ ⧸ U.subgroupOf Z₀)]
    {u : C} (hu : u ∈ quotientRepresentatives Z₀ U) : u ∈ Z₀ := by
  classical
  unfold quotientRepresentatives at hu
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
  exact (Quotient.out x).2

theorem quotientRepresentatives_nonempty (Z₀ U : Subgroup C) [Finite (Z₀ ⧸ U.subgroupOf Z₀)] :
    (quotientRepresentatives Z₀ U).Nonempty := by
  classical
  let _ := Fintype.ofFinite (Z₀ ⧸ U.subgroupOf Z₀)
  unfold quotientRepresentatives
  exact Finset.univ_nonempty.image _

/-- **Orthogonality on a finite quotient.** If the character `λ` is trivial on `U` but not on
`Z₀`, its values at a set of representatives of `Z₀ / U` add up to zero. -/
theorem sum_quotientRepresentatives_eq_zero (Z₀ U : Subgroup C) [Finite (Z₀ ⧸ U.subgroupOf Z₀)]
    [(U.subgroupOf Z₀).Normal] (lam : C →* ℂˣ) (hU : U ≤ lam.ker) (hne : ∃ z ∈ Z₀, lam z ≠ 1) :
    ∑ u ∈ quotientRepresentatives Z₀ U, (lam u : ℂ) = 0 := by
  classical
  let _ := Fintype.ofFinite (Z₀ ⧸ U.subgroupOf Z₀)
  have hker : U.subgroupOf Z₀ ≤ (lam.comp Z₀.subtype).ker := fun z hz => hU hz
  let lbar : (Z₀ ⧸ U.subgroupOf Z₀) →* ℂˣ := QuotientGroup.lift _ (lam.comp Z₀.subtype) hker
  have hlbar : ∀ x : Z₀ ⧸ U.subgroupOf Z₀, lbar x = lam ((Quotient.out x : Z₀) : C) := by
    intro x
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  have hinj : Function.Injective fun x : Z₀ ⧸ U.subgroupOf Z₀ => ((Quotient.out x : Z₀) : C) :=
    fun x y h => by
      have h' : Quotient.out x = Quotient.out y := Subtype.ext h
      rw [← Quotient.out_eq x, ← Quotient.out_eq y, h']
  unfold quotientRepresentatives
  rw [Finset.sum_image fun x _ y _ h => hinj h]
  simp_rw [← hlbar]
  apply sum_hom_units_eq_zero ((Units.coeHom ℂ).comp lbar)
  intro h1
  obtain ⟨z, hz, hz1⟩ := hne
  apply hz1
  have := DFunLike.congr_fun h1 (QuotientGroup.mk (⟨z, hz⟩ : Z₀))
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply] at this
  rw [QuotientGroup.lift_mk] at this
  exact Units.ext this

end Orthogonality

section Selection

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant]
  (d : G → ℤ) (hd : IsLocallyConstant d)
  (hdmul : ∀ (z : Subgroup.center G) (x : G), d ((z : G) * x) = d z + d x)
  {n : ℕ} (hn : 0 < n) (ϖ : Subgroup.center G) (hϖ : d ϖ = n)
  (Z₀ U : Subgroup (Subgroup.center G)) [Finite (Z₀ ⧸ U.subgroupOf Z₀)]
  [(U.subgroupOf Z₀).Normal] (hZ₀ : ∀ z ∈ Z₀, d z = 0)
  (χ : Subgroup.center G →* ℂˣ) (φ : SchwartzBruhat G) (s : Finset ℤ)
  (hs : φ = ∑ k ∈ s, sliceTest d hd k φ)

include hdmul hn hϖ hZ₀ hs in
omit [(U.subgroupOf Z₀).Normal] in
/-- **Choice of a residue.** If `τ` has central character `χ` and `tr (τ(φ) ∘ A) ≠ 0`, some
central fold of `φ` against `χ` has nonzero twisted trace on `τ`. -/
theorem exists_twistedDistribution_centralFold_ne_zero {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (τ : Representation ℂ G V) (hτ : IsAdmissible τ) (A : Module.End ℂ V)
    (hχ : HasCentralCharacterRep τ χ) (hne : twistedDistribution μ τ hτ A φ ≠ 0) :
    ∃ j ∈ Finset.range n, twistedDistribution μ τ hτ A
      (centralFold d hd n (quotientRepresentatives Z₀ U) ϖ χ s j φ) ≠ 0 := by
  classical
  set Q := quotientRepresentatives Z₀ U
  have hQ : ∀ u ∈ Q, d u = 0 := fun u hu => hZ₀ u (mem_of_mem_quotientRepresentatives hu)
  have hval : ∀ j : ℕ, twistedDistribution μ τ hτ A (centralFold d hd n Q ϖ χ s j φ) =
      (Q.card : ℂ) * ∑ k ∈ s.filter (fun k => k % (n : ℤ) = (j : ℤ) % n),
        twistedDistribution μ τ hτ A (sliceTest d hd k φ) := by
    intro j
    rw [twistedDistribution_centralFold μ τ hτ A hχ d hd hdmul n Q hQ ϖ hϖ χ s j φ]
    have h1 : ∀ w : Subgroup.center G, (χ w : ℂ) * (χ w⁻¹ : ℂ) = 1 := by
      intro w
      rw [map_inv, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (χ w).ne_zero]
    simp_rw [h1, one_mul]
    rw [Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ j ∈ Finset.range n,
      twistedDistribution μ τ hτ A (centralFold d hd n Q ϖ χ s j φ) =
        (Q.card : ℂ) * twistedDistribution μ τ hτ A φ := by
    simp_rw [hval]
    rw [← Finset.mul_sum, sum_range_sum_filter_emod hn s,
      ← apply_eq_sum_sliceTest (twistedDistribution μ τ hτ A) d hd φ hs]
  have hQc : (Q.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (quotientRepresentatives_nonempty Z₀ U)).ne'
  have hsum : ∑ j ∈ Finset.range n,
      twistedDistribution μ τ hτ A (centralFold d hd n Q ϖ χ s j φ) ≠ 0 := by
    rw [htot]
    exact mul_ne_zero hQc hne
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨j, hj, hj'⟩

include hdmul hϖ hZ₀ in
/-- **What a nonzero fold forces.** Let `π` have central character `ω`, and suppose `χ` is
trivial on `U ≤ Z₀` and `φ` is invariant under left translation by `U`. If the fold of `φ` with
residue `j` has nonzero twisted trace on `π`, then `ω = χ` on `Z₀`, and for every `x ≠ 0` with
`xⁿ = χ(ϖ) ω(ϖ)⁻¹` the part `∑_{k ≡ j (n)} x^k tr (π(1_{d = k} φ) ∘ A)` is nonzero. -/
theorem centralFold_consequences {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (A : Module.End ℂ V)
    {ω : Subgroup.center G →* ℂˣ} (hω : HasCentralCharacterRep π ω)
    (hUZ : U ≤ Z₀) (hχU : ∀ u ∈ U, χ u = 1)
    (hφU : ∀ u ∈ U, ∀ x, φ ((u : G)⁻¹ * x) = φ x) (j : ℤ)
    (hne : twistedDistribution μ π hπ A
      (centralFold d hd n (quotientRepresentatives Z₀ U) ϖ χ s j φ) ≠ 0) :
    (∀ z ∈ Z₀, ω z = χ z) ∧
      ∀ x : ℂ, x ≠ 0 → x ^ n = (χ ϖ : ℂ) * (ω ϖ⁻¹ : ℂ) →
        ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
          x ^ k * twistedDistribution μ π hπ A (sliceTest d hd k φ) ≠ 0 := by
  classical
  set Q := quotientRepresentatives Z₀ U
  set Θ := twistedDistribution μ π hπ A
  have hQ : ∀ u ∈ Q, d u = 0 := fun u hu => hZ₀ u (mem_of_mem_quotientRepresentatives hu)
  let lam : Subgroup.center G →* ℂˣ := χ * ω⁻¹
  have hlam : ∀ w : Subgroup.center G, (lam w : ℂ) = (χ w : ℂ) * (ω w⁻¹ : ℂ) := by
    intro w
    simp [lam, map_inv]
  have hfold := twistedDistribution_centralFold μ π hπ A hω d hd hdmul n Q hQ ϖ hϖ χ s j φ
  simp_rw [← hlam] at hfold
  -- `ω` is trivial on `U`
  have hωU : ∀ u ∈ U, ω u = 1 := by
    intro u hu
    by_contra hu1
    apply hne
    rw [hfold]
    refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun k _ => ?_
    have hinv : ∀ x, d (((u : G))⁻¹ * x) = d x - 0 := by
      intro x
      rw [← Subgroup.coe_inv, hdmul, hZ₀ _ (Z₀.inv_mem (hUZ hu)), zero_add, sub_zero]
    have hfix : Hecke.TestFunction.leftTranslate (u : G) (sliceTest d hd k φ) =
        sliceTest d hd k φ := by
      apply Hecke.TestFunction.ext
      intro x
      rw [Hecke.TestFunction.leftTranslate_apply, sliceTest_apply, sliceTest_apply, hinv,
        sub_zero, hφU u hu x]
    have h := twistedDistribution_leftTranslate_of_hasCentralCharacterRep μ π hπ A hω u
      (sliceTest d hd k φ)
    rw [hfix] at h
    have h0 : Θ (sliceTest d hd k φ) = 0 := by
      have h' : ((ω u : ℂ) - 1) * Θ (sliceTest d hd k φ) = 0 := by
        rw [sub_mul, one_mul, ← h, sub_self]
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd (Units.ext (sub_eq_zero.mp h'')) hu1
      · exact h''
    change _ * Θ _ = 0
    rw [h0, mul_zero]
  have hU : U ≤ lam.ker := by
    intro u hu
    change χ u * (ω u)⁻¹ = 1
    rw [hχU u hu, hωU u hu, one_mul, inv_one]
  -- factor the fold
  have hfact : Θ (centralFold d hd n Q ϖ χ s j φ) =
      (∑ u ∈ Q, (lam u : ℂ)) * ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
        (lam ϖ : ℂ) ^ ((k - j) / n) * Θ (sliceTest d hd k φ) := by
    rw [hfold, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, mul_assoc]
  have hZ : ∀ z ∈ Z₀, lam z = 1 := by
    by_contra hcon
    have hcon' : ∃ z ∈ Z₀, lam z ≠ 1 := by simpa only [not_forall, exists_prop] using hcon
    apply hne
    rw [hfact, sum_quotientRepresentatives_eq_zero Z₀ U lam hU hcon', zero_mul]
  refine ⟨fun z hz => ?_, fun x hx0 hxn => ?_⟩
  · have := hZ z hz
    change χ z * (ω z)⁻¹ = 1 at this
    exact (mul_inv_eq_one.mp this).symm
  · have hsum1 : ∑ u ∈ Q, (lam u : ℂ) = Q.card := by
      rw [Finset.sum_congr rfl fun u hu => by
        rw [hZ u (mem_of_mem_quotientRepresentatives hu), Units.val_one]]
      simp
    have hy : (lam ϖ : ℂ) = x ^ n := by rw [hlam, hxn]
    have hpart : ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n), x ^ k * Θ (sliceTest d hd k φ) =
        x ^ j * ∑ k ∈ s.filter (fun k => k % (n : ℤ) = j % n),
          (lam ϖ : ℂ) ^ ((k - j) / n) * Θ (sliceTest d hd k φ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdvd : (n : ℤ) ∣ k - j := Int.ModEq.dvd ((Finset.mem_filter.mp hk).2).symm
      rw [hy, ← zpow_natCast, ← zpow_mul, mul_comm (n : ℤ), Int.ediv_mul_cancel hdvd,
        ← mul_assoc, ← zpow_add₀ hx0, add_sub_cancel]
    rw [hpart]
    refine mul_ne_zero (zpow_ne_zero _ hx0) ?_
    intro h0
    apply hne
    rw [hfact, h0, mul_zero]

end Selection

section SelectionSubgroup

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A test function is invariant under left translation by some open subgroup. -/
theorem exists_openSubgroup_leftTranslate_eq (φ : SchwartzBruhat G) :
    ∃ K : OpenSubgroup G, ∀ k : K, ∀ x, φ ((k : G)⁻¹ * x) = φ x := by
  classical
  obtain ⟨K₀, -, -, hK₀⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {φ} ⊤
  refine ⟨K₀, fun k x => ?_⟩
  have h := ((Hecke.TestFunction.mem_biInvariant_iff _ _ φ).mp
    (hK₀ φ (Finset.mem_singleton_self φ))).1 k
  have h' := congrArg (fun f : SchwartzBruhat G => f x) h
  simpa using h'

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- A central character of a nonzero smooth representation is trivial on the central elements
of some open subgroup. -/
theorem exists_openSubgroup_centralCharacter_eq_one {V : Type uV} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] (τ : Representation ℂ G V) (hτ : IsSmooth τ)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacterRep τ χ) :
    ∃ K : OpenSubgroup G, ∀ z : Subgroup.center G, (z : G) ∈ K → χ z = 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨K, hK⟩ := hτ v₀
  refine ⟨K, fun z hz => ?_⟩
  have h1 : τ (z : G) v₀ = v₀ := hK ⟨z, hz⟩
  rw [hχ z v₀] at h1
  have h2 : ((χ z : ℂ) - 1) • v₀ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · exact Units.ext (sub_eq_zero.mp h)
  · exact absurd h hv₀

/-- **The averaging subgroup.** Let `d : G → ℤ` be locally constant and `Z₀` the central
elements of degree zero, assumed compact. For a central character `χ` of a nonzero smooth
representation and a test function `φ` there is a subgroup `U ≤ Z₀` of finite index on which
`χ` is trivial and under whose left translations `φ` is invariant. -/
theorem exists_averagingSubgroup (d : G → ℤ) (hd : IsLocallyConstant d)
    (Z₀ : Subgroup (Subgroup.center G)) (hZ₀ : ∀ z, z ∈ Z₀ ↔ d z = 0) [CompactSpace Z₀]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (τ : Representation ℂ G V)
    (hτ : IsSmooth τ) {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacterRep τ χ)
    (φ : SchwartzBruhat G) :
    ∃ U : Subgroup (Subgroup.center G), U ≤ Z₀ ∧ Finite (Z₀ ⧸ U.subgroupOf Z₀) ∧
      (∀ u ∈ U, χ u = 1) ∧ ∀ u ∈ U, ∀ x, φ ((u : G)⁻¹ * x) = φ x := by
  obtain ⟨K₀, hK₀⟩ := exists_openSubgroup_leftTranslate_eq φ
  obtain ⟨K₁, hK₁⟩ := exists_openSubgroup_centralCharacter_eq_one τ hτ hχ
  let U : Subgroup (Subgroup.center G) :=
    (K₀.toSubgroup ⊓ K₁.toSubgroup).comap (Subgroup.center G).subtype ⊓ Z₀
  have hUopen : IsOpen (U : Set (Subgroup.center G)) := by
    have hZ : (Z₀ : Set (Subgroup.center G)) = Subtype.val ⁻¹' {x | d x = 0} := by
      ext z
      exact hZ₀ z
    rw [Subgroup.coe_inf, Subgroup.coe_comap, Subgroup.coe_inf, hZ]
    exact ((K₀.isOpen.inter K₁.isOpen).preimage continuous_subtype_val).inter
      ((hd.isOpen_fiber 0).preimage continuous_subtype_val)
  have hUZopen : IsOpen ((U.subgroupOf Z₀ : Subgroup Z₀) : Set Z₀) :=
    hUopen.preimage continuous_subtype_val
  refine ⟨U, inf_le_right, Subgroup.quotient_finite_of_isOpen _ hUZopen,
    fun u hu => hK₁ u hu.1.2, fun u hu x => hK₀ ⟨u, hu.1.1⟩ x⟩

end SelectionSubgroup

section DegreeTwist

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- A character of the form `g ↦ t^{d g}` with `d` locally constant has open kernel. -/
theorem isOpen_ker_of_degree (d : G → ℤ) (hd : IsLocallyConstant d) (η : G →* ℂˣ) (t : ℂ)
    (hη : ∀ g, (η g : ℂ) = t ^ d g) : IsOpen (η.ker : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hfib : {x | d x = d g} ∈ nhds g := (hd.isOpen_fiber (d g)).mem_nhds rfl
  filter_upwards [hfib] with x hx
  change η x = 1
  have hg1 : η g = 1 := hg
  apply Units.ext
  rw [hη x, show d x = d g from hx, ← hη g, hg1]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The central character of the twist.** Let `π` have central character `ω` with `ω = χ` on
the central elements of degree zero, let every central degree be divisible by `n`, let
`d ϖ = n`, and let `η(g) = t^{d g}` with `tⁿ = χ(ϖ) ω(ϖ)⁻¹`. Then `π ⊗ η` has central
character `χ`. -/
theorem hasCentralCharacterRep_twist_of_degree (d : G → ℤ)
    (hdmul : ∀ (z : Subgroup.center G) (x : G), d ((z : G) * x) = d z + d x) {n : ℕ}
    (ϖ : Subgroup.center G) (hϖ : d ϖ = n) (Z₀ : Subgroup (Subgroup.center G))
    (hZ₀ : ∀ z : Subgroup.center G, d z = 0 → z ∈ Z₀)
    (hdiv : ∀ z : Subgroup.center G, (n : ℤ) ∣ d z) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ G V) {ω χ : Subgroup.center G →* ℂˣ}
    (hω : HasCentralCharacterRep π ω) (hωZ : ∀ z ∈ Z₀, ω z = χ z) (η : G →* ℂˣ) (t : ℂ)
    (hη : ∀ g, (η g : ℂ) = t ^ d g) (htn : t ^ n = (χ ϖ : ℂ) * (ω ϖ⁻¹ : ℂ)) :
    HasCentralCharacterRep (Langlands.twist η π) χ := by
  intro z f
  change (η z : ℂ) • π z f = _
  rw [hω z f, smul_smul]
  congr 1
  obtain ⟨k, hk⟩ := hdiv z
  obtain ⟨z₁, hz₁def⟩ : ∃ z₁ : Subgroup.center G, z₁ = z * ϖ ^ (-k) := ⟨_, rfl⟩
  have hz₁ : d z₁ = 0 := by
    rw [hz₁def]
    change d ((z : G) * ((ϖ ^ (-k) : Subgroup.center G) : G)) = 0
    rw [hdmul, apply_zpow_of_central_add d hdmul, hϖ, hk]
    ring
  have hωz₁ := hωZ z₁ (hZ₀ z₁ hz₁)
  have hz : z = z₁ * ϖ ^ k := by
    rw [hz₁def, zpow_neg, inv_mul_cancel_right]
  have hb : (ω ϖ : ℂ) ≠ 0 := (ω ϖ).ne_zero
  have hbk : (ω ϖ : ℂ) ^ k ≠ 0 := zpow_ne_zero _ hb
  have hηz : (η z : ℂ) = ((χ ϖ : ℂ) * (ω ϖ : ℂ)⁻¹) ^ k := by
    rw [hη z, hk, zpow_mul, zpow_natCast, htn, map_inv, Units.val_inv_eq_inv_val]
  have hωz : (ω z : ℂ) = (ω z₁ : ℂ) * (ω ϖ : ℂ) ^ k := by
    rw [hz, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
  have hχz : (χ z : ℂ) = (χ z₁ : ℂ) * (χ ϖ : ℂ) ^ k := by
    rw [hz, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
  rw [hηz, hωz, hχz, hωz₁]
  calc ((χ ϖ : ℂ) * (ω ϖ : ℂ)⁻¹) ^ k * ((χ z₁ : ℂ) * (ω ϖ : ℂ) ^ k)
      = (χ z₁ : ℂ) * (χ ϖ : ℂ) ^ k * (((ω ϖ : ℂ) ^ k)⁻¹ * (ω ϖ : ℂ) ^ k) := by
        rw [mul_zpow, inv_zpow]
        ring
    _ = (χ z₁ : ℂ) * (χ ϖ : ℂ) ^ k := by rw [inv_mul_cancel₀ hbk, mul_one]

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant]

/-- **The twisted trace of the twist.** If `η(g) = t^{d g}`, the twisted trace of `π ⊗ η` at `φ`
is `∑_k t^k tr (π(1_{d = k} φ) ∘ A)`; in particular it is nonzero when that sum is. -/
theorem twistedDistribution_twist_ne_zero_of_degree {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ G V) (hπ : IsAdmissible π) (A : Module.End ℂ V)
    (d : G → ℤ) (hd : IsLocallyConstant d) (η : G →* ℂˣ) (t : ℂ)
    (hη : ∀ g, (η g : ℂ) = t ^ d g) (φ : SchwartzBruhat G) {s : Finset ℤ}
    (hs : φ = ∑ k ∈ s, sliceTest d hd k φ)
    (hsum : ∑ k ∈ s, t ^ k * twistedDistribution μ π hπ A (sliceTest d hd k φ) ≠ 0)
    (htw : IsAdmissible (Langlands.twist η π)) :
    twistedDistribution μ (Langlands.twist η π) htw A φ ≠ 0 := by
  have hker := isOpen_ker_of_degree d hd η t hη
  rw [twistedDistribution_twist_eq_comp μ π hπ A η hker htw, LinearMap.comp_apply]
  change twistedDistribution μ π hπ A (Distribution.multiplyTest _ φ) ≠ 0
  rw [apply_multiplyTest_eq_sum_slice _ d hd _ (fun k => t ^ k) (fun g => hη g) φ hs]
  exact hsum

end DegreeTwist

end Langlands.BaseChange
