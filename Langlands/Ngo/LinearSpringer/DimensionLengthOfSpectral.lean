import Langlands.Ngo.LinearSpringer.DimensionLengthStatement
import Langlands.Ngo.LinearSpringer.SpectralNormalization
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Dimension as length for `GL_n` (Ngô §3.6.3), from the spectral statements

The statement `DimensionLengthStatement` is deduced from the statements on the spectral order
(`SpectralOrderStatement`) and on its normalization (`SpectralNormalizationStatement`). -/

universe u

namespace Langlands.Ngo.LinearSpringer

open IsLocalRing

/-- The residue field of `k[[t]]` is one-dimensional over the residue field of `k`. -/
theorem length_residueField_powerSeries (k : Type u) [Field k] :
    Module.length (ResidueField k) (ResidueField (PowerSeries k)) = 1 := by
  rw [← Module.length_eq_of_surjective (S := k) (M := ResidueField (PowerSeries k))
    (residue_surjective (R := k))]
  have hsurj : Function.Surjective (algebraMap k (ResidueField (PowerSeries k))) := by
    intro x
    obtain ⟨f, rfl⟩ := residue_surjective x
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    rw [IsScalarTower.algebraMap_apply k (PowerSeries k) (ResidueField (PowerSeries k)),
      ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  let e : k ≃ₗ[k] ResidueField (PowerSeries k) :=
    LinearEquiv.ofBijective (Algebra.linearMap k _) ⟨(algebraMap k _).injective, hsurj⟩
  rw [Module.length_eq_rank, ← e.rank_eq, Module.rank_self]
  simp

/-- Multiplying any given element of `E` by a suitable power of `t` puts it in the image of `B`. -/
theorem exists_pow_smul_eq_orderMap (hO : SpectralOrderStatement.{u}) {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (hd : 0 < P.natDegree)
    (hs : (genericPolynomial P).Separable) (x : E P) :
    ∃ m : ℕ, ∃ b : B P, (PowerSeries.X ^ m : PowerSeries k) • x = orderMap P b := by
  obtain ⟨-, -, -, -, ⟨e, he⟩, -⟩ := hO P hP hd hs
  obtain ⟨z, rfl⟩ := e.surjective x
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    obtain ⟨⟨r, s⟩, hrs⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries k)) c
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff (s : PowerSeries k) PowerSeries.X).mp s.2
    refine ⟨m, r • b, ?_⟩
    have hc : algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X ^ m) * c =
        algebraMap (PowerSeries k) (LaurentSeries k) r := by
      rw [hm, mul_comm]; exact hrs
    rw [← algebraMap_smul (LaurentSeries k), ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      hc, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, he]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨m₁, b₁, h₁⟩ := h₁
    obtain ⟨m₂, b₂, h₂⟩ := h₂
    refine ⟨m₁ + m₂, (PowerSeries.X ^ m₂ : PowerSeries k) • b₁ +
      (PowerSeries.X ^ m₁ : PowerSeries k) • b₂, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, ← h₁, ← h₂, smul_smul, smul_smul, ← pow_add,
      ← pow_add, smul_add, add_comm m₂ m₁]

/-- Some `t^N B♭` lies in the image of the order `B`. -/
theorem exists_conductor (hO : SpectralOrderStatement.{u})
    (hN : SpectralNormalizationStatement.{u}) {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (hd : 0 < P.natDegree)
    (hs : (genericPolynomial P).Separable) :
    ∃ N : ℕ, ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range := by
  have hfin : Module.Finite (PowerSeries k) (normalization P) := (hN P hP hd hs).1
  obtain ⟨S, hS⟩ := hfin.fg_top
  have hm : ∀ y : normalization P, ∃ m : ℕ, ∃ b : B P,
      (PowerSeries.X ^ m : PowerSeries k) • y = orderToNormalization P hP b := by
    intro y
    obtain ⟨m, b, h⟩ := exists_pow_smul_eq_orderMap hO P hP hd hs y.val
    exact ⟨m, b, Subtype.ext h⟩
  choose m b hb using hm
  let W := LinearMap.range (orderToNormalization P hP).toLinearMap
  refine ⟨S.sup m, fun x hx => ?_⟩
  have key : ∀ y : normalization P, (PowerSeries.X ^ S.sup m : PowerSeries k) • y ∈ W := by
    intro y
    have hy : y ∈ Submodule.span (PowerSeries k) (S : Set (normalization P)) := hS ▸ trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      have hle : m y ≤ S.sup m := Finset.le_sup hy
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hb]
      exact W.smul_mem _ ⟨b y, rfl⟩
    | zero => rw [smul_zero]; exact W.zero_mem
    | add y z _ _ hy hz => rw [smul_add]; exact W.add_mem hy hz
    | smul a y _ hy => rw [smul_comm]; exact W.smul_mem a hy
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨c, hc⟩ := key a
  refine ⟨c, ?_⟩
  rw [mul_comm, ← Algebra.smul_def]
  exact hc

/-- The variable `t` lies in the Jacobson radical of the normalization. -/
theorem algebraMap_X_mem_jacobson {k : Type u} [Field k] (P : Polynomial (PowerSeries k)) :
    algebraMap (PowerSeries k) (normalization P) PowerSeries.X ∈
      (⊥ : Ideal (normalization P)).jacobson := by
  rw [Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  have hc : (M.comap (algebraMap (PowerSeries k) (normalization P))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (Algebra.IsIntegral.isIntegral (R := PowerSeries k) (A := normalization P)) M
  have hX : (PowerSeries.X : PowerSeries k) ∈ maximalIdeal (PowerSeries k) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  rw [← eq_maximalIdeal hc] at hX
  exact hX

/-- `B♭ / t^N B♭` has finite length over `k[[t]]` when `B♭` is finite over `k[[t]]`. -/
theorem isFiniteLength_truncatedNormalization {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) [Module.Finite (PowerSeries k) (normalization P)]
    (N : ℕ) : IsFiniteLength (PowerSeries k) (truncatedNormalization P N) := by
  let R := PowerSeries k
  let S := R ⧸ Ideal.span {(PowerSeries.X : R) ^ N}
  have hS : IsFiniteLength R S :=
    isFiniteLength_quotient_span_singleton R
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero))
  have : IsArtinianRing S :=
    isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hS).2
  let φ : S →ₐ[R] truncatedNormalization P N :=
    Ideal.Quotient.liftₐ _ (Algebra.ofId R _) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem,
        map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  let : Algebra S (truncatedNormalization P N) := φ.toRingHom.toAlgebra
  have : IsScalarTower R S (truncatedNormalization P N) :=
    IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  have : Module.Finite R (truncatedNormalization P N) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (powerIdeal P N)).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Module.Finite S (truncatedNormalization P N) :=
    Module.Finite.of_restrictScalars_finite R S _
  have hA : IsArtinian R (truncatedNormalization P N) :=
    isArtinian_of_surjective_algebraMap (R := S)
      (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hA⟩

/-- Reduction modulo `t^N B♭` maps the units of `B♭` onto the units of `B♭ / t^N B♭`. -/
theorem units_map_truncation_surjective {k : Type u} [Field k] (P : Polynomial (PowerSeries k))
    (N : ℕ) :
    Function.Surjective (Units.map (Ideal.Quotient.mk (powerIdeal P N) :
      normalization P →* truncatedNormalization P N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have htop : powerIdeal P 0 = ⊤ := by
      rw [powerIdeal, pow_zero, map_one, Ideal.span_singleton_one]
    have : Subsingleton (truncatedNormalization P 0) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact fun u => ⟨1, Subsingleton.elim _ _⟩
  · have hJ : powerIdeal P N ≤ (⊥ : Ideal (normalization P)).jacobson := by
      rw [powerIdeal, Ideal.span_le, Set.singleton_subset_iff, map_pow]
      exact Ideal.pow_mem_of_mem _ (algebraMap_X_mem_jacobson P) N hN
    intro u
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : truncatedNormalization P N)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : truncatedNormalization P N)
    have hab : a * b - 1 ∈ (⊥ : Ideal (normalization P)).jacobson := by
      apply hJ
      rw [← Ideal.Quotient.eq, map_mul, ha, hb, map_one, Units.mul_inv]
    have hunit : IsUnit a := isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ hab)
    refine ⟨hunit.unit, Units.ext ?_⟩
    simpa using ha

/-- With `t^N B♭ ⊆ B`, an element of `B♭` whose reduction lies in the image of `B` lies in
`B`. -/
theorem mem_range_of_mk_mem {k : Type u} [Field k] (P : Polynomial (PowerSeries k))
    (hP : P.Monic) (N : ℕ)
    (hc : ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range) (x : normalization P)
    (hx : Ideal.Quotient.mk (powerIdeal P N) x ∈ truncatedOrder P hP N) :
    ∃ c : B P, orderToNormalization P hP c = x := by
  obtain ⟨c, hc'⟩ := (AlgHom.mem_range _).mp hx
  have hmem : orderToNormalization P hP c - x ∈ powerIdeal P N := by
    rw [← Ideal.Quotient.eq]
    exact hc'
  obtain ⟨d, hd⟩ := (AlgHom.mem_range _).mp (hc _ hmem)
  exact ⟨c - d, by rw [map_sub, hd, sub_sub_cancel]⟩

/-- With `t^N B♭ ⊆ B`, a unit of `B♭` reduces to a unit of the image of `B` exactly when it is
a unit of `B`. -/
theorem unit_criterion (hO : SpectralOrderStatement.{u}) {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (hd : 0 < P.natDegree)
    (hs : (genericPolynomial P).Separable) (N : ℕ)
    (hc : ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range)
    (u : (normalization P)ˣ) :
    (∃ a : (truncatedOrder P hP N)ˣ,
        Units.map ((truncatedOrder P hP N).val :
            truncatedOrder P hP N →* truncatedNormalization P N) a =
          Units.map (Ideal.Quotient.mk (powerIdeal P N) :
            normalization P →* truncatedNormalization P N) u) ↔
      ∃ b : (B P)ˣ, Units.map (orderToNormalization P hP : B P →* normalization P) b = u := by
  have hinj : Function.Injective (orderToNormalization P hP) := (hO P hP hd hs).2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨a, ha⟩
    have h1 : ((a : truncatedOrder P hP N) : truncatedNormalization P N) =
        Ideal.Quotient.mk (powerIdeal P N) (u : normalization P) := by
      simpa using congrArg Units.val ha
    have h2 : ((↑a⁻¹ : truncatedOrder P hP N) : truncatedNormalization P N) =
        Ideal.Quotient.mk (powerIdeal P N) (↑u⁻¹ : normalization P) := by
      simpa using congrArg (fun w => (w⁻¹ : (truncatedNormalization P N)ˣ).val) ha
    obtain ⟨c, hc1⟩ := mem_range_of_mk_mem P hP N hc _ (h1 ▸ (a : truncatedOrder P hP N).2)
    obtain ⟨d, hd1⟩ := mem_range_of_mk_mem P hP N hc _ (h2 ▸ (↑a⁻¹ : truncatedOrder P hP N).2)
    have hcd : c * d = 1 := hinj (by rw [map_mul, hc1, hd1, Units.mul_inv, map_one])
    have hdc : d * c = 1 := by rw [mul_comm]; exact hcd
    refine ⟨⟨c, d, hcd, hdc⟩, Units.ext ?_⟩
    simpa using hc1
  · rintro ⟨b, rfl⟩
    let f : B P →ₐ[PowerSeries k] truncatedOrder P hP N :=
      ((Ideal.Quotient.mkₐ (PowerSeries k) (powerIdeal P N)).comp
        (orderToNormalization P hP)).rangeRestrict
    exact ⟨Units.map (f : B P →* truncatedOrder P hP N) b, Units.ext rfl⟩

/-- If `B♭/B` has finite length over `k[[t]]`, this length is its dimension `δ` over `k`. -/
theorem length_normalizationQuotient_eq_delta {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic)
    (hQfin : IsFiniteLength (PowerSeries k) (normalizationQuotient P hP)) :
    Module.length (PowerSeries k) (normalizationQuotient P hP) = (delta P hP : ℕ∞) := by
  have hk := IsLocalRing.length_restrictScalars k (PowerSeries k) (normalizationQuotient P hP)
  rw [length_residueField_powerSeries, mul_one] at hk
  have hkfin : IsFiniteLength k (normalizationQuotient P hP) := by
    rw [← Module.length_ne_top_iff, hk, Module.length_ne_top_iff]
    exact hQfin
  have : IsNoetherian k (normalizationQuotient P hP) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hkfin).1
  rw [← hk, Module.length_eq_finrank]
  rfl

/-- With `t^N B♭ ⊆ B`, `B♭/B` is the quotient of `B♭ / t^N B♭` by the image of `B`. -/
noncomputable def normalizationQuotientEquiv {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (N : ℕ)
    (hc : ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range) :
    normalizationQuotient P hP ≃ₗ[PowerSeries k]
      truncatedNormalization P N ⧸ Subalgebra.toSubmodule (truncatedOrder P hP N) :=
  let T := Subalgebra.toSubmodule (truncatedOrder P hP N)
  let π : normalization P →ₗ[PowerSeries k] truncatedNormalization P N ⧸ T :=
    T.mkQ ∘ₗ (Ideal.Quotient.mkₐ (PowerSeries k) (powerIdeal P N)).toLinearMap
  have hπ : Function.Surjective π := T.mkQ_surjective.comp Ideal.Quotient.mk_surjective
  have hmem : ∀ x, x ∈ LinearMap.ker π ↔
      Ideal.Quotient.mk (powerIdeal P N) x ∈ truncatedOrder P hP N := fun x => by
    simp [π, T]
  have hker : LinearMap.range (orderToNormalization P hP).toLinearMap = LinearMap.ker π := by
    ext x
    rw [hmem]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · intro hx
      obtain ⟨c, hc'⟩ := mem_range_of_mk_mem P hP N hc x hx
      exact ⟨c, hc'⟩
  (Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective hπ)

/-- With `t^N B♭ ⊆ B` and `B♭ / t^N B♭` of finite length, `B♭/B` has finite length. -/
theorem isFiniteLength_normalizationQuotient {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (N : ℕ)
    (hc : ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range)
    (hfl : IsFiniteLength (PowerSeries k) (truncatedNormalization P N)) :
    IsFiniteLength (PowerSeries k) (normalizationQuotient P hP) :=
  (normalizationQuotientEquiv P hP N hc).symm.isFiniteLength
    (hfl.of_surjective (Submodule.mkQ_surjective _))

/-- With `t^N B♭ ⊆ B`, the length of `B♭ / t^N B♭` over `k[[t]]` exceeds the length of the
image of `B` by `δ`. -/
theorem length_truncatedNormalization {k : Type u} [Field k] (P : Polynomial (PowerSeries k))
    (hP : P.Monic) (N : ℕ)
    (hc : ∀ x ∈ powerIdeal P N, x ∈ (orderToNormalization P hP).range)
    (hfl : IsFiniteLength (PowerSeries k) (truncatedNormalization P N)) :
    Module.length (PowerSeries k) (truncatedNormalization P N) =
      Module.length (PowerSeries k) (truncatedOrder P hP N) + (delta P hP : ℕ∞) := by
  let T := Subalgebra.toSubmodule (truncatedOrder P hP N)
  have hex : Function.Exact (truncatedOrder P hP N).val.toLinearMap T.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
    ext x
    simp [T]
  rw [Module.length_eq_add_of_exact (truncatedOrder P hP N).val.toLinearMap T.mkQ
    Subtype.val_injective T.mkQ_surjective hex, ← (normalizationQuotientEquiv P hP N hc).length_eq,
    length_normalizationQuotient_eq_delta P hP (isFiniteLength_normalizationQuotient P hP N hc hfl)]

/-- The length and unit formulas for `GL_n` in Ngô §3.6.3, deduced from the statements on the spectral
order and on its normalization. -/
theorem dimensionLength_of_spectral (hO : SpectralOrderStatement.{u})
    (hN : SpectralNormalizationStatement.{u}) : DimensionLengthStatement.{u} := by
  intro k _ P hP hd hs
  have : Module.Finite (PowerSeries k) (normalization P) := (hN P hP hd hs).1
  refine ⟨exists_conductor hO hN P hP hd hs, fun N hc => ?_⟩
  have hfl := isFiniteLength_truncatedNormalization P N
  exact ⟨hfl, length_truncatedNormalization P hP N hc hfl,
    units_map_truncation_surjective P N, unit_criterion hO P hP hd hs N hc⟩

end Langlands.Ngo.LinearSpringer
