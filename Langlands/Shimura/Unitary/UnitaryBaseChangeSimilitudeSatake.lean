import Langlands.Shimura.Satake.CartanSatake
import Langlands.Shimura.Unitary.UnitaryBaseChangeGeometricExponents
import Langlands.Shimura.Unitary.UnitaryBaseChangeUnitaryIwasawa
import Langlands.Shimura.Unitary.KottwitzSatakeConvolution
import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-! # The multiplier-zero part of the similitude Satake transform

See `UnitaryBaseChangeSimilitudeSatake.md`.
-/

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.UnitaryFundamentalLemma

open CentralSimpleUnitaryData KottwitzUnramified KottwitzDual KottwitzLocal
open SatakeAlgebra LevelHecke

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
  {θ : ℂ →+* PadicAlgCl p} (C : GeometricChart c θ)

local notation "vₚ" => rationalPrimePlace p
local notation "U" => UnitaryPoints p D
local notation "G" => LocalPoints D.toSecondKindInvolution vₚ
local notation "J" => unitaryLevel c
local notation "j" => D.unitaryLocalInclusion vₚ
local notation "M" => AlgebraInvolution.Points.multiplier D.rationalInvolution (BaseField p)
local notation "Λ₀" => unitaryCocharacters E K vₚ n

private local instance : MulAction U (G ⧸ c.level) :=
  MulAction.compHom (G ⧸ c.level) j

omit [IsScalarTower E K A] in
private theorem unitaryLevel_eq_stabilizer :
    J = MulAction.stabilizer U ((1 : G) : G ⧸ c.level) := by
  ext x
  change j x ∈ c.level ↔ j x ∈ MulAction.stabilizer G ((1 : G) : G ⧸ c.level)
  rw [MulAction.stabilizer_quotient]

/-- The inclusion of unitary cosets into similitude cosets at the chart levels. -/
def unitaryCoset : U ⧸ J ↪ G ⧸ c.level where
  toFun := MulAction.ofQuotientStabilizer U ((1 : G) : G ⧸ c.level) ∘
    Subgroup.quotientEquivOfEq (unitaryLevel_eq_stabilizer c)
  inj' := (MulAction.injective_ofQuotientStabilizer U ((1 : G) : G ⧸ c.level)).comp
    (Subgroup.quotientEquivOfEq (unitaryLevel_eq_stabilizer c)).injective

omit [IsScalarTower E K A] in
private theorem unitaryCoset_mk (x : U) :
    unitaryCoset c (x : U ⧸ J) = (j x : G ⧸ c.level) := by
  change MulAction.ofQuotientStabilizer U ((1 : G) : G ⧸ c.level)
    (Subgroup.quotientEquivOfEq (unitaryLevel_eq_stabilizer c) (QuotientGroup.mk x)) = _
  rw [Subgroup.quotientEquivOfEq_mk, MulAction.ofQuotientStabilizer_mk]
  change j x • ((1 : G) : G ⧸ c.level) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

omit [IsScalarTower E K A] in
private theorem unitaryCoset_smul (x : U) (q : U ⧸ J) :
    unitaryCoset c (x • q) = j x • unitaryCoset c q := by
  let e := Subgroup.quotientEquivOfEq (unitaryLevel_eq_stabilizer c)
  have he : e (x • q) = x • e q := by
    induction q using QuotientGroup.induction_on with
    | H y => rfl
  change MulAction.ofQuotientStabilizer U ((1 : G) : G ⧸ c.level) (e (x • q)) =
    x • MulAction.ofQuotientStabilizer U ((1 : G) : G ⧸ c.level) (e q)
  rw [he, MulAction.ofQuotientStabilizer_smul]

omit [IsScalarTower E K A] in
private theorem mem_unitaryCosetRange_smul_iff {k : G} (hk : k ∈ c.level) (q : G ⧸ c.level) :
    k • q ∈ Set.range (unitaryCoset c) ↔ q ∈ Set.range (unitaryCoset c) := by
  have stable {l : G} (hl : l ∈ c.level) {q' : G ⧸ c.level}
      (hq' : q' ∈ Set.range (unitaryCoset c)) : l • q' ∈ Set.range (unitaryCoset c) := by
    obtain ⟨r, rfl⟩ := hq'
    induction r using QuotientGroup.induction_on with
    | H x =>
      have hM : M (l * j x * l⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, D.unitaryLocalInclusion_multiplier, mul_one, mul_inv_cancel]
      let y := D.unitaryLocalLift vₚ (l * j x * l⁻¹) hM
      refine ⟨(y : U ⧸ J), ?_⟩
      rw [unitaryCoset_mk, unitaryCoset_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
        D.unitaryLocalInclusion_lift, QuotientGroup.eq]
      rwa [show (l * j x * l⁻¹)⁻¹ * (l * j x) = l by group]
  refine ⟨fun h => ?_, stable hk⟩
  simpa only [inv_smul_smul] using stable (inv_mem hk) h

omit [IsScalarTower E K A] in
private theorem pointMatrices_unitary (x : U) (i : K →+* ℂ) :
    pointMatrices C (baseEmbedding p) (j x) i =
      ((chartUnit c x : MatrixProduct K vₚ n) (harrisPlace p θ i)).map (C.placeEmbedding i) :=
  C.extendsChart (j x).1.1 i

variable (I : IwasawaExponents hΦ C (baseEmbedding p) c.level)

private theorem exponent_unitaryCoset (q : U ⧸ J) :
    I.exponent (unitaryCoset c q) =
      unitaryGeometricExponent (Φ := Φ) θ ((unitaryChartValuation c hp).coset q) := by
  let m := (unitaryChartValuation c hp).coset q
  let a := unitaryGeometricExponent (Φ := Φ) θ m
  obtain ⟨t, u, ht, hu, hq⟩ :=
    ((unitaryIwasawaExponents c hp).exponent_spec q (unitaryExponentHom m)).mp rfl
  refine (I.exponent_spec _ _).mpr ⟨j t, j u, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · change baseEmbedding p (M (j t) : BaseField p) = (p : PadicAlgCl p) ^ a.1
    rw [D.unitaryLocalInclusion_multiplier, Units.val_one, map_one, show a.1 = 0 from m.2, zpow_zero]
  · intro x
    let i := cmFactorEmbeddingEquiv Φ hΦ x
    change pointMatrices C (baseEmbedding p) (j t) i = _
    rw [pointMatrices_unitary c C t i, ht (harrisPlace p θ i)]
    ext k l
    by_cases h : k = l
    · subst l
      have he := labelledExponent_embeddingCochar hΦ θ m.1 i k
      rw [labelledExponent, show i = cmFactorEmbeddingEquiv Φ hΦ x from rfl, Equiv.symm_apply_apply] at he
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, map_zpow₀, map_natCast]
      exact congrArg (fun z : ℤ => (p : PadicAlgCl p) ^ z) he.symm
    · rw [Matrix.map_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]
  · exact D.unitaryLocalInclusion_multiplier vₚ u
  · intro i k
    rw [pointMatrices_unitary c C, Matrix.map_apply, hu.1, map_one]
  · intro i k l h
    rw [pointMatrices_unitary c C, Matrix.map_apply, hu.2 _ _ _ h, map_zero]
  · rw [hq, unitaryCoset_mk, map_mul]

include hp in
/-- The similitude cosets of geometric multiplier exponent zero are precisely the unitary
cosets embedded at the chart levels. -/
private theorem mem_unitaryCosetRange_iff (q : G ⧸ c.level) :
    q ∈ Set.range (unitaryCoset c) ↔ (I.exponent q).1 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [exponent_unitaryCoset c hp hΦ C I]
    exact ((unitaryChartValuation c hp).coset x).2
  · intro h
    obtain ⟨t, u, ht, hu, hq⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
    have ht' : M t = 1 := by
      apply Units.ext
      apply (baseEmbedding p).injective
      change baseEmbedding p (M t : BaseField p) = baseEmbedding p (1 : BaseField p)
      simpa only [map_one, h, zpow_zero] using ht.1
    have htu : M (t * u) = 1 := by rw [map_mul, ht', hu.1, mul_one]
    exact ⟨(D.unitaryLocalLift vₚ (t * u) htu : U ⧸ J), by
      rw [unitaryCoset_mk, D.unitaryLocalInclusion_lift, hq]⟩

/-- Restriction of rational Hecke functions along the inclusion of unitary cosets. -/
def unitaryHeckeRestriction : LevelHeckeAlgebra ℚ c.level →ₗ[ℚ] LevelHeckeAlgebra ℚ J where
  toFun a := by
    let b := Finsupp.comapDomain (unitaryCoset c) (heckeFun a) (unitaryCoset c).injective.injOn
    refine ⟨b, (Representation.mem_invariants _ _).mpr ?_⟩
    intro k
    ext q
    change Langlands.Induction.permutation ℚ U (U ⧸ J) ℚ (k : U) b q = b q
    rw [Langlands.Induction.permutation_apply]
    change heckeFun a (unitaryCoset c ((k : U)⁻¹ • q)) = heckeFun a (unitaryCoset c q)
    rw [unitaryCoset_smul, heckeFun_smul a
      (show j ((k : U)⁻¹) ∈ c.level from (unitaryLevel c).inv_mem k.2)]
  map_add' _ _ := by
    apply Subtype.ext
    ext q
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    ext q
    rfl

omit [IsScalarTower E K A] in
private theorem unitaryHeckeRestriction_apply (a : LevelHeckeAlgebra ℚ c.level) (q : U ⧸ J) :
    heckeFun (unitaryHeckeRestriction c a) q = heckeFun a (unitaryCoset c q) := rfl

omit [IsScalarTower E K A] in
private theorem push_unitaryHeckeRestriction (a : LevelHeckeAlgebra ℚ c.level)
    (ha : ↑(heckeFun a).support ⊆ Set.range (unitaryCoset c)) :
    (heckeFun (unitaryHeckeRestriction c a)).mapDomain (unitaryCoset c) = heckeFun a :=
  Finsupp.mapDomain_comapDomain (unitaryCoset c) (unitaryCoset c).injective _ ha

omit [IsScalarTower E K A] in
theorem unitaryHeckeRestriction_one : unitaryHeckeRestriction c 1 = 1 := by
  classical
  apply Subtype.ext
  ext q
  change heckeFun (unitaryHeckeRestriction c 1) q = heckeFun (1 : LevelHeckeAlgebra ℚ J) q
  rw [unitaryHeckeRestriction_apply]
  change Finsupp.single ((1 : G) : G ⧸ c.level) (1 : ℚ) (unitaryCoset c q) =
    Finsupp.single ((1 : U) : U ⧸ J) (1 : ℚ) q
  rw [← map_one j, ← unitaryCoset_mk, Finsupp.single_apply, Finsupp.single_apply]
  simp only [(unitaryCoset c).injective.eq_iff]

omit [IsScalarTower E K A] in
private theorem heckeFun_unitaryCoset_inv_out (b : LevelHeckeAlgebra ℚ c.level) (q z : U ⧸ J) :
    heckeFun b ((Quotient.out (unitaryCoset c q) : G)⁻¹ • unitaryCoset c z) =
      heckeFun b (unitaryCoset c ((Quotient.out q : U)⁻¹ • z)) := by
  let x : G := j (Quotient.out q)
  let y : G := Quotient.out (unitaryCoset c q)
  have hxy : (x : G ⧸ c.level) = (y : G ⧸ c.level) := by
    rw [← unitaryCoset_mk]
    exact (congrArg (unitaryCoset c) (Quotient.out_eq q)).trans
      (Quotient.out_eq (unitaryCoset c q)).symm
  have hk : y⁻¹ * x ∈ c.level := QuotientGroup.eq.mp hxy.symm
  rw [unitaryCoset_smul, map_inv]
  change heckeFun b (y⁻¹ • unitaryCoset c z) = heckeFun b (x⁻¹ • unitaryCoset c z)
  rw [show y⁻¹ = (y⁻¹ * x) * x⁻¹ by group, mul_smul, heckeFun_smul b hk]

omit [IsScalarTower E K A] in
/-- Convolution restricts to the unitary cosets when its first factor is supported there. -/
theorem unitaryHeckeRestriction_mul (a b : LevelHeckeAlgebra ℚ c.level)
    (ha : ↑(heckeFun a).support ⊆ Set.range (unitaryCoset c)) :
    unitaryHeckeRestriction c (a * b) = unitaryHeckeRestriction c a * unitaryHeckeRestriction c b := by
  apply Subtype.ext
  ext z
  change heckeFun (unitaryHeckeRestriction c (a * b)) z =
    heckeFun (unitaryHeckeRestriction c a * unitaryHeckeRestriction c b) z
  rw [unitaryHeckeRestriction_apply]
  change (heckeMul ℚ c.level c.level c.level a b : G ⧸ c.level →₀ ℚ) (unitaryCoset c z) =
    (heckeMul ℚ J J J (unitaryHeckeRestriction c a) (unitaryHeckeRestriction c b) : U ⧸ J →₀ ℚ) z
  rw [heckeMul_apply c.level c.level c.level (show HeckeSpace ℚ c.level c.level from a)
    (show HeckeSpace ℚ c.level c.level from b) (unitaryCoset c z),
    heckeMul_apply J J J (show HeckeSpace ℚ J J from unitaryHeckeRestriction c a)
      (show HeckeSpace ℚ J J from unitaryHeckeRestriction c b) z]
  change (heckeFun a).sum
      (fun q r => r * heckeFun b ((Quotient.out q : G)⁻¹ • unitaryCoset c z)) =
    (heckeFun (unitaryHeckeRestriction c a)).sum
      (fun q r => r * heckeFun (unitaryHeckeRestriction c b) ((Quotient.out q : U)⁻¹ • z))
  rw [← push_unitaryHeckeRestriction c a ha,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finsupp.sum_congr fun q r => by
    simp only [unitaryHeckeRestriction_apply, heckeFun_unitaryCoset_inv_out]

private def multiplierZeroProjection (a : LevelHeckeAlgebra ℚ c.level) :
    LevelHeckeAlgebra ℚ c.level := by
  let b := (heckeFun a).filter (fun q => (I.exponent q).1 = 0)
  refine ⟨b, (Representation.mem_invariants _ _).mpr ?_⟩
  intro k
  ext q
  obtain ⟨x, rfl⟩ : ∃ x : G ⧸ c.level, q = (k : G) • x :=
    ⟨(k : G)⁻¹ • q, (smul_inv_smul _ _).symm⟩
  change Finsupp.mapDomain (fun q : G ⧸ c.level => (k : G) • q) b ((k : G) • x) = b ((k : G) • x)
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective (k : G))]
  change (heckeFun a).filter _ x = (heckeFun a).filter _ ((k : G) • x)
  have h : (I.exponent ((k : G) • x)).1 = 0 ↔ (I.exponent x).1 = 0 := by
    rw [← mem_unitaryCosetRange_iff c hp hΦ C I, ← mem_unitaryCosetRange_iff c hp hΦ C I]
    exact mem_unitaryCosetRange_smul_iff c k.2 x
  simp only [Finsupp.filter_apply, h, heckeFun_smul a k.2]

omit [IsScalarTower E K A] in
private theorem mapDomain_filter_multiplier (f : G ⧸ c.level →₀ ℚ) :
    (f.filter (fun q => (I.exponent q).1 = 0)).mapDomain I.exponent =
      (f.mapDomain I.exponent).filter (fun a => a.1 = 0) := by
  induction f using Finsupp.induction_linear with
  | zero => simp only [Finsupp.filter_zero, Finsupp.mapDomain_zero]
  | add f g hf hg => simp only [Finsupp.filter_add, Finsupp.mapDomain_add, hf, hg]
  | single q r =>
    by_cases h : (I.exponent q).1 = 0
    · rw [Finsupp.filter_single_of_pos (fun q' => (I.exponent q').1 = 0) h,
        Finsupp.mapDomain_single, Finsupp.filter_single_of_pos (fun m : Cocharacter E n => m.1 = 0) h]
    · rw [Finsupp.filter_single_of_neg (fun q' => (I.exponent q').1 = 0) h,
        Finsupp.mapDomain_single, Finsupp.filter_single_of_neg (fun m : Cocharacter E n => m.1 = 0) h,
        Finsupp.mapDomain_zero]

private theorem satakeTransform_multiplierZeroProjection (a : LevelHeckeAlgebra ℚ c.level) :
    satakeTransform hΦ C (baseEmbedding p) 1 I (multiplierZeroProjection c hp hΦ C I a) =
      (satakeTransform hΦ C (baseEmbedding p) 1 I a).filter (fun m => m.1 = 0) := by
  ext m
  rw [satakeTransform_apply, Finsupp.filter_apply]
  change ((((heckeFun a).filter (fun q => (I.exponent q).1 = 0)).mapDomain I.exponent m : ℚ) : ℂ) * _ =
    if m.1 = 0 then satakeTransform hΦ C (baseEmbedding p) 1 I a m else 0
  rw [mapDomain_filter_multiplier c hΦ C I, Finsupp.filter_apply, satakeTransform_apply]
  split_ifs <;> simp

include hp in
/-- Injectivity of Satake forces support on the unitary cosets when the Satake polynomial
has multiplier exponent zero. -/
theorem unitaryCoset_support_of_satake
    (hI : Function.Injective (satakeTransform hΦ C (baseEmbedding p) 1 I))
    (a : LevelHeckeAlgebra ℚ c.level)
    (ha : ∀ m ∈ (satakeTransform hΦ C (baseEmbedding p) 1 I a).support, m.1 = 0) :
    ↑(heckeFun a).support ⊆ Set.range (unitaryCoset c) := by
  have h : multiplierZeroProjection c hp hΦ C I a = a := by
    apply hI
    rw [satakeTransform_multiplierZeroProjection]
    exact (Finsupp.filter_eq_self_iff _ _).mpr fun m hm => ha m (Finsupp.mem_support_iff.mpr hm)
  intro q hq
  apply (mem_unitaryCosetRange_iff c hp hΦ C I q).mpr
  by_contra hn
  have hz : heckeFun (multiplierZeroProjection c hp hΦ C I a) q = 0 := by
    exact Finsupp.filter_apply_neg _ _ hn
  rw [h] at hz
  exact (Finsupp.mem_support_iff.mp hq) hz

/-- The unitary Satake transform expressed in the multiplier-one cocharacter lattice. -/
def unitaryLatticeSatake (f : LevelHeckeAlgebra ℚ J) : Λ₀ →₀ ℂ :=
  (heckeFun f).sum fun q x =>
    let m := (unitaryChartValuation c hp).coset q
    Finsupp.single m ((x : ℂ) * (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^
      (-rhoPairing (unitaryExponentHom m)))

theorem unitarySatake_eq_mapDomain (f : LevelHeckeAlgebra ℚ J) :
    unitarySatake c (unitaryIwasawaExponents c hp) f =
      (unitaryLatticeSatake c hp f).mapDomain unitaryExponentHom := by
  classical
  simp only [unitarySatake, unitaryLatticeSatake, Finsupp.sum, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single]
  rfl

include hp hΦ in
theorem unitarySatakeWeight_geometricExponent (m : Λ₀) :
    (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing (unitaryExponentHom m)) =
      (Real.sqrt (p : ℝ) : ℂ) ^ (-twoRhoPairing (unitaryGeometricExponent (Φ := Φ) θ m)) := by
  rw [rhoPairing_unitaryGeometricExponent hΦ θ hp, ← mul_neg, zpow_mul]
  congr 1
  change (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ ((2 : ℕ) : ℤ) = _
  rw [zpow_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- On Hecke functions supported on the unitary cosets, geometric Satake agrees with
the geometric pushforward of unitary Satake. -/
theorem satakeTransform_unitaryHeckeRestriction (a : LevelHeckeAlgebra ℚ c.level)
    (ha : ↑(heckeFun a).support ⊆ Set.range (unitaryCoset c)) :
    satakeTransform hΦ C (baseEmbedding p) 1 I a =
      (unitaryLatticeSatake c hp (unitaryHeckeRestriction c a)).mapDomain
        (unitaryGeometricExponent (Φ := Φ) θ) := by
  classical
  let W (b : Cocharacter E n) := (Real.sqrt (p : ℝ) : ℂ) ^ (-twoRhoPairing b)
  have hsum : satakeTransform hΦ C (baseEmbedding p) 1 I a =
      (heckeFun a).sum fun q x => Finsupp.single (I.exponent q) ((x : ℂ) * W (I.exponent q)) := by
    simp only [satakeTransform, W, Nat.cast_one, neg_one_mul]
  rw [hsum, ← push_unitaryHeckeRestriction c a ha, Finsupp.sum_mapDomain_index]
  · simp only [unitaryLatticeSatake, Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [exponent_unitaryCoset c hp hΦ C I, unitarySatakeWeight_geometricExponent hp hΦ]
  · intro q
    simp
  · intro q x y
    rw [Rat.cast_add, add_mul, Finsupp.single_add]

end Langlands.Shimura.UnitaryFundamentalLemma
