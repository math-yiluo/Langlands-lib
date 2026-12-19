import Langlands.Endoscopy.SU21.NormSign
import Langlands.ClassFieldTheory.Local.Artin.FiniteArtin
import Langlands.LocalFactor.Abelian.GaussDual
import Langlands.Endoscopy.TateScale

/-! # The quadratic norm character and its central epsilon value

Proof of `NormSignStatement`: the norm character of a quadratic extension of `p`-adic fields is
the local Artin map followed by the sign of the Galois group of order two, and its central
epsilon value in the self-dual normalization is computed from Tate's dual and scaling
identities. -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalClassField
  Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.SU21

universe u v

section TwoSign

/-- In a group with two elements, two nontrivial elements multiply to one. -/
theorem mul_eq_one_of_card_eq_two {G : Type*} [Group G] (h : Nat.card G = 2) {a b : G}
    (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : G)).1 h
  have hab : b = a := (hy b hb).trans (hy a ha).symm
  rw [hab, ← pow_two, ← h, pow_card_eq_one']

/-- The complex unit `-1` is not `1`. -/
theorem units_neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  norm_num at h'

open Classical in
/-- The sign character of a group with two elements: `1` at the identity and `-1` at the
other element. -/
def twoSign {G : Type*} [Group G] (h : Nat.card G = 2) : G →* ℂˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    by_cases ha : a = 1
    · simp [ha]
    by_cases hb : b = 1
    · simp [hb]
    rw [ite_eq_left (mul_eq_one_of_card_eq_two h ha hb), ite_eq_right ha, ite_eq_right hb, neg_mul_neg, one_mul]

open Classical in
/-- `twoSign` is `-1` away from the identity. -/
theorem twoSign_of_ne_one {G : Type*} [Group G] (h : Nat.card G = 2) {g : G} (hg : g ≠ 1) :
    twoSign h g = -1 :=
  ite_eq_right hg

/-- `twoSign` takes the value `1` exactly at the identity. -/
theorem twoSign_eq_one_iff {G : Type*} [Group G] (h : Nat.card G = 2) (g : G) :
    twoSign h g = 1 ↔ g = 1 := by
  refine ⟨fun h1 => ?_, fun hg => by rw [hg, map_one]⟩
  by_contra hg
  rw [twoSign_of_ne_one h hg] at h1
  exact units_neg_one_ne_one h1

/-- Every value of `twoSign` has square one. -/
theorem twoSign_sq {G : Type*} [Group G] (h : Nat.card G = 2) (g : G) :
    twoSign h g ^ 2 = 1 := by
  by_cases hg : g = 1
  · rw [hg, map_one, one_pow]
  · rw [twoSign_of_ne_one h hg, neg_one_sq]

/-- A complex unit of square one other than `1` is `-1`. -/
theorem eq_neg_one_of_sq_eq_one {u : ℂˣ} (h2 : u ^ 2 = 1) (h1 : u ≠ 1) : u = -1 := by
  have h : (u : ℂ) * u = 1 := by
    rw [← sq, ← Units.val_pow_eq_pow_val, h2, Units.val_one]
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact absurd (Units.ext h) h1
  · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

/-- A complex unit of square one has absolute value one. -/
theorem norm_eq_one_of_sq_eq_one {u : ℂˣ} (h : u ^ 2 = 1) : ‖(u : ℂ)‖ = 1 := by
  have h2 : ‖(u : ℂ)‖ ^ 2 = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

end TwoSign

section Existence

/-- For a quadratic extension `L/K` of nonarchimedean local fields of characteristic zero there
is exactly one quasicharacter of `Kˣ` that is nontrivial, of square one, and has kernel the norm
group `N_{L/K}(Lˣ)`: the composite of the local Artin map with the sign of `Gal(L/K)`. -/
theorem existsUnique_isNormSign (K : Type u) (L : Type v) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [FiniteDimensional K L] :
    ∃! η : Quasicharacter K, IsNormSign L η := by
  have : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  have hcard : Nat.card Gal(L/K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have : Finite Gal(L/K) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have : Nontrivial Gal(L/K) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; norm_num)
  let φ := Langlands.ClassFieldTheory.Local.Artin.geometricFiniteArtin K L
  let η : Quasicharacter K :=
    { toMonoidHom := (twoSign hcard).comp φ.toMonoidHom
      continuous_toFun := by
        exact (continuous_of_discreteTopology (f := twoSign hcard)).comp φ.continuous }
  have hker : ∀ a, η a = 1 ↔ a ∈ normSubgroup K L := by
    intro a
    rw [← Langlands.ClassFieldTheory.Local.Artin.geometricFiniteArtin_ker K L,
      MonoidHom.mem_ker]
    exact twoSign_eq_one_iff hcard (φ a)
  have hsq : ∀ a, η a ^ 2 = 1 := fun a => twoSign_sq hcard (φ a)
  have hne : η ≠ 1 := by
    obtain ⟨g, hg⟩ := exists_ne (1 : Gal(L/K))
    obtain ⟨a, ha⟩ := Langlands.ClassFieldTheory.Local.Artin.geometricFiniteArtin_surjective K L g
    intro h1
    have h : η a = 1 := by rw [h1]; rfl
    apply hg
    rw [← ha]
    exact (twoSign_eq_one_iff hcard (φ a)).1 h
  refine ⟨η, ⟨hne, hsq, hker⟩, fun η' hη' => ?_⟩
  refine DFunLike.ext _ _ fun a => ?_
  by_cases ha : a ∈ normSubgroup K L
  · rw [(hη'.2.2 a).2 ha, (hker a).2 ha]
  · rw [eq_neg_one_of_sq_eq_one (hη'.2.1 a) (fun h => ha ((hη'.2.2 a).1 h)),
      eq_neg_one_of_sq_eq_one (hsq a) (fun h => ha ((hker a).1 h))]

end Existence

section Epsilon

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

/-- A Haar measure self-dual for `ψ` gives the integers the real mass `q ^ (-n / 2)`, where `n`
is the additive conductor of `ψ`. -/
theorem integerRing_toReal_of_isSelfDual (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx →
      (dx.measure (integerRing T)).toReal =
        (T.residueCardinality : ℝ) ^ (-(T.additiveConductor ψ : ℝ) / 2) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := IsTopologicalAddGroup.rightUniformSpace F.Carrier
  let := isUniformAddGroup_of_addCommGroup (G := F.Carrier)
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro hsd
  have hnorm := (LocalFactors.padicFourierNormalization p F T ψ.toAddChar
    ψ.continuous_toFun ψ.nontrivial _ (T.isGreatest_fractionalIdeal_triviality ψ)).2.1
    dx.measure dx.isAddHaar
  have hmass := hnorm.mp (by
    intro f hlc hcomp x
    have h := (hsd ⟨f, hlc, hcomp⟩).2 x
    change (∫ z, ψ.complex (z * x) *
      (∫ w, ψ.complex (w * z) * f w ∂dx.measure) ∂dx.measure) = f (-x) at h
    simpa only [Fourier.fourierIntegral_def, AddChar.inv_apply, neg_neg,
      Circle.smul_def, smul_eq_mul, UnitaryAdditiveCharacter.complex_apply] using h)
  have h' : dx.measure (integerRing T) =
      ENNReal.ofReal ((T.residueCardinality : ℝ) ^ (-(T.additiveConductor ψ : ℝ) / 2)) := by
    simpa [integerRing] using hmass
  rw [h', ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- For a quasicharacter `η` of square one, an additive character `ψ` and a Haar measure `dx`
self-dual for `ψ`, the central epsilon value `λ = ε(1/2, η, ψ, dx)` is nonzero, satisfies
`λ² = η(-1)`, and changes by the factor `η(-1)` when `ψ` is replaced by `x ↦ ψ(-x)`. -/
theorem quadraticLambda_spec (TF : F.TopologicalData)
    (η : @Quasicharacter F.Carrier _ TF.topology) (hη : ∀ a, η a ^ 2 = 1)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ TF.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ TF.topology (@borel F.Carrier TF.topology)) :
    letI := TF.topology
    letI := TF.valuativeRel
    letI := TF.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx →
      quadraticLambda TF η ψ dx ≠ 0 ∧
      quadraticLambda TF η ψ dx ^ 2 = (η (-1) : ℂ) ∧
      quadraticLambda TF η (ψ.scale (-1)) dx = (η (-1) : ℂ) * quadraticLambda TF η ψ dx := by
  let := TF.topology
  let := TF.valuativeRel
  let := TF.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro hsd
  have hq := residueCardinality_pos' TF
  have hχ : ConductorAt TF η (TF.multiplicativeConductor η) := (conductorAt_iff TF η _).mpr rfl
  have hψ : AdditiveConductorAt TF ψ.toAddChar (TF.additiveConductor ψ) :=
    (additiveConductorAt_iff TF ψ _).mpr rfl
  have hμ := integerRing_toReal_of_isSelfDual TF ψ dx hsd
  have hmass : (dx.measure (integerRing TF)).toReal * (dx.measure (integerRing TF)).toReal =
      (TF.residueCardinality : ℝ) ^ (-(TF.additiveConductor ψ)) := by
    rw [hμ, ← Real.rpow_add hq, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hdual := epsilonAt_mul_epsilonAt_inv TF (uniformizerUnit TF) η hχ ψ
    (TF.additiveConductor ψ) dx dx.measure hψ inferInstance hmass (1 / 2)
  -- `η⁻¹ = η` since `η` has square one.
  have hinv : η⁻¹ = η := by
    refine DFunLike.ext _ _ fun v => ?_
    change (η v)⁻¹ = η v
    exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hη v)
  -- `ψ⁻¹` is the character `x ↦ ψ(-x)`.
  have hpsi : ψ.toAddChar⁻¹ = (ψ.scale (-1)).toAddChar := by
    refine AddChar.ext _ _ fun x => ?_
    change ψ.toAddChar (-x) = ψ.toAddChar (((-1 : F.Carrierˣ) : F.Carrier) * x)
    rw [Units.val_neg, Units.val_one, neg_one_mul]
  have hord : TF.ord ((-1 : F.Carrierˣ) : F.Carrier) = 0 := by
    have h := TF.ord_mul (x := ((-1 : F.Carrierˣ) : F.Carrier))
      (y := ((-1 : F.Carrierˣ) : F.Carrier)) (Units.ne_zero _) (Units.ne_zero _)
    rw [← Units.val_mul, neg_one_mul, neg_neg, Units.val_one, TF.ord_one] at h
    omega
  have hcond : TF.additiveConductor (ψ.scale (-1)) = TF.additiveConductor ψ := by
    rw [TF.additiveConductor_scale ψ (-1), hord, add_zero]
  -- The second factor of the dual identity is the epsilon value of `x ↦ ψ(-x)`.
  have h2 : epsilonAt TF (uniformizerUnit TF) η⁻¹ ψ.toAddChar⁻¹ dx.measure
      (TF.multiplicativeConductor η) (TF.additiveConductor ψ) (1 - 1 / 2) =
      quadraticLambda TF η (ψ.scale (-1)) dx := by
    rw [hinv, hpsi, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, ← hcond]
    rfl
  have hprod : quadraticLambda TF η ψ dx * quadraticLambda TF η (ψ.scale (-1)) dx = 1 := by
    rw [← h2]
    exact hdual
  -- Scaling `ψ` by `-1` multiplies the epsilon value by `η(-1)`.
  have hnorm1 : (TF.normalizedAbsUnits (-1) : NNReal) = 1 := by
    apply NNReal.eq
    rw [TF.normalizedAbsUnits_coe, TF.normalizedAbs_of_ne_zero (Units.ne_zero _), hord,
      neg_zero, zpow_zero, NNReal.coe_one]
  have hmeas : (TateRecovery.scaledHaar TF dx (-1)).measure = dx.measure := by
    rw [TateRecovery.scaledHaar_measure, hnorm1, NNReal.sqrt_one, one_smul]
  have hscale := TateRecovery.epsilon_scale TF η ψ dx (-1) (1 / 2)
  rw [hmeas, sub_self, TateRecovery.absPower, zero_mul, Complex.exp_zero, mul_one] at hscale
  have hscale' : quadraticLambda TF η (ψ.scale (-1)) dx =
      (η (-1) : ℂ) * quadraticLambda TF η ψ dx := hscale
  have hc : ((η (-1) : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hη, Units.val_one]
  rw [hscale'] at hprod
  refine ⟨?_, ?_, hscale'⟩
  · intro h0
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  · linear_combination ((η (-1) : ℂˣ) : ℂ) * hprod - quadraticLambda TF η ψ dx ^ 2 * hc

end Epsilon

/-- The quadratic norm character exists uniquely, is unitary, and its central epsilon value
in the self-dual normalization is nonzero with square `η(-1)` and sign change `η(-1)` under
`ψ ↦ ψ(-·)`. -/
theorem normSign {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    NormSignStatement F E TF TE := by
  let := TF.topology
  let := TF.valuativeRel
  let := TF.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  exact fun _ => ⟨existsUnique_isNormSign F.Carrier E.Carrier, fun η hη =>
    ⟨fun a => norm_eq_one_of_sq_eq_one (hη.2.1 a),
      fun ψ dx hsd => quadraticLambda_spec TF η hη.2.1 ψ dx hsd⟩⟩

end Langlands.Endoscopy.SU21
