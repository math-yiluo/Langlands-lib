import Langlands.Shimura.Unitary.KottwitzOrdinaryCayleyNeighborhood
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Haar volumes of small Cayley boxes in the ordinary centralizer -/

noncomputable section

open NumberField MeasureTheory Topology
open scoped TensorProduct ENNReal Valued

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.HarmonicAnalysis Langlands.TraceFormula

variable {p : ℕ} [Fact p.Prime]

set_option hygiene false in
local notation "F" => BaseField p
set_option hygiene false in
local notation "O" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers
  ℚ (rationalPrimePlace p)

private local instance : NontriviallyNormedField F :=
  Valued.toNontriviallyNormedField F (WithZero (Multiplicative ℤ))

attribute [local instance] baseField_properSpace

private def coordinateLattice (d m : ℕ) : AddSubgroup (Fin d → F) :=
  (IsUltrametricDist.closedBall_openAddSubgroup (Fin d → F)
    (pow_pos (baseField_norm_natCast_pos p) m)).toAddSubgroup

private theorem mem_coordinateLattice {d m : ℕ} {a : Fin d → F} :
    a ∈ coordinateLattice (p := p) d m ↔ ‖a‖ ≤ ‖(p : F)‖ ^ m :=
  mem_closedBall_zero_iff

private theorem scaledIntegral_mem_coordinateLattice {d m : ℕ} (a : Fin d → O) :
    (fun i => (p : F) ^ m * (a i : F)) ∈ coordinateLattice (p := p) d m :=
  mem_coordinateLattice.mpr ((exists_eq_pow_mul_iff m _).mp ⟨a, rfl⟩)

private def scaledIntegralCoordinates (d m : ℕ) :
    (Fin d → O) ≃+ coordinateLattice (p := p) d m := by
  let f : (Fin d → O) →+ coordinateLattice (p := p) d m :=
    { toFun := fun a => ⟨_, scaledIntegral_mem_coordinateLattice a⟩
      map_zero' := by ext i; simp
      map_add' := by intro a b; ext i; simp [mul_add] }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    funext i
    apply Subtype.ext
    exact mul_left_cancel₀ (pow_ne_zero m (baseField_natCast_ne_zero p))
      (congrArg (fun c : coordinateLattice (p := p) d m => c.val i) hab)
  · intro a
    obtain ⟨b, hb⟩ := (exists_eq_pow_mul_iff m a.val).mpr (mem_coordinateLattice.mp a.property)
    exact ⟨b, Subtype.ext hb.symm⟩

private theorem card_coordinateLattice_quotient (d m k : ℕ) :
    Nat.card (coordinateLattice (p := p) d m ⧸
      (coordinateLattice (p := p) d (m + k)).addSubgroupOf (coordinateLattice (p := p) d m)) =
      p ^ (k * d) := by
  let e := scaledIntegralCoordinates (p := p) d m
  let ι : O ≃ₐ[ℤ] ℤ_[p] :=
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.toAlgEquiv
  let reduction : O →+* ZMod (p ^ k) := (PadicInt.toZModPow k).comp ι.toRingHom
  have hred (a : O) : reduction a = 0 ↔ ∃ b : O, a = (p : O) ^ k * b := by
    change (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) (ι a) = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨ι.symm b, ι.injective ?_⟩
      simpa only [map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply] using hb
    · rintro ⟨b, rfl⟩
      exact ⟨ι b, by simp only [map_mul, map_pow, map_natCast]⟩
  let f : coordinateLattice (p := p) d m →+ (Fin d → ZMod (p ^ k)) :=
    { toFun := fun a i => reduction (e.symm a i)
      map_zero' := by funext i; simp
      map_add' := by intro a b; funext i; simp }
  have hf : Function.Surjective f := by
    intro a
    have hs : Function.Surjective reduction :=
      (ZMod.ringHom_surjective (PadicInt.toZModPow k)).comp ι.surjective
    choose b hb using fun i => hs (a i)
    refine ⟨e b, funext fun i => ?_⟩
    change reduction (e.symm (e b) i) = a i
    simpa only [e.symm_apply_apply] using hb i
  have hk : f.ker = (coordinateLattice (p := p) d (m + k)).addSubgroupOf
      (coordinateLattice (p := p) d m) := by
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    rw [AddMonoidHom.mem_ker]
    change (fun i => reduction (e.symm (e b) i)) = 0 ↔
      (e b).val ∈ coordinateLattice (p := p) d (m + k)
    rw [e.symm_apply_apply, mem_coordinateLattice, ← exists_eq_pow_mul_iff]
    change (fun i => reduction (b i)) = 0 ↔
      ∃ c : Fin d → O, (fun i => (p : F) ^ m * (b i : F)) =
        fun i => (p : F) ^ (m + k) * (c i : F)
    constructor
    · intro hb
      choose c hc using fun i => (hred (b i)).mp (congrFun hb i)
      exact ⟨c, funext fun i => by simp [hc i, pow_add, mul_assoc]⟩
    · rintro ⟨c, hc⟩
      funext i
      apply (hred (b i)).mpr
      refine ⟨c i, Subtype.ext ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero m (baseField_natCast_ne_zero p))
      simpa [pow_add, mul_assoc] using congrFun hc i
  rw [← hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin, ZMod.card, ← pow_mul]

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A}

local notation "G" x => twistedCentralizer (MonoidHom.id _) x

/-- In a tangent basis at an ordinary point with commutative centralizer algebra, the level `m`
box is compact and its Haar volume is a positive constant times `p^(-m*d)` for all large `m`. -/
theorem exists_measure_cayleyBox_base (x : σ.rationalInvolution.Points F)
    (hcomm : ∀ a ∈ Subalgebra.centralizer F {(x.1.1 : F ⊗[ℚ] A)},
      ∀ b ∈ Subalgebra.centralizer F {(x.1.1 : F ⊗[ℚ] A)}, Commute a b)
    {d : ℕ} {b : Fin d → (F ⊗[ℚ] A) × F}
    (hb : IsCentralizerTangentBasis (p := p) (AlgHom.id ℚ F) x b)
    (μ : Measure (G x)) [μ.IsHaarMeasure] :
    ∃ scale : NNReal, 0 < scale ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      IsCompact (cayleyBox (p := p) (MonoidHom.id _) x b m) ∧
      μ (cayleyBox (p := p) (MonoidHom.id _) x b m) =
        (scale : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * d) := by
  obtain ⟨r, hr, hR⟩ := exists_isUltrametricGroupChart_cayley_base x hcomm hb
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hr (baseField_norm_natCast_lt_one p)
  let q := ‖(p : F)‖
  have hq : 0 < q := baseField_norm_natCast_pos p
  have hq' : q ≤ 1 := (baseField_norm_natCast_lt_one p).le
  let B := cayleyBox (p := p) (MonoidHom.id _) x b
  have hB (n : ℕ) : B n = chartImage (fun (a : Fin d → F) (g : G x) =>
      IsCayleyPoint (∑ i, a i • b i) g.val) (coordinateLattice (p := p) d n) :=
    cayleyBox_eq_chartImage x b n
  have hrad {m : ℕ} (hm : m₀ ≤ m) : q ^ m ≤ r :=
    (pow_le_pow_of_le_one hq.le hq' hm).trans hm₀.le
  have hcompact {m : ℕ} (hm : m₀ ≤ m) : IsCompact (B m) := by
    rw [hB m]
    exact isCompact_chartImage_cayley_base (p := p) x b (isCompact_closedBall _ _) fun a ha =>
      hR.exists_point a ((mem_closedBall_zero_iff.mp ha).trans (hrad hm))
  have hpos : 0 < μ (B m₀) := by
    apply μ.measure_pos_of_mem_nhds (x := (1 : G x))
    rw [hB m₀]
    exact chartImage_cayley_base_mem_nhds_one (p := p) (σ := σ) x hb (pow_pos hq m₀)
  let N := (p : ℝ≥0∞)
  have hN0 : N ≠ 0 := by
    change (p : ℝ≥0∞) ≠ 0
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hNtop (k : ℕ) : N ^ k ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  let s := μ (B m₀) * N ^ (m₀ * d)
  have hs : s ≠ ⊤ := ENNReal.mul_ne_top (hcompact le_rfl).measure_lt_top.ne (hNtop _)
  have hs0 : s ≠ 0 := mul_ne_zero hpos.ne' (pow_ne_zero _ hN0)
  refine ⟨s.toNNReal, pos_iff_ne_zero.mpr ?_, m₀, ?_⟩
  · exact fun hz => (ENNReal.toNNReal_eq_zero_iff s).mp hz |>.elim hs0 hs
  · intro m hm
    refine ⟨hcompact hm, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    let X := coordinateLattice (p := p) d m₀
    let Y := coordinateLattice (p := p) d (m₀ + k)
    have hYX : Y ≤ X := fun a ha => mem_coordinateLattice.mpr
      ((mem_coordinateLattice.mp ha).trans (pow_le_pow_of_le_one hq.le hq' hm))
    have : Finite (X ⧸ Y.addSubgroupOf X) := by
      apply Nat.finite_of_card_ne_zero
      rw [show Nat.card (X ⧸ Y.addSubgroupOf X) = p ^ (k * d) from
        card_coordinateLattice_quotient d m₀ k]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hT2 : T2Space (G x) :=
      letI := AlgebraInvolution.points_t2Space σ.rationalInvolution F
      inferInstance
    have hmvol := hR.measure_chartImage μ (X := X) (Y := Y)
      (fun a ha => (mem_coordinateLattice.mp ha).trans hm₀.le) hYX
      (fun _ => mem_coordinateLattice) (hB _ ▸ (hcompact hm).isClosed.measurableSet)
    rw [← hB m₀, ← hB (m₀ + k), card_coordinateLattice_quotient,
      Nat.cast_pow] at hmvol
    change μ (B m₀) = N ^ (k * d) * μ (B (m₀ + k)) at hmvol
    have hmul : μ (B (m₀ + k)) * N ^ ((m₀ + k) * d) = s := by
      dsimp only [s]
      rw [hmvol, Nat.add_mul, pow_add]
      ac_rfl
    apply (ENNReal.mul_left_inj (pow_ne_zero _ hN0) (hNtop _)).mp
    rw [hmul, ENNReal.coe_toNNReal hs, ← ENNReal.inv_pow, mul_assoc,
      ENNReal.inv_mul_cancel (pow_ne_zero _ hN0) (hNtop _), mul_one]

end Langlands.Shimura.KottwitzLocal
