import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.PairedReductionHaarProof

/-! # A common positive subgroup normalization for paired local families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory Filter
open Langlands.AlgebraicGeometry.PointTopology Nonstandard Langlands.Ngo.Nonstandard
open scoped TensorProduct ValuativeRel _root_.Topology NNReal ENNReal CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] {A B : BasedDatum} {ψ : Isogeny A B}
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  {e : A.X ≃ₗ[ℤ] geometricCharacters T} {d : B.X ≃ₗ[ℤ] geometricCharacters U}

/-- A nonzero multiple realized over the field suffices for Galois equivariance. -/
theorem compatibleTori_of_multiple {n : ℕ} (hn : n ≠ 0) {f : T ⟶ U}
    (hf : RepresentsMultiple e d ψ.pull n f) : CompatibleTori ψ e d := by
  intro σ z
  have h (y : B.X) : (latticeAction e σ).baseChange ℚ (ψ.pull (ratMap B.X y)) =
      ψ.pull ((latticeAction d σ).baseChange ℚ (ratMap B.X y)) := by
    apply smul_right_injective A.XQ (show (n : ℚ) ≠ 0 by exact_mod_cast hn)
    simp only [Nat.cast_smul_eq_nsmul]
    rw [← map_nsmul, ← hf]
    change ratMap A.X (latticeAction e σ _) = n • ψ.pull (ratMap B.X (latticeAction d σ y))
    rw [← hf]
    simp only [latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, characterLattice.pullback_apply,
      characterLattice.galoisRepresentation_naturality]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul q x =>
    have he : q ⊗ₜ[ℤ] x = q • ratMap B.X x := by
      change _ = q • ((1 : ℚ) ⊗ₜ[ℤ] x)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, h, map_smul, map_smul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The residue prime in the equal-characteristic identity. -/
theorem paired_residue_char (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP F p] : ringChar 𝓀[F] = p := by
  have h : (p : ↥𝒪[F]) = 0 := by
    apply Subtype.ext
    simp
  have : CharP 𝓀[F] p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (IsLocalRing.residue ↥𝒪[F]), h, map_zero])
  exact ringChar.eq 𝓀[F] p

variable [IsAffine T.X.left] [IsAffine U.X.left]

/-- Any matching measures give the same positive finite mass to the two positive subgroups. -/
theorem paired_positive_mass (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (hp : GoodPrime ψ (ringChar 𝓀[F])) {dt : pointMeasure T} {du : pointMeasure U}
    (h : PairedHaar ψ e d dt du) :
    ∃ a : ℝ≥0, 0 < a ∧ dt (torusPositive T hT : Set (rationalPoints T.toGrp)) = ↑a ∧
      du (torusPositive U hU : Set (rationalPoints U.toGrp)) = ↑a := by
  have hc : CompatibleTori ψ e d := by
    obtain ⟨n, f, hn, hf, -⟩ := h
    have hn' : n ≠ 0 := fun he => (hp.1.coprime_iff_not_dvd.mp hn) (by rw [he]; exact dvd_zero _)
    exact compatibleTori_of_multiple hn' hf
  obtain ⟨_, hr, _, _, hs⟩ := pairedReductionHaar ψ e d hT hU hp hc
  have ha := (reductionHaar e hT).1
  obtain ⟨dt₀, ht, _⟩ := (reductionHaar e hT).2.1
  obtain ⟨du₀, hu, _⟩ := (reductionHaar d hU).2.1
  obtain ⟨a, hpos, rfl, rfl⟩ := (hs dt₀ du₀ ht hu).2 dt du h
  refine ⟨a * reductionMass e, mul_pos hpos ha, ?_, ?_⟩
  · rw [Measure.smul_apply, ht.2, ENNReal.coe_mul]; rfl
  · rw [Measure.smul_apply, hu.2, hr, ENNReal.coe_mul]; rfl

namespace LieSumData

open MulAction

/-- The intrinsic set of topologically unipotent elements in a stabilizer. -/
def positiveSet (D : LieSumData F) (c : D.C) : Set (stabilizer D.G (D.point c)) :=
  {x | Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)}

/-- Weight each quotient integral by the given measure of its positive subgroup. -/
def positiveValue (D : LieSumData F) (m : D.Measures) : ℂ :=
  D.value m (fun c => ((m.dt c (D.positiveSet c)).toNNReal : ℂ))

variable {D : LieSumData F}

/-- Topological group identifications preserve the test by iterated powers. -/
theorem positiveSet_eq (hT : IsTorus T.toGrp) (f : D.TorusIdentifications T) (c : D.C) :
    letI : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
    D.positiveSet c = (f c).symm ⁻¹' (torusPositive T hT : Set (rationalPoints T.toGrp)) := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  ext x
  change Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => (f c).symm x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)
  constructor
  · intro h
    simpa only [Function.comp_def, map_pow, map_one] using
      ((show Continuous (f c).symm from (f c).symm.continuous).tendsto 1).comp h
  · intro h
    simpa only [Function.comp_def, map_pow, map_one, ContinuousMulEquiv.apply_symm_apply] using
      ((show Continuous (f c) from (f c).continuous).tendsto 1).comp h

/-- Transport computes the intrinsic mass without a choice of compatible coordinates. -/
theorem InducedByTorus.positive_mass {f : D.TorusIdentifications T} {dt : pointMeasure T}
    {m : D.Measures} (h : InducedByTorus f dt m) (hT : IsTorus T.toGrp) (c : D.C) :
    m.dt c (D.positiveSet c) = dt (torusPositive T hT : Set (rationalPoints T.toGrp)) := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  let : MeasurableSpace (rationalPoints T.toGrp) := borel _
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  have ho := (torusPositive_properties T hT).1
  have hf : Measurable (f c).symm := (f c).symm.continuous.measurable
  rw [positiveSet_eq hT f c, ← Measure.map_apply hf ho.measurableSet, h c,
    Measure.map_map hf (show Measurable (f c) from (f c).continuous.measurable)]
  simp only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply, Measure.map_id']

/-- With one common mass the factor pulls out of the entire rational class sum. -/
theorem positiveValue_eq {m : D.Measures} {a : ℝ≥0}
    (h : ∀ c, m.dt c (D.positiveSet c) = ↑a) :
    D.positiveValue m = (a : ℂ) * D.value m (fun _ => 1) := by
  simp only [positiveValue, value, lieClassSum, h, ENNReal.toNNReal_coe, one_mul, Finset.mul_sum]

end LieSumData

open RootInduction
variable {Γ : Type*} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace StableLieFamily

variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  {v : V ≃ₗ[ℝ] RealCocharacters D} (L : StableLieFamily h π v)

/-- Ordinary values after normalizing the positive subgroup to mass one. -/
def positiveRow (b : RegularParameter π σ S) (i : (trivial h).Row) : ℂ :=
  (L.data b i).positiveValue (L.measures b i)

/-- The stable value computed from the same normalized ordinary values. -/
def positiveStable (b : RegularParameter π σ S) : ℂ :=
  (trivial h).tower.stable (L.positiveRow b) (full h)

theorem positiveStable_eq {b : RegularParameter π σ S}
    {X : ToralPoint D (SeparableClosure F)} {R : L.Chart b X} {dt : pointMeasure R.T}
    (hu : L.Uses R dt) {a : ℝ≥0}
    (hm : dt (torusPositive R.T R.hm.1 : Set (rationalPoints R.T.toGrp)) = ↑a) :
    L.positiveStable b = (a : ℂ) * L.stable b := by
  apply StableTower.stable_scale
  intro i
  obtain ⟨f, hf⟩ := hu i
  exact LieSumData.positiveValue_eq fun c => (hf.positive_mass R.hm.1 c).trans hm

end StableLieFamily

variable {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {v : V ≃ₗ[ℝ] RealCocharacters A}
  {L : StableLieFamily M.levi₁ π v} {N : StableLieFamily M.levi₂ π (v.trans (realPush ψ))}
  {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}

/-- Both stable values acquire the same positive multiplier. -/
theorem PairedAt.positiveStable (H : PairedAt M L N b c)
    (hp : GoodPrime ψ (ringChar 𝓀[F])) :
    ∃ a : ℝ≥0, 0 < a ∧ L.positiveStable b = (a : ℂ) * L.stable b ∧
      N.positiveStable c = (a : ℂ) * N.stable c := by
  obtain ⟨X, Y, -, -, -, R, Q, dt, du, h, ht, hu⟩ := H
  obtain ⟨a, ha, hr, hq⟩ := paired_positive_mass R.hm.1 Q.hm.1 hp h
  exact ⟨a, ha, L.positiveStable_eq ht hr, N.positiveStable_eq hu hq⟩

/-- The fixed-coroot comparison for an arbitrary matched pair can be tested
on the two intrinsic positive normalizations. -/
theorem PairedAt.positive_iff (H : PairedAt M L N b c) (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : ψ.LatticeCompatible p) :
    L.positiveStable b = (ρ.coefficient M : ℂ) * N.positiveStable c ↔
      L.stable b = (ρ.coefficient M : ℂ) * N.stable c := by
  have hg : GoodPrime ψ (ringChar 𝓀[F]) := by
    rw [paired_residue_char F p]
    exact (padicComparison ψ p).mpr hp
  obtain ⟨a, ha, hL, hN⟩ := H.positiveStable hg
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hL, hN, mul_left_comm (ρ.coefficient M : ℂ), mul_right_inj' hne]

end Langlands.Endoscopy.Weighted
