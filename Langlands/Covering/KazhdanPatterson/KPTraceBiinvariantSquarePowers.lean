import Langlands.Covering.KazhdanPatterson.KPTraceBiinvariantBumps
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Convolution

/-! # Bi-invariant square powers at the infinite places

The local maximal compact `kpInfiniteCompactAt n v` at an infinite place is a subgroup of
`GL_n(K_v)` (`kpInfiniteCompactSubgroup`). For a local test `b` invariant on both sides under
it, the positive square `b^♯ ⋆ b` and all its convolution powers are again bi-invariant. In
particular the square powers of the radial bumps `kpInfiniteRadialBump` detecting a source
spherical at infinity are bi-invariant at every infinite place
(`exists_kpBiinvariantSquarePowers`). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary KPArchRadial
open Langlands.Hecke Langlands.HarishChandraSchwartz
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical CompactlySupported ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "I" => NumberField.InfinitePlace K

private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩

section Subgroup
variable (n : ℕ) (v : NumberField.InfinitePlace K)

/-- The local maximal compact `kpInfiniteCompactAt n v` at an infinite place, as a subgroup of
`GL_n(K_v)`: the inverse image of `standardInfiniteCompact K n` under the inclusion of the
`v`-coordinate. -/
def kpInfiniteCompactSubgroup : Subgroup (GeneralLinear n v.Completion) where
  carrier := kpInfiniteCompactAt n v
  one_mem' := by
    change (infiniteAdelicGLCoordinates K n).symm (Pi.mulSingle v 1) ∈ standardInfiniteCompact K n
    rw [Pi.mulSingle_one, map_one]
    exact one_mem _
  mul_mem' {a b} ha hb := by
    change (infiniteAdelicGLCoordinates K n).symm (Pi.mulSingle v (a * b)) ∈
      standardInfiniteCompact K n
    rw [Pi.mulSingle_mul, map_mul]
    exact mul_mem ha hb
  inv_mem' {a} ha := by
    change (infiniteAdelicGLCoordinates K n).symm (Pi.mulSingle v a⁻¹) ∈
      standardInfiniteCompact K n
    rw [Pi.mulSingle_inv, map_inv]
    exact inv_mem ha

theorem coe_kpInfiniteCompactSubgroup :
    (kpInfiniteCompactSubgroup n v : Set (GeneralLinear n v.Completion)) =
      kpInfiniteCompactAt n v := rfl

theorem mem_kpInfiniteCompactSubgroup {g : GeneralLinear n v.Completion} :
    g ∈ kpInfiniteCompactSubgroup n v ↔ g ∈ kpInfiniteCompactAt n v := Iff.rfl

/-- The radial bumps are bi-invariant under the local maximal compact. -/
theorem isBiInvariant_kpInfiniteRadialBump (C : ℝ) :
    IsBiInvariant (kpInfiniteCompactSubgroup n v) (kpInfiniteRadialBump n v C) :=
  fun _ hk _ hk' g => kpInfiniteRadialBump_mul_mul n v C hk hk' g

end Subgroup

section Local
variable {r : ℕ} {v : NumberField.InfinitePlace K}

omit [NumberField K] in
/-- `b ↦ b^♯`, `b^♯(x) = conj (b x⁻¹)`, preserves bi-invariance under a subgroup. -/
theorem isBiInvariant_infiniteConjInvTest {n : ℕ} {H : Subgroup (GeneralLinear n v.Completion)}
    {b : C_c(GeneralLinear n v.Completion, ℂ)} (hb : IsBiInvariant H b) :
    IsBiInvariant H (infiniteConjInvTest v n b) := by
  intro k hk k' hk' g
  rw [infiniteConjInvTest_apply, infiniteConjInvTest_apply,
    show (k * g * k')⁻¹ = k'⁻¹ * g⁻¹ * k⁻¹ by group, hb _ (H.inv_mem hk') _ (H.inv_mem hk)]

variable (m : Measure (GeneralLinear (r+1) v.Completion)) [m.IsHaarMeasure]
  {H : Subgroup (GeneralLinear (r+1) v.Completion)} {b : C_c(GeneralLinear (r+1) v.Completion, ℂ)}

omit [NumberField K] in
/-- The positive square `b^♯ ⋆ b` of a bi-invariant test is bi-invariant. -/
theorem isBiInvariant_kpLocalSquare (hb : IsBiInvariant H b) :
    IsBiInvariant H (kpLocalSquare v m b) := by
  have h := (isBiInvariant_infiniteConjInvTest hb).convolution (μ := m) hb
  intro k hk k' hk' g
  simp only [kpLocalSquare, infiniteCompactConvolution_apply]
  exact h k hk k' hk' g

omit [NumberField K] in
/-- The convolution powers of the positive square of a bi-invariant test are bi-invariant. -/
theorem isBiInvariant_kpLocalSquarePower (hb : IsBiInvariant H b) (j : ℕ) :
    IsBiInvariant H (kpLocalSquarePower v m b j) := by
  induction j with
  | zero =>
    rw [kpLocalSquarePower_zero]
    exact isBiInvariant_kpLocalSquare m hb
  | succ j ih =>
    rw [kpLocalSquarePower_succ]
    exact (isBiInvariant_kpLocalSquare m hb).convolution ih

end Local

section Global
variable {r : ℕ}

private local instance : SecondCountableTopology (InfiniteAdelicGL K (r+1)) :=
  infiniteGL_secondCountableTopology K (r+1)

variable (m : ∀ v : NumberField.InfinitePlace K, Measure (GeneralLinear (r+1) v.Completion))
  [∀ v, (m v).IsHaarMeasure]

private local instance biinvariantProductHaar :
    Measure.IsHaarMeasure (infiniteAdelicProductHaar K (r+1) m) :=
  isHaarMeasure_infiniteAdelicProductHaar K (r+1) m

/-- For a source spherical at infinity there are radii `C v > 2(r+1)` such that the square
powers of the radial bumps `kpInfiniteRadialBump (r+1) v (C v)` detect the source and are, at
every infinite place `v` and in every degree, bi-invariant under the local maximal compact;
this holds for every choice of local Haar measures at infinity. -/
theorem exists_kpBiinvariantSquarePowers [CompactSpace (AdeleQuotient K)]
    (S : KPLinearIndex K r) (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
    ∃ C : I → ℝ, (∀ v, 2 * ((r + 1 : ℕ) : ℝ) < C v) ∧
      KPTraceLinearPowers S
        (kpSquarePowerKernel m fun v => isSmoothInfiniteLocalTest_kpInfiniteRadialBump (r+1) v (C v))
        (haarScalarFactor (leftHaarMeasure K (r+1)) (infiniteAdelicProductHaar K (r+1) m)) ∧
      ∀ (v : I) (j : ℕ), IsBiInvariant (kpInfiniteCompactSubgroup (r+1) v)
        (kpLocalSquarePower v (m v) (kpInfiniteRadialBump (r+1) v (C v)) j) := by
  obtain ⟨C, hC, hpow⟩ := exists_kpRadialBumpSquarePowers m S hs
  exact ⟨C, hC, hpow, fun v j =>
    isBiInvariant_kpLocalSquarePower (m v) (isBiInvariant_kpInfiniteRadialBump (r+1) v (C v)) j⟩

end Global

end Langlands.KazhdanPatterson
