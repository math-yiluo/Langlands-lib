import Langlands.Shimura.Unitary.HarrisClozelRationalFibreSignData

/-! # The fibre expansion of a canonical norm-one test from data at rational points

At a real place of the fixed field of a regular twisted norm, the class of the idèle `-1` at
that place moves every quadratic idèle norm class without a principal representative to one
with a principal representative. Every principal class of a regular twisted norm fibre contains
a rational point, and the fibre orbital integrals are constant on classes. Hence the sign
translation preserves the fibre orbital integrals at every point of the fibre as soon as it
preserves them at the rational points. For the canonical norm-one average of a factored test,
the twisted geometric expansion by regular norm fibres therefore only needs the data at the
complex place `v` at the rational points of each fibre. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section NormClasses

open Langlands.ClassFieldTheory.Global

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

private local instance : FiniteDimensional K L :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

omit [Algebra.IsQuadraticExtension K L] in
/-- Translating twice by the class of the idèle `-1` at an infinite place is the identity. -/
theorem realSignNormClass_mul_mul (v : InfinitePlace K) (a : QuadraticIdeleNormClass K L) :
    (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1)) : QuadraticIdeleNormClass K L) *
      (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1)) * a) = a := by
  let e := (QuotientGroup.mk' (IdeleGroup.norm K L).range).comp (IdeleGroup.infinitePlaceIdele v)
  have hm : e (-1) * e (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
  change e (-1) * (e (-1) * a) = a
  calc e (-1) * (e (-1) * a) = (e (-1) * e (-1)) * a := (mul_assoc _ _ a).symm
    _ = 1 * a := congrArg (· * a) hm
    _ = a := one_mul a

/-- At a real place `v` of `K` ramified in `L`, the class of the idèle `-1` at `v` moves a
quadratic idèle norm class without a principal representative to one with a principal
representative. -/
theorem hasPrincipalNormClassRepresentative_realSign_mul (v : InfinitePlace K)
    (hv : (chosenInfinitePlaceAbove (L := L) v).IsRamified K) (q : QuadraticIdeleNormClass K L)
    (hq : ¬ HasPrincipalNormClassRepresentative K L q) :
    HasPrincipalNormClassRepresentative K L
      (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1)) * q) := by
  classical
  have h1 := quadraticIdeleNormClassSign_average K L q
  have h2 := quadraticIdeleNormClassSign_average K L
    (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele v (-1)) * q)
  rw [ite_eq_right hq] at h1
  have hs : quadraticIdeleNormClassSign K L q = -1 := by linear_combination 2 * h1
  rw [map_mul, quadraticIdeleNormClassSign_mk,
    quadraticIdeleNormSign_infinitePlaceIdele_neg_one K L v hv, hs] at h2
  by_contra hp
  rw [ite_eq_right hp] at h2
  norm_num at h2

end NormClasses

section Classes

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "K" => regularNormFixedField D.toSecondKindInvolution δ
local notation "Lδ" => D.toSecondKindInvolution.involution.normCentralizer δ
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "N₀" => (s).twistedNorm (baseChangeUnit (Adeles E) δ)

private local instance : Field Lδ := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E Lδ := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension K Lδ :=
  regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional K Lδ :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField Lδ := NumberField.of_module_finite E _
private local instance : NumberField K := NumberField.of_module_finite E _

variable (μG : Measure (normOneSubgroup F (divisionGroup (E := F) (A := A))))
  [μG.IsMulLeftInvariant]
  (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
  [μC.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
  (hν : IsCompatible (divisionNormOneFibreCentralizer D δ) μG μC ν)
  (f : normOneSubgroup F (divisionGroup (E := F) (A := A)) → ℂ)

include μC hν in
/-- **Sign invariance from rational points.** At a real place `w` of the fixed field, if the
sign translation preserves the fibre orbital integrals at the rational points of the regular
twisted norm fibre of `δ`, then it preserves them at every point of the fibre. -/
theorem divisionNormOneFibreOrbitalIntegral_signUnit_mul_of_rational (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (w : NumberField.InfinitePlace K) (hw : w.IsReal)
    (hsign : ∀ x : Nd, x ∈ rationalNormOneSubgroup F Gd →
      ∀ hx : (s).twistedNorm (coord x.val) = N₀,
        divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * x)
            (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
          divisionNormOneFibreOrbitalIntegral D δ ν f x hx)
    (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀) :
    divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * x)
        (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
      divisionNormOneFibreOrbitalIntegral D δ ν f x hx := by
  let : Algebra F Lδ := inferInstanceAs
    (Algebra F (Subalgebra.centralizer F {(D.involution.twistedNorm δ).val}))
  let : IsTotallyComplex Lδ := isTotallyComplex_of_algebra F Lδ
  have hv : (chosenInfinitePlaceAbove (L := Lδ) w).IsRamified K := by
    rw [NumberField.InfinitePlace.isRamified_iff, chosenInfinitePlaceAbove_comap]
    exact ⟨IsTotallyComplex.isComplex _, hw⟩
  have hcls (y : Nd) (hy : (s).twistedNorm (coord y.val) = N₀) :=
    divisionNormOneFibreClass_signUnit_mul D δ w y hy
  have hO (y z : Nd) (hy : (s).twistedNorm (coord y.val) = N₀)
      (hz : (s).twistedNorm (coord z.val) = N₀)
      (h : divisionNormOneFibreClass D δ y hy = divisionNormOneFibreClass D δ z hz) :
      divisionNormOneFibreOrbitalIntegral D δ ν f y hy =
        divisionNormOneFibreOrbitalIntegral D δ ν f z hz :=
    divisionNormOneFibreOrbitalIntegral_eq_of_class_eq D δ μG μC ν hν f hdiv hG z y hz hy h
  have hrat (q : QuadraticIdeleNormClass K Lδ) (hq : HasPrincipalNormClassRepresentative K Lδ q) :
      ∃ y : Nd, y ∈ rationalNormOneSubgroup F Gd ∧
        ∃ hy : (s).twistedNorm (coord y.val) = N₀, divisionNormOneFibreClass D δ y hy = q := by
    obtain ⟨k, rfl⟩ := hq
    obtain ⟨p, hp, hpc⟩ := exists_rationalNormOne_fibreClass_eq_principal D δ k
    exact ⟨_, ⟨p, rfl⟩, hp, hpc⟩
  by_cases hp : HasPrincipalNormClassRepresentative K Lδ (divisionNormOneFibreClass D δ x hx)
  · obtain ⟨y, hyr, hy, hyc⟩ := hrat _ hp
    calc _ = divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * y)
          (divisionRegularNormSignUnit_mul_twistedNorm D δ w y hy) :=
          hO _ _ _ _ (by rw [hcls x hx, hcls y hy, hyc])
      _ = divisionNormOneFibreOrbitalIntegral D δ ν f y hy := hsign y hyr hy
      _ = _ := hO _ _ _ _ hyc
  · obtain ⟨y, hyr, hy, hyc⟩ := hrat _ (hasPrincipalNormClassRepresentative_realSign_mul w hv _ hp)
    calc _ = divisionNormOneFibreOrbitalIntegral D δ ν f y hy :=
          hO _ _ _ _ (by rw [hcls x hx, hyc])
      _ = divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * y)
          (divisionRegularNormSignUnit_mul_twistedNorm D δ w y hy) := (hsign y hyr hy).symm
      _ = _ := hO _ _ _ _ (by rw [hcls y hy, hyc]; exact realSignNormClass_mul_mul w _)

end Classes

section Canonical

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj

attribute [local instance] complexGroup_borelSpace

/-- **Regular twisted data at a point of `GL_n(ℂ)`.** For a real algebra involution `τ` of the
matrix algebra and a measure `μreal` on `GL_n(ℂ)`: the twisted norm `g τ(g)⁻¹` of `g` is regular,
and the twisted centralizer of `g` under `y ↦ τ(y)⁻¹` carries a right-invariant Haar measure
`μC₁` with a quotient measure `ν₁` compatible with `μreal`, such that `μC₁` has a trace density
`c` on the twisted centralizer Lie algebra. -/
def ComplexPlaceTwistedData {n : ℕ} (τ : AlgebraInvolution ℝ (MatrixAlgebra n))
    (μreal : Measure (ComplexGroup n)) (g : ComplexGroup n) : Prop :=
  ClozelRealPlace.IsRegular (τ.twistedNorm g) ∧
  ∃ (μC₁ : Measure (twistedCentralizer (matrixTwistHom τ) g)) (_ : μC₁.IsHaarMeasure)
    (_ : μC₁.IsMulRightInvariant)
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (matrixTwistHom τ) g))) (c : ℝ),
    IsCompatible (twistedCentralizer (matrixTwistHom τ) g) μreal μC₁ ν₁ ∧
    HasTraceDensity μC₁ (fun a => (a.val : MatrixAlgebra n)) (twistedCentralizerLie τ g) c

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance canonicalNormCentralizerFinite (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance canonicalFixedFieldNumberField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

/-- **The twisted geometric expansion of a canonical norm-one test from data at rational
points.** Let `f` be a factored test on the Harris division group, `r` the contributing rational
twisted classes of its canonical norm-one average, with geometric expansion of value `t` for Haar
measure on `Nd`. Let `δ k` be units with regular twisted norm such that `r k` lies in the twisted
norm fibre of `δ k`. Assume that for each `k` there are a real place `w` of the fixed field of
`δ k`, a complex place `v` of `F` above the real place of `E` below `w` lying in the
factorization set, and a chart `e` of the group of points at `v` onto `GL_n(ℂ)` carrying the
local involution to `y ↦ τ(y)⁻¹`, such that the component of `f` at `v` has elliptic twisted
orbital integrals and, at every rational norm-one point `x` of the fibre of `δ k`, the chart
image of the component of `x` at `v` has the regular twisted data for `τ` and `μreal`. Then the
class weights of each fibre have finite support, and `t` is the sum over the least fibre indices
`k` of the volume of `(Γ ∩ C_k) \ C_k` times half the total class weight of the fibre of `δ k`.
Here `C_k` is the fibre centralizer and `Γ` the rational norm-one subgroup. -/
theorem canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_rational
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd) (S : Finset (Place F))
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    [(Measure.haar : Measure Nd).IsMulLeftInvariant] (t : ℂ)
    (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
    (hexp : SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
      (canonicalNormOneTest F Gd hG f) t r.representative)
    (δ : Fin r.count → Aˣ) [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δ k)))]
    (hδ : ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)))
    [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
    [∀ j, BorelSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
    [∀ j, MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))))]
    [∀ j, BorelSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))))]
    (μCj : ∀ j, Measure (twistedCentralizer θN (r.representative j : Nd)))
    [∀ j, (μCj j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μCj j)]
    [∀ j, (μCj j).IsOpenPosMeasure]
    (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer θN (r.representative j : Nd))))
    (νD : ∀ j, Measure (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd)))))
    (hνC : ∀ j, IsCompatible (twistedCentralizer θN (r.representative j : Nd))
      (Measure.haar : Measure Nd) (μCj j) (νC j))
    (hνD : ∀ j, IsCompatible ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))) (μCj j) Measure.count (νD j))
    (μC : ∀ k, Measure (divisionNormOneFibreCentralizer D (δ k)))
    [∀ k, (μC k).IsHaarMeasure] [∀ k, (μC k).Regular] [∀ k, (μC k).IsMulRightInvariant]
    (ν : ∀ k, Measure (LeftQuotient (divisionNormOneFibreCentralizer D (δ k))))
    (hν : ∀ k, IsCompatible (divisionNormOneFibreCentralizer D (δ k))
      (Measure.haar : Measure Nd) (μC k) (ν k))
    (νΓ : ∀ k, Measure (LeftQuotient
      ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))))
    (hνΓ : ∀ k, IsCompatible
      ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))
      (μC k) Measure.count (νΓ k))
    (hsign : ∀ k, ∃ (w : NumberField.InfinitePlace
        (regularNormFixedField D.toSecondKindInvolution (δ k)))
      (v : NumberField.InfinitePlace F)
      (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
      (τ : AlgebraInvolution ℝ (MatrixAlgebra n)),
      w.IsReal ∧ IsDivisionPlaceChart D v e τ ∧
      v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w ∧ (.inl v : Place F) ∈ S ∧
      HasEllipticTwistedOrbitalIntegrals τ μreal (fLocal (.inl v) ∘ e.symm) ∧
      ∀ x : Nd, x ∈ Γ → (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)) →
        ComplexPlaceTwistedData τ μreal (e (atPlace F Gd (.inl v) x.val))) :
    (∀ k, (Function.support (divisionNormOneFibreClassWeight D (δ k) (ν k)
        (canonicalNormOneTest F Gd hG f))).Finite) ∧
      t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
        ((νΓ k Set.univ).toReal : ℂ) *
          ((∑ᶠ q, divisionNormOneFibreClassWeight D (δ k) (ν k)
            (canonicalNormOneTest F Gd hG f) q) / 2) := by
  refine simpleTraceGeometricExpansion_eq_sum_fibre_half D (Measure.haar : Measure Nd)
    (canonicalNormOneTest F Gd hG f) hdiv hG t r hexp δ hδ μCj νC νD hνC hνD μC ν hν νΓ hνΓ
    fun k => ?_
  obtain ⟨w, v, e, τ, hw, he, hv, hi, hφ, hdata⟩ := hsign k
  refine ⟨w, hw, divisionNormOneFibreOrbitalIntegral_signUnit_mul_of_rational D (δ k)
    Measure.haar (μC k) (ν k) (hν k) _ hdiv hG w hw fun x hxr hx => ?_⟩
  exact divisionNormOneFibreOrbitalIntegral_signUnit_mul_canonical D (δ k) w v e τ hdiv hG he hv
    S hi fLocal U f hf μreal hφ (μC k) (ν k) (hν k) x hx
    (divisionFibreSignData_of_rational D (δ k) w he hdiv hG hv μreal f (μC k) x hxr hx
      (hdata x hxr hx).1 (hdata x hxr hx).2)

end Canonical

end Langlands.Shimura.HarrisClozel
