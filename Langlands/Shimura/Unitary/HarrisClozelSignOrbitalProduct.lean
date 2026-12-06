import Langlands.Shimura.Unitary.HarrisClozelRealPlaceDivisionProduct
import Langlands.Shimura.Unitary.HarrisClozelRegularRealNorm
import Langlands.Shimura.Unitary.HarrisClozelSignPlaceComplement
import Langlands.Shimura.Unitary.DivisionAdelicInvolutionRational
import Langlands.TraceFormula.AdelicOrbitalSplit
import Langlands.TraceFormula.TwistedOrbitalPrescribedFactor

/-! # The real sign translation of adelic twisted orbital integrals -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open MeasureTheory
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace complexGroup_borelSpace

namespace Langlands.Shimura.HarrisClozel

universe u

section Product

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Carry an orbital quotient measure across equality of the embedded subgroups. -/
def transportOrbitQuotientMeasure {H H' : Subgroup G} (h : H' = H)
    (ν : Measure (LeftQuotient H)) : Measure (LeftQuotient H') :=
  h.symm ▸ ν

private theorem integral_leftQuotient_congr {H H' : Subgroup G} (h : H' = H)
    (ν : Measure (LeftQuotient H)) (f : LeftQuotient H → ℂ) (g : LeftQuotient H' → ℂ)
    (he : ∀ a : G, f (Quotient.mk _ a) = g (Quotient.mk _ a)) :
    (∫ q, f q ∂ν) = ∫ q, g q ∂transportOrbitQuotientMeasure h ν := by
  subst H'
  have heq : f = g := funext (fun q => Quotient.inductionOn q he)
  rw [heq]
  rfl

private theorem twistedOrbitalIntegral_congr_of_equalCentralizers (θ : G →* G)
    {x y : G} (h : twistedCentralizer θ y = twistedCentralizer θ x)
    (ν : Measure (LeftQuotient (twistedCentralizer θ x))) {f g : G → ℂ}
    (he : ∀ a : G, f (twistedConj θ a x) = g (twistedConj θ a y)) :
    twistedOrbitalIntegral θ x ν f =
      twistedOrbitalIntegral θ y (transportOrbitQuotientMeasure h ν) g :=
  integral_leftQuotient_congr h ν _ _ he

omit [TopologicalSpace G] in
private theorem exists_extension_along_twistedOrbit (θ : G →* G) {x y : G}
    (hc : twistedCentralizer θ y = twistedCentralizer θ x) (f : G → ℂ) :
    ∃ g : G → ℂ, ∀ a, g (twistedConj θ a x) = f (twistedConj θ a y) := by
  let k := fun a : G => f (twistedConj θ a y)
  have hk : k.FactorsThrough (fun a : G => twistedConj θ a x) := by
    intro a b hab
    have hb : b * a⁻¹ ∈ twistedCentralizer θ y := by
      rw [hc]
      change twistedConj θ a x = twistedConj θ b x at hab
      change twistedConj θ (b * a⁻¹) x = x
      rw [← twistedConj_mul θ b a⁻¹ x, ← hab, twistedConj_mul, mul_inv_cancel,
        twistedConj_one]
    have he := twistedConj_left_mul θ y ⟨b * a⁻¹, hb⟩ a
    change twistedConj θ (b * a⁻¹ * a) y = twistedConj θ a y at he
    rw [inv_mul_cancel_right] at he
    exact congrArg f he.symm
  exact ⟨_, hk.extend_apply (fun _ => 0)⟩

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  [TopologicalSpace G₁] [TopologicalSpace G₂]
  (d : G₁ × G₂ ≃ₜ* G) (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂) (θ : G →* G)
  (hθ : ∀ p : G₁ × G₂, θ (d p) = d (θ₁ p.1, θ₂ p.2))

include hθ in
private theorem twistedConj_symm_placeProduct (a x : G) :
    d.symm (twistedConj θ a x) =
      (twistedConj θ₁ (d.symm a).1 (d.symm x).1,
        twistedConj θ₂ (d.symm a).2 (d.symm x).2) := by
  have ha := hθ (d.symm a)
  rw [d.apply_symm_apply] at ha
  rw [twistedConj_apply, _root_.map_mul, _root_.map_mul, map_inv, ha, d.symm_apply_apply]
  rfl

include hθ in
private theorem continuous_placeProductTwists (hθc : Continuous θ) :
    Continuous θ₁ ∧ Continuous θ₂ := by
  have h : Continuous (fun p : G₁ × G₂ => d.symm (θ (d p))) :=
    d.symm.continuous.comp (hθc.comp d.continuous)
  have he (p : G₁ × G₂) : d.symm (θ (d p)) = (θ₁ p.1, θ₂ p.2) := by
    rw [hθ, d.symm_apply_apply]
  have hc : Continuous (fun p : G₁ × G₂ => (θ₁ p.1, θ₂ p.2)) := h.congr he
  exact ⟨continuous_fst.comp (hc.comp (Continuous.prodMk_left (1 : G₂))),
    continuous_snd.comp (hc.comp (Continuous.prodMk_right (1 : G₁)))⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
  [T2Space G] [T2Space G₁] [T2Space G₂]
  [LocallyCompactSpace G] [LocallyCompactSpace G₁] [LocallyCompactSpace G₂]
  [SecondCountableTopology G₁] [SecondCountableTopology G₂]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G₁] [BorelSpace G₁]
  [MeasurableSpace G₂] [BorelSpace G₂]

include hθ in
private theorem twistedOrbitalIntegral_eq_of_firstFactor_eq {x x' : G} {a b : G₁}
    (ha : (d.symm x).1 = a) (hb : (d.symm x').1 = b)
    (h₁ : twistedCentralizer θ₁ b = twistedCentralizer θ₁ a)
    (h₂ : (d.symm x').2 = (d.symm x).2)
    (hC : twistedCentralizer θ x' = twistedCentralizer θ x)
    (hθc : Continuous θ)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant]
    (μC₁ : Measure (twistedCentralizer θ₁ a))
    [μC₁.IsHaarMeasure] [μC₁.IsMulRightInvariant]
    (μC : Measure (twistedCentralizer θ x)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer θ₁ a)))
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν₁ : IsCompatible (twistedCentralizer θ₁ a) μ₁ μC₁ ν₁)
    (hν : IsCompatible (twistedCentralizer θ x) μ μC ν)
    (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ) (f : G → ℂ)
    (hf : f = fun z => f₁ (d.symm z).1 * f₂ (d.symm z).2)
    (hloc : twistedOrbitalIntegral θ₁ a ν₁ f₁ = twistedOrbitalIntegral θ₁ b
      (transportOrbitQuotientMeasure h₁ ν₁) f₁) :
    twistedOrbitalIntegral θ x ν f =
      twistedOrbitalIntegral θ x' (transportOrbitQuotientMeasure hC ν) f := by
  subst a b f
  obtain ⟨hθ₁, hθ₂⟩ := continuous_placeProductTwists d θ₁ θ₂ θ hθ hθc
  obtain ⟨f₁', hf₁'⟩ := exists_extension_along_twistedOrbit θ₁ h₁ f₁
  obtain ⟨_, hprod⟩ := twistedOrbitalIntegral_product_of_prescribedHaar d θ₁ θ₂ θ hθ x
    (isClosed_twistedCentralizer _ hθ₁ _) (isClosed_twistedCentralizer _ hθ₂ _)
    (isClosed_twistedCentralizer _ hθc _) μ₁ μ μC₁ μC ν₁ ν hν₁ hν
  have hglob := twistedOrbitalIntegral_congr_of_equalCentralizers θ hC ν
    (f := fun z => f₁' (d.symm z).1 * f₂ (d.symm z).2)
    (g := fun z => f₁ (d.symm z).1 * f₂ (d.symm z).2) (fun a => by
      simp only [twistedConj_symm_placeProduct d θ₁ θ₂ θ hθ, h₂, hf₁'])
  have hfirst := twistedOrbitalIntegral_congr_of_equalCentralizers θ₁ h₁ ν₁ hf₁'
  rw [← hglob, hprod f₁ f₂, hprod f₁' f₂, hfirst, hloc]

end Product

/-- The inverse involution as a monoid hom for the complex matrix group. -/
def matrixTwistHom {n : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) :
    ComplexGroup n →* ComplexGroup n :=
  σ.inverseUnits.toMonoidHom

private theorem realTwistedCentralizer_eq_of_sameRegularNorm
    {n : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) {a b : ComplexGroup n}
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm a)) (hn : σ.twistedNorm b = σ.twistedNorm a) :
    twistedCentralizer (matrixTwistHom σ) b = twistedCentralizer (matrixTwistHom σ) a :=
  ClozelRealPlace.twistedCentralizer_eq_of_sameRegularNorm σ hr hn

private theorem realOrbitalIntegral_eq_of_sameRegularNorm
    {n : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (μreal : Measure (ComplexGroup n))
    (φ : ComplexGroup n → ℂ) (hφ : HasEllipticTwistedOrbitalIntegrals σ μreal φ)
    {a b : ComplexGroup n} (hr : ClozelRealPlace.IsRegular (σ.twistedNorm a))
    (hn : σ.twistedNorm b = σ.twistedNorm a)
    (hH : twistedCentralizer (matrixTwistHom σ) b = twistedCentralizer (matrixTwistHom σ) a)
    (μC₁ : Measure (twistedCentralizer (matrixTwistHom σ) a))
    [μC₁.IsHaarMeasure] [μC₁.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (matrixTwistHom σ) a)))
    (hν₁ : IsCompatible (twistedCentralizer (matrixTwistHom σ) a) μreal μC₁ ν₁)
    (c : ℝ) (hdensity : HasTraceDensity μC₁
      (fun z => (z.val : MatrixAlgebra n)) (twistedCentralizerLie σ a) c) :
    twistedOrbitalIntegral (matrixTwistHom σ) a ν₁ φ =
      twistedOrbitalIntegral (matrixTwistHom σ) b
        (transportOrbitQuotientMeasure hH ν₁)
        φ := by
  let O : OrbitMeasures μreal (twistedCentralizer σ.inverseUnits a)
      (fun z => (z : MatrixAlgebra n)) (twistedCentralizerLie σ a) c :=
    { centralizer := μC₁, haar := ‹μC₁.IsHaarMeasure›,
      rightInvariant := ‹μC₁.IsMulRightInvariant›, density := hdensity,
      quotient := ν₁, compatible := hν₁ }
  let O' := O.transport (ClozelRealPlace.twistedCentralizer_eq_of_sameRegularNorm σ hr hn)
    (twistedCentralizerLie_eq_of_sameRegularNorm σ hr hn)
  have h := twistedOrbitalIntegral_eq_of_sameRegularNorm σ μreal φ hφ hr hn c O O'
  rw [OrbitMeasures.transport_quotient] at h
  exact h

open NumberField CategoryTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.ClassFieldTheory.Global Langlands.Global Langlands.Global.AdelicGroupPoints
open GlobalClassFieldTheory

section MatrixProduct

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] {n : ℕ} (v : NumberField.InfinitePlace F)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "P" => placeComplement F Gd (.inl v)

/-- In the one-place adelic product, write the selected factor in the complex matrix chart. -/
def divisionRealMatrixPlaceProduct
    (e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n) :
    ComplexGroup n × P ≃ₜ* AG :=
  (prodCongrLeftContinuousMulEquiv e.symm).trans (adelicPlaceDecomposition F Gd (.inl v))

private theorem exists_factorization_atRealMatrixPlace
    (e : PlaceGroupPoints F Gd (.inl v) ≃ₜ* ComplexGroup n)
    (S : Finset (Place F)) (hi : (.inl v : Place F) ∈ S)
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : AG → ℂ) (hf : IsAdelicFactorization F S fLocal U f) :
    ∃ g : P → ℂ, f = fun z =>
      (fLocal (.inl v) ∘ e.symm) ((divisionRealMatrixPlaceProduct v e).symm z).1 *
        g ((divisionRealMatrixPlaceProduct v e).symm z).2 := by
  classical
  let eProd := divisionRealMatrixPlaceProduct v e
  let d₀ := adelicPlaceDecomposition F Gd (.inl v)
  obtain ⟨g, hg⟩ := exists_factorization_atPlace F Gd (.inl v) S fLocal U f hf
  refine ⟨g, funext (fun z => ?_)⟩
  let p := (e.symm (eProd.symm z).1, (eProd.symm z).2)
  have hp : d₀ p = z := eProd.apply_symm_apply z
  have h := hg p
  rw [ite_eq_left hi] at h
  change f (d₀ p) = (fLocal (.inl v) ∘ e.symm) (eProd.symm z).1 * g (eProd.symm z).2 at h
  rwa [hp] at h

end MatrixProduct

section Division

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [hreg : Fact (Langlands.JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "aθ" => (D.involution.baseChange (Adeles E))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ

private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  (x : normOneSubgroup F (divisionGroup (E := F) (A := A)))

local notation "y" => (divisionRegularNormSignUnit D δ w * x : Nd).val

include w x in
/-- The sign preserves the twisted norm in the original full adelic group. -/
theorem divisionRegularNormSignUnit_mul_fullTwistedNorm
    (hx : (aθ).twistedNorm (coord x.val) = (aθ).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    y * θ y = x.val * θ x.val := by
  have he (z : AG) : coord (z * θ z) = (aθ).twistedNorm (coord z) := by
    change coord (z * θ z) = coord z * (aθ).inverseUnits (coord z)
    rw [_root_.map_mul, show coord (θ z) = (aθ).inverseUnits (coord z) from
      divisionAdelicTensorUnitsEquiv_involution D z]
  apply (coord).injective
  rw [he, he]
  exact (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx).trans hx.symm

omit [Algebra.IsCentral F A] in
private theorem mem_divisionAdelicTwistedCentralizer (b z : AG) :
    z ∈ twistedCentralizer θ b ↔
      coord z ∈ twistedCentralizer (aθ).inverseUnits (coord b) := by
  have he : coord (θ z) = (aθ).inverseUnits (coord z) :=
    divisionAdelicTensorUnitsEquiv_involution D z
  rw [mem_twistedCentralizer, mem_twistedCentralizer, ← he, ← map_inv coord z,
    ← _root_.map_mul, ← _root_.map_mul, (coord).injective.eq_iff]

include w x in
/-- Along the sign translation the full twisted centralizers agree as embedded subgroups. -/
theorem divisionRegularNormSignUnit_mul_fullTwistedCentralizer
    (hx : (aθ).twistedNorm (coord x.val) = (aθ).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    twistedCentralizer θ y = twistedCentralizer θ x.val := by
  have hy := divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx
  have hC := (twistedCentralizer_eq_of_sameRegularNorm_baseChange
    D.toSecondKindInvolution δ (Adeles E) _ hy).trans
      (twistedCentralizer_eq_of_sameRegularNorm_baseChange
        D.toSecondKindInvolution δ (Adeles E) _ hx).symm
  ext z
  rw [mem_divisionAdelicTwistedCentralizer D, mem_divisionAdelicTwistedCentralizer D, hC]

variable (v : NumberField.InfinitePlace F)
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
  (σ : AlgebraInvolution ℝ (MatrixAlgebra n))

local notation "P" => placeComplement F Gd (.inl v)
local notation "d" => (divisionRealMatrixPlaceProduct (F := F) (A := A) (n := n) v e)
local notation "θ₁" => (matrixTwistHom σ)
local notation "θ₂" => (divisionRealComplementInvolution D v)
local notation "loc" => (fun z : AG => e (atPlace F Gd (.inl v) z))

variable (he : ∀ a : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v),
  e (divisionRealPlaceInvolution D v a) = σ.inverseUnits (e a))

include he in
omit [Algebra.IsCentral F A] in
private theorem divisionAdelicInvolution_matrixPlaceProduct (p : ComplexGroup n × P) :
    θ (d p) = d (θ₁ p.1, θ₂ p.2) := by
  have h := divisionAdelicInvolution_placeProduct D v (e.symm p.1, p.2)
  have hloc : divisionRealPlaceInvolution D v (e.symm p.1) = e.symm (σ.inverseUnits p.1) := by
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  rw [hloc] at h
  exact h

include he in
omit [Algebra.IsCentral F A] in
private theorem matrixPlace_twistedNorm (z : AG) :
    σ.twistedNorm (loc z) = loc (z * θ z) := by
  change loc z * σ.inverseUnits (loc z) = loc (z * θ z)
  change e (atPlace F Gd (.inl v) z) * σ.inverseUnits (e (atPlace F Gd (.inl v) z)) =
    e (atPlace F Gd (.inl v) (z * θ z))
  rw [_root_.map_mul (atPlace F Gd (.inl v)), _root_.map_mul e]
  congr 1
  rw [show atPlace F Gd (.inl v) (θ z) =
    divisionRealPlaceInvolution D v (atPlace F Gd (.inl v) z) from
    atPlace_divisionAdelicInvolution_real D v z, he]

include he in
set_option maxHeartbeats 350000 in
/-- The sign supported at the selected archimedean place preserves the full
twisted orbital integral of an adelic product test whose real factor has
elliptic twisted orbital integrals. The two quotients carry the same measure
under the equality of their embedded centralizers. -/
theorem divisionRegularNormSignUnit_mul_twistedOrbitalIntegral
    (hx : (aθ).twistedNorm (coord x.val) = (aθ).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w)
    (S : Finset (Place F)) (hi : (.inl v : Place F) ∈ S)
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : AG → ℂ) (hf : IsAdelicFactorization F S fLocal U f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    (hφ : HasEllipticTwistedOrbitalIntegrals σ μreal (fLocal (.inl v) ∘ e.symm))
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm (loc x.val)))
    (μC₁ : Measure (twistedCentralizer θ₁ (loc x.val)))
    [μC₁.IsHaarMeasure] [μC₁.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer θ₁ (loc x.val))))
    (hν₁ : IsCompatible (twistedCentralizer θ₁ (loc x.val)) μreal μC₁ ν₁)
    (c : ℝ) (hdensity : HasTraceDensity μC₁
      (fun a => (a.val : MatrixAlgebra n)) (twistedCentralizerLie σ (loc x.val)) c)
    (μadelic : Measure AG) [μadelic.IsHaarMeasure] [μadelic.IsMulRightInvariant]
    (μC : Measure (twistedCentralizer θ x.val)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x.val)))
    (hν : IsCompatible (twistedCentralizer θ x.val) μadelic μC ν) :
    twistedOrbitalIntegral θ x.val ν f =
      twistedOrbitalIntegral θ y
        (transportOrbitQuotientMeasure
          (divisionRegularNormSignUnit_mul_fullTwistedCentralizer D δ w x hx) ν) f := by
  let φ := fLocal (.inl v) ∘ e.symm
  have hn : σ.twistedNorm (loc y) = σ.twistedNorm (loc x.val) :=
    (matrixPlace_twistedNorm D v e σ he y).trans
      ((congrArg loc (divisionRegularNormSignUnit_mul_fullTwistedNorm D δ w x hx)).trans
        (matrixPlace_twistedNorm D v e σ he x.val).symm)
  have hfirst := realTwistedCentralizer_eq_of_sameRegularNorm σ hr hn
  have hC := divisionRegularNormSignUnit_mul_fullTwistedCentralizer D δ w x hx
  have hreal := realOrbitalIntegral_eq_of_sameRegularNorm σ μreal φ hφ hr hn hfirst
    μC₁ ν₁ hν₁ c hdensity
  obtain ⟨eProd, hProd, ha, hb, hsecond, g, hfactor⟩ :
      ∃ eProd : ComplexGroup n × P ≃ₜ* AG,
        (∀ p : ComplexGroup n × P, θ (eProd p) = eProd (θ₁ p.1, θ₂ p.2)) ∧
        (eProd.symm x.val).1 = loc x.val ∧ (eProd.symm y).1 = loc y ∧
        (eProd.symm y).2 = (eProd.symm x.val).2 ∧
        ∃ g : P → ℂ, f = fun z => φ (eProd.symm z).1 * g (eProd.symm z).2 := by
    exact ⟨d, divisionAdelicInvolution_matrixPlaceProduct D v e σ he, rfl, rfl,
      divisionRegularNormSignUnit_mul_complement D δ w v hv x.val,
      exists_factorization_atRealMatrixPlace v e S hi fLocal U f hf⟩
  have hpClosed : IsClosed (P : Set AG) :=
    isClosed_singleton.preimage (atPlace F Gd (.inl v)).continuous
  let : LocallyCompactSpace P := hpClosed.locallyCompactSpace
  let : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set AG)
  let : BorelSpace P := Subtype.borelSpace (· ∈ P)
  let : LocallyCompactSpace (ComplexGroup n) :=
    e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology (PlaceGroupPoints F Gd (.inl v)) :=
    PlaceGroupPoints.secondCountableTopology F Gd _
  let : SecondCountableTopology (ComplexGroup n) := e.symm.toHomeomorph.secondCountableTopology
  have hθ : Continuous (θ : AG → AG) := continuous_divisionAdelicInvolution D
  have hEq := twistedOrbitalIntegral_eq_of_firstFactor_eq
    (G := AG) (G₁ := ComplexGroup n) (G₂ := P) eProd θ₁ θ₂ θ hProd
    (x := x.val) (x' := y) (a := loc x.val) (b := loc y)
    ha hb hfirst hsecond hC hθ
  have hMeasures := hEq μreal μadelic μC₁ μC ν₁ ν hν₁ hν
  have hFunctions := hMeasures φ g f hfactor
  refine hFunctions ?_
  with_reducible exact hreal

end Division

end Langlands.Shimura.HarrisClozel
