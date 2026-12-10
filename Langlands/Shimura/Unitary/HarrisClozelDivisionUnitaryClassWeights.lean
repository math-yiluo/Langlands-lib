import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryCentralizerMeasures
import Langlands.Shimura.Unitary.HarrisClozelDivisionNormOneFull
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryMatching
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryTail
import Langlands.Shimura.Unitary.HarrisClozelFibreSignDataExistence
import Langlands.Shimura.Unitary.HarrisClozelNormOneFibreClasses

/-! # Class weights of a division point and a unitary point with matched measures

From one measure on the common twisted centralizer `C_δ` of a regular twisted norm fibre, the
class weight of a norm-one point of the division group and the Gram class weight of a unitary
point are written as orbital integrals on the groups over `ℚ`
(`divisionNormOneFibreClassWeight_eq_rational`, `unitaryGramClassWeight_eq_rational`). With the
centralizer measures matched at scale `1`, the matching of orbital integrals gives the identity
of the two weights for one pair of points with matched local functions
(`divisionUnitaryClassWeight_matching`). -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct NNReal ENNReal CategoryTheory.MonObj CompactlySupported

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "AG" => AdelicGroupPoints F Gd
local notation "AQ" => AdelicGroupPoints ℚ GQ
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "θQ" => divisionRationalAdelicTwist D
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "rcoord" =>
  FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ))
local notation "Ψ" => divisionRationalAdelicUnits (E := E) (F := F) (A := A)
local notation "s" => D.involution.baseChange (Adeles E)
local notation "U𝔸" => (D.involution.baseChange (Adeles E)).unitary
local notation "ι₀" => unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀

local notation "θc" => divisionAdelicInvolutionContinuous D
local notation "σ" => D.toSecondKindInvolution

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "aE" => baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)

section Measures

variable (μF : Measure (divisionNormOneFibreCentralizer D δ))
  [μF.IsHaarMeasure] [μF.IsMulRightInvariant]

/-- The division centralizer measure built from a Haar measure is a Haar measure. -/
theorem isHaarMeasure_divisionRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd)
    (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    (divisionRationalFibreCentralizerMeasure D δ hG x hx μF).IsHaarMeasure := by
  have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  have : (transportOrbitSubgroupMeasure hC μF).IsHaarMeasure :=
    transportOrbitSubgroupMeasure_isHaarMeasure hC μF
  have : (Measure.map (divisionNormOneCentralizerEquiv D (isDivision_of_divisionRing D) hG x)
      (transportOrbitSubgroupMeasure hC μF)).IsHaarMeasure :=
    (divisionNormOneCentralizerHomeomorph D (isDivision_of_divisionRing D) hG x).isHaarMeasure_map _
  exact (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
    (divisionRationalAdelicEquiv_involution D) x.val).isHaarMeasure_map _

/-- The division centralizer measure built from a right-invariant measure is right invariant. -/
theorem isMulRightInvariant_divisionRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd)
    (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    (divisionRationalFibreCentralizerMeasure D δ hG x hx μF).IsMulRightInvariant := by
  have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  have : (transportOrbitSubgroupMeasure hC μF).IsMulRightInvariant :=
    transportOrbitSubgroupMeasure_isMulRightInvariant hC μF
  have : (Measure.map (divisionNormOneCentralizerEquiv D (isDivision_of_divisionRing D) hG x)
      (transportOrbitSubgroupMeasure hC μF)).IsMulRightInvariant :=
    isMulRightInvariant_map (divisionNormOneCentralizerHomeomorph D (isDivision_of_divisionRing D)
      hG x) _
  exact isMulRightInvariant_map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
    (divisionRationalAdelicEquiv_involution D) x.val) _

/-- The unitary centralizer measure built from a Haar measure is a Haar measure. -/
theorem isHaarMeasure_unitaryRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu) :
    (unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF).IsHaarMeasure := by
  have : (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) μF).IsHaarMeasure :=
    (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp).isHaarMeasure_map _
  have : (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
      (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) μF)).IsHaarMeasure :=
    (unitaryCentralizerAdelicConj D hG₀ δ xu hp hx').isHaarMeasure_map _
  exact (twistedCentralizerEquiv (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀)
    (MonoidHom.id N₀) (MonoidHom.id H₀)
    (unitaryNormOneHomeo_twist D (isDivision_of_divisionRing D) hG₀) x').isHaarMeasure_map _

/-- The unitary centralizer measure built from a right-invariant measure is right invariant. -/
theorem isMulRightInvariant_unitaryRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu) :
    (unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF).IsMulRightInvariant := by
  have : (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) μF).IsMulRightInvariant :=
    isMulRightInvariant_map _ μF
  exact isMulRightInvariant_map (twistedCentralizerEquiv
    (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀) (MonoidHom.id N₀) (MonoidHom.id H₀)
    (unitaryNormOneHomeo_twist D (isDivision_of_divisionRing D) hG₀) x') _

/-- **The principal unitary centralizer measure.** For a principal point `p` of `G₀` with
coordinates the twisted norm `a` of `δ`, the image of a measure `m` on the common fibre
centralizer `C_δ` under the centralizer equivalence onto the centralizer of `p` in `N₀`. -/
def unitaryPrincipalCentralizerMeasure (hG : IsConnectedReductive Gd) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (m : Measure (divisionNormOneFibreCentralizer D δ)) :
    Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :=
  Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) m

/-- The principal unitary centralizer measure built from a Haar measure is a Haar measure. -/
instance isHaarMeasure_unitaryPrincipalCentralizerMeasure (hG : IsConnectedReductive Gd)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF).IsHaarMeasure :=
  (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp).isHaarMeasure_map _

/-- The principal unitary centralizer measure built from a right-invariant measure is right
invariant. -/
instance isMulRightInvariant_unitaryPrincipalCentralizerMeasure (hG : IsConnectedReductive Gd)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF).IsMulRightInvariant :=
  isMulRightInvariant_map _ μF

omit [μF.IsHaarMeasure] [μF.IsMulRightInvariant] in
/-- The division centralizer measure built from a regular measure is regular. -/
instance regular_divisionRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    [μF.Regular] : (divisionRationalFibreCentralizerMeasure D δ hG x hx μF).Regular := by
  have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  have : (transportOrbitSubgroupMeasure hC μF).Regular := transportOrbitSubgroupMeasure_regular hC μF
  have : (Measure.map (divisionNormOneCentralizerEquiv D (isDivision_of_divisionRing D) hG x)
      (transportOrbitSubgroupMeasure hC μF)).Regular :=
    Measure.Regular.map
      (divisionNormOneCentralizerHomeomorph D (isDivision_of_divisionRing D) hG x).toHomeomorph
  exact Measure.Regular.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
    (divisionRationalAdelicEquiv_involution D) x.val).toHomeomorph

omit [μF.IsHaarMeasure] [μF.IsMulRightInvariant] in
/-- The unitary centralizer measure built from a regular measure is regular. -/
instance regular_unitaryRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd)
    {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu) [μF.Regular] :
    (unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF).Regular := by
  have : (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) μF).Regular :=
    Measure.Regular.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp).toHomeomorph
  have : (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
      (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) μF)).Regular :=
    Measure.Regular.map (unitaryCentralizerAdelicConj D hG₀ δ xu hp hx').toHomeomorph
  exact Measure.Regular.map (twistedCentralizerEquiv
    (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀) (MonoidHom.id N₀) (MonoidHom.id H₀)
    (unitaryNormOneHomeo_twist D (isDivision_of_divisionRing D) hG₀) x').toHomeomorph

attribute [instance] isHaarMeasure_divisionRationalFibreCentralizerMeasure
  isMulRightInvariant_divisionRationalFibreCentralizerMeasure
  isHaarMeasure_unitaryRationalFibreCentralizerMeasure
  isMulRightInvariant_unitaryRationalFibreCentralizerMeasure

end Measures

section DivisionWeight

/-- **Normal form of a division class weight.** Let `μF` be a regular right-invariant Haar
measure on the common fibre centralizer `C_δ`, `νF` a quotient measure compatible with Haar
measure on `N_d` and `μF`, and `x` a norm-one point of the regular twisted norm fibre of `δ`
whose twisted orbit in `G_d(𝔸_F)` is closed. For a quotient measure `νQ` compatible with Haar
measure on `G_ℚ(𝔸_ℚ)` and the rational centralizer measure built from `μF`, the class weight of
the canonical norm-one average of `φ` at the class of `x` is
`2^r · c · TO_{e x}(φ ∘ e⁻¹)`, where `r` is the positive centre rank, `c` the Haar scalar of the
restriction of scalars and `e : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)`. -/
theorem divisionNormOneFibreClassWeight_eq_rational (hG : IsConnectedReductive Gd)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μF νF)
    (φ : C_c(AG, ℂ)) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hcl : IsClosed (TwistedOrbit θc x.val))
    (νQ : Measure (LeftQuotient (twistedCentralizer θQ (divisionRationalAdelicEquiv D x.val))))
    (hνQ : IsCompatible _ (Measure.haar : Measure AQ)
      (divisionRationalFibreCentralizerMeasure D δ hG x hx μF) νQ) :
    divisionNormOneFibreClassWeight D δ νF (canonicalNormOneTest F Gd hG φ)
        (divisionNormOneFibreClass D δ x hx) =
      (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
        twistedOrbitalIntegral θQ (divisionRationalAdelicEquiv D x.val) νQ
          (φ ∘ (divisionRationalAdelicEquiv D).symm) := by
  have hdiv := isDivision_of_divisionRing D
  rw [divisionNormOneFibreClassWeight_class D δ (Measure.haar : Measure Nd) μF νF hνF _ hdiv hG
    x hx, divisionNormOneFibreOrbitalIntegral]
  have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  have : (transportOrbitSubgroupMeasure hC μF).IsHaarMeasure :=
    transportOrbitSubgroupMeasure_isHaarMeasure hC μF
  have : (transportOrbitSubgroupMeasure hC μF).IsMulRightInvariant :=
    transportOrbitSubgroupMeasure_isMulRightInvariant hC μF
  obtain ⟨μC, _, _, _, νG, hνG, hE⟩ := exists_divisionFibreAdelicMeasures D δ hdiv hG μF x hx
  have : IsFiniteMeasureOnCompacts νG := hνG.regular.toIsFiniteMeasureOnCompacts
  have hint := integrable_divisionTwistedOrbitFunction_of_isClosed D x.val hcl νG φ
  have hνN := isCompatible_transportOrbitMeasures hC (Measure.haar : Measure Nd) μF νF hνF
  have h1 := twistedOrbitalIntegral_eq_divisionCanonicalNormOne D hdiv hG x φ μC νG hνG
    (transportOrbitSubgroupMeasure hC μF) hE _ hνN hint
  have hM : Measure.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x.val) μC =
      divisionRationalFibreCentralizerMeasure D δ hG x hx μF := by
    rw [← hE.map_eq]
    rfl
  have h2 := twistedOrbitalIntegral_eq_divisionRationalAdelicEquiv D x.val μC νG hνG _ hM νQ hνQ φ
  rw [h2, Complex.real_smul] at h1
  push_cast at h1
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ two_ne_zero)] at h1
  rw [← h1]
  ring

end DivisionWeight

section UnitaryWeight

/-- **Normal form of a unitary class weight.** Let `μF` be a right-invariant Haar measure on the
common fibre centralizer `C_δ`, `p` a principal point of `G₀` with coordinates the twisted norm
`a` of `δ`, and `x' ∈ N₀` a point with coordinates `x⁻¹ (1 ⊗ a) x`. For a quotient measure `νU`
on `N₀` compatible with Haar measure and the image of `μF` on the centralizer of `x'`, and a
quotient measure `ν'` on `G₀(𝔸_ℚ)` compatible with Haar measure and the unitary centralizer
measure built from `μF`, the weight of the Gram class of `x` for the canonical norm-one average
of `f` is the orbital integral of `f` at the image of `x'` in `G₀(𝔸_ℚ)`. -/
theorem unitaryGramClassWeight_eq_rational (hG : IsConnectedReductive Gd) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure]
    [μF.IsMulRightInvariant] (f : H₀ → ℂ) (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu)
    (νU : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x')))
    (hνU : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
        (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)) νU)
    (ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H₀)
      (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀ x'))))
    (hν' : IsCompatible _ (Measure.haar : Measure H₀)
      (unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF) ν') :
    unitaryGramClassWeight D hG₀ δ hp
        (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
        (canonicalNormOneAverage ℚ G₀ hG₀ f)
        (unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) xu
          (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ xu hx')) =
      twistedOrbitalIntegral (MonoidHom.id H₀)
        (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀ x') ν' f := by
  rw [unitaryGramClassWeight_class D hG₀ δ hp _ _ xu hx' νU hνU,
    unitaryAdelicOrbitalIntegral_eq D hG₀ δ hp _ _ xu hx' νU hνU]
  exact twistedOrbitalIntegral_unitaryNormOneAverage D (isDivision_of_divisionRing D) hG₀ x' _ νU
    hνU (unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF) rfl ν' hν' f

end UnitaryWeight

section Matching

/-- **Matching of class weights.** Let `μF` be a regular right-invariant Haar measure on the
common fibre centralizer `C_δ` and `νF`, `νU` the quotient measures of the two normal forms.
Let `x` be a norm-one point of the regular twisted norm fibre of `δ` with closed twisted orbit.
Independently, let `xu ∈ (𝔸_E ⊗_E A)ˣ` be a unit and `x' ∈ N₀` a point with coordinates
`xu⁻¹ (1 ⊗ a) xu` for the twisted norm `a` of `δ`. Suppose that `φ ∘ e⁻¹` and `f` factor over a
finite set `T` of places through local tests `φT`, `fT` that match at each place of `T`
(`IsPlaceFibreMatching`, for the local measures of `NE`, `NF`), and that the images of `x`,
`x'` and the conjugator of `xu` are good outside `T`. Then
`c_F · W_d = 2^r · c · c_E · W_u`, where `W_d` is the class weight of the canonical norm-one
average of `φ` at the class of `x`, `W_u` the weight of the Gram class of `xu` for the canonical
norm-one average of `f`, `c_E`, `c_F` the scalars of `NE`, `NF`, `r` the positive centre rank
and `c` the Haar scalar of the restriction of scalars. -/
theorem divisionUnitaryClassWeight_matching
    [(Measure.haar : Measure AQ).IsMulRightInvariant]
    [(Measure.haar : Measure H₀).IsMulRightInvariant]
    (hG : IsConnectedReductive Gd) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (μF : Measure (divisionNormOneFibreCentralizer D δ)) [μF.IsHaarMeasure] [μF.Regular]
    [μF.IsMulRightInvariant] (νF : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hνF : IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μF νF)
    (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hcl : IsClosed (TwistedOrbit θc x.val))
    (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu)
    (νU : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x')))
    (hνU : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ xu hp hx'
        (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)) νU)
    {S : Finset (Place ℚ)} (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    (T : Finset (Place ℚ)) (hST : S ⊆ T)
    (htail : IsDivisionUnitaryTail D (divisionRationalAdelicEquiv D x.val)
      (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀ x')
      (divisionUnitaryConjugator D xu) T)
    (φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hloc : ∀ i ∈ T, IsPlaceFibreMatching D (twistedNorm_mem_unitary_of_rational D δ hp) hreg.out i
      (atPlace_mul_divisionRationalLocalTwist D
        (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x.val hx) i)
      (affinePointsTarget_atPlace_eq_conj D (map_unitaryNormOneHomeo_eq_conj D hG₀ δ xu x' hx') i)
      (NE.localMeasure i) (NF.localMeasure i) (φT i) (fT i))
    (φ : C_c(AG, ℂ))
    (hφ : IsAdelicFactorization ℚ T φT (divisionGoodLevels D)
      (φ ∘ (divisionRationalAdelicEquiv D).symm))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f) :
    (NF.scalar : ℂ) * divisionNormOneFibreClassWeight D δ νF (canonicalNormOneTest F Gd hG φ)
        (divisionNormOneFibreClass D δ x hx) =
      (2 : ℂ) ^ divisionPositiveCentreRank F A * (divisionRationalHaarScalar D : ℂ) *
        (NE.scalar : ℂ) * unitaryGramClassWeight D hG₀ δ hp
          (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
          (canonicalNormOneAverage ℚ G₀ hG₀ f)
          (unitaryGramClass σ δ (twistedNorm_mem_unitary_of_rational D δ hp) xu
            (conj_mem_unitary_of_unitaryNormOneEquiv D hG₀ δ xu hx')) := by
  have hy := divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x.val hx
  have hy' := map_unitaryNormOneHomeo_eq_conj D hG₀ δ xu x' hx'
  obtain ⟨νQ, hνQ⟩ := compatibleMeasureExists _
    (isClosed_eq ((continuous_inv.mul continuous_const).mul
      (continuous_divisionRationalAdelicTwist D)) continuous_const)
    (Measure.haar : Measure AQ) (divisionRationalFibreCentralizerMeasure D δ hG x hx μF)
  obtain ⟨ν', hν'⟩ := compatibleMeasureExists _
    (isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const)
    (Measure.haar : Measure H₀) (unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF)
  have hM : Measure.map (adelicFibreCentralizerEquiv D (twistedNorm_mem_unitary_of_rational D δ hp)
      hreg.out hy hy') (divisionRationalFibreCentralizerMeasure D δ hG x hx μF) =
      (1 : ℝ≥0) • unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' μF := by
    rw [one_smul]
    exact map_adelicFibreCentralizerEquiv_divisionRationalFibreCentralizerMeasure D hG₀ δ hG hp x
      hx xu hx' μF
  have hmatch := divisionUnitaryOrbital_matching D NE NF
    (twistedNorm_mem_unitary_of_rational D δ hp) hreg.out hy hy' T hST htail φT fT hloc _ hφ f hf
    _ _ 1 hM νQ hνQ ν' hν'
  rw [divisionNormOneFibreClassWeight_eq_rational D δ hG μF νF hνF φ x hx hcl νQ hνQ,
    unitaryGramClassWeight_eq_rational D hG₀ δ hG hp μF f xu hx' νU hνU ν' hν']
  rw [one_mul] at hmatch
  linear_combination ((2 : ℂ) ^ divisionPositiveCentreRank F A *
    (divisionRationalHaarScalar D : ℂ)) * hmatch

end Matching

end Langlands.Shimura.HarrisClozel
