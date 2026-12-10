import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalOrbital
import Langlands.Shimura.Unitary.HarrisClozelUnitaryNormOneFull
import Langlands.Shimura.Unitary.HarrisClozelAdelicFibreCentralizers
import Langlands.Shimura.Unitary.HarrisClozelGeometricComparison
import Langlands.Shimura.Unitary.HarrisClozelUnitaryGramClassWeights
import Langlands.Shimura.Unitary.HarrisClozelSignOrbitalAverage

/-! # Matched centralizer measures on a regular twisted norm fibre -/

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
open scoped TensorProduct NNReal ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {H H' : Subgroup G}

/-- `transportOrbitSubgroupMeasure` is the image under the identification of equal subgroups. -/
theorem transportOrbitSubgroupMeasure_eq_map (h : H' = H) (m : Measure H) :
    transportOrbitSubgroupMeasure h m =
      Measure.map (fun z : H => (⟨(z : G), h ▸ z.2⟩ : H')) m := by
  subst h
  have hid : (fun z : H' => (⟨(z : G), z.2⟩ : H')) = id := funext fun _ => rfl
  rw [hid, Measure.map_id]
  rfl

end Transport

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

/-- The comparison of coordinates sends the rational coordinates of the image of a point of
`G₀(𝔸_ℚ)` to its unitary coordinates. -/
theorem divisionRationalAdelicUnits_rcoord_map (u : H₀) :
    Ψ (rcoord (jA u)) = ((unitaryAdelicEquiv D u : U𝔸) : (Adeles E ⊗[E] A)ˣ) := by
  rw [rcoord_map_unitaryDivisionInclusion]
  rfl

/-- The point of `G_ℚ(𝔸_ℚ)` whose coordinates in `𝔸_E ⊗_E A` are `x`. -/
def divisionUnitaryConjugator (x : (Adeles E ⊗[E] A)ˣ) : AQ :=
  divisionRationalAdelicEquiv D ((coord).symm x)

/-- The point `divisionUnitaryConjugator D x` has coordinates `x` in `𝔸_E ⊗_E A`. -/
theorem divisionRationalAdelicUnits_rcoord_conjugator (x : (Adeles E ⊗[E] A)ˣ) :
    Ψ (rcoord (divisionUnitaryConjugator D x)) = x := by
  rw [divisionUnitaryConjugator, divisionRationalAdelicUnits_rcoord, MulEquiv.apply_symm_apply]

/-- The rational point `divisionRationalAdelicPoint D a` has coordinates `1 ⊗ a` in
`𝔸_E ⊗_E A`. -/
theorem divisionRationalAdelicUnits_rcoord_adelicPoint (a : Aˣ) :
    Ψ (rcoord (divisionRationalAdelicPoint D a)) = baseChangeUnit (Adeles E) a := by
  rw [rcoord_divisionRationalAdelicPoint]
  apply Units.ext
  rw [divisionRationalAdelicUnits_val]
  exact (rationalTensorAdelesEquiv_tmul E A 1 (a : A)).trans (by rw [_root_.map_one]; rfl)

variable (δ : Aˣ)

local notation "aE" => baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)

/-- The image in `G_ℚ(𝔸_ℚ)` of a point `x` of `G_d(𝔸_F)` on the twisted norm fibre of `δ` is a
point `y` with `y θ(y) = 1 ⊗ a`, for the twisted norm `a` of `δ`. -/
theorem divisionRationalAdelicEquiv_mul_twist_of_fibre (x : AG)
    (hx : (s).twistedNorm (coord x) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    divisionRationalAdelicEquiv D x * θQ (divisionRationalAdelicEquiv D x) =
      divisionRationalAdelicPoint D (D.involution.twistedNorm δ) := by
  apply (rcoord).injective
  apply EquivLike.injective Ψ
  rw [_root_.map_mul, _root_.map_mul, rcoord_divisionRationalAdelicTwist,
    divisionRationalAdelicUnits_inverseUnits, divisionRationalAdelicUnits_rcoord,
    divisionRationalAdelicUnits_rcoord_adelicPoint, ← twistedNorm_baseChange, ← hx]
  rfl

/-- If the unitary coordinates of `x' ∈ N₀` are `x⁻¹ (1 ⊗ a) x`, its image in `G_ℚ(𝔸_ℚ)` is
`g⁻¹ (1 ⊗ a) g` for the point `g = divisionUnitaryConjugator D x`. -/
theorem map_unitaryNormOneHomeo_eq_conj (x : (Adeles E ⊗[E] A)ˣ) (x' : N₀)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) :
    jA (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀ x') =
      (divisionUnitaryConjugator D x)⁻¹ * divisionRationalAdelicPoint D (D.involution.twistedNorm δ) *
        divisionUnitaryConjugator D x := by
  apply (rcoord).injective
  apply EquivLike.injective Ψ
  rw [unitaryNormOneHomeo_apply, divisionRationalAdelicUnits_rcoord_map,
    ← unitaryNormOneEquiv_apply D (isDivision_of_divisionRing D) hG₀, hx']
  simp only [_root_.map_mul, _root_.map_inv]
  rw [divisionRationalAdelicUnits_rcoord_conjugator, divisionRationalAdelicUnits_rcoord_adelicPoint]

variable [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

/-- **The division centralizer measure.** For `x ∈ Nd` on the twisted norm fibre of `δ` and a
measure `m` on the common fibre centralizer `C_δ`, the image of `m` on the twisted centralizer
of `e x` in `G_ℚ(𝔸_ℚ)`, through the twisted centralizer of `x` in `Nd` (equal to `C_δ`), the
twisted centralizer of `x` in `G_d(𝔸_F)` and the isomorphism `e = divisionRationalAdelicEquiv D`. -/
def divisionRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (m : Measure (divisionNormOneFibreCentralizer D δ)) :
    Measure (twistedCentralizer θQ (divisionRationalAdelicEquiv D x.val)) :=
  Measure.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x.val)
    (Measure.map (divisionNormOneCentralizerEquiv D (isDivision_of_divisionRing D) hG x)
      (transportOrbitSubgroupMeasure
        (divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx) m))

/-- **The unitary centralizer measure.** For a principal point `p` of `G₀` with coordinates the
twisted norm `a` of `δ`, a point `x' ∈ N₀` with coordinates `x⁻¹ (1 ⊗ a) x` and a measure `m` on
the common fibre centralizer `C_δ`, the image of `m` on the centralizer of `x'` in `G₀(𝔸_ℚ)`,
through `divisionUnitaryCentralizerEquiv`, `unitaryAdelicCentralizerMeasure` and the inclusion
`N₀ ≃ G₀(𝔸_ℚ)`. -/
def unitaryRationalFibreCentralizerMeasure (hG : IsConnectedReductive Gd) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (x : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    (m : Measure (divisionNormOneFibreCentralizer D δ)) :
    Measure (twistedCentralizer (MonoidHom.id H₀)
      (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀ x')) :=
  Measure.map (twistedCentralizerEquiv (unitaryNormOneHomeo D (isDivision_of_divisionRing D) hG₀)
      (MonoidHom.id N₀) (MonoidHom.id H₀)
      (unitaryNormOneHomeo_twist D (isDivision_of_divisionRing D) hG₀) x')
    (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx'
      (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) m))

/-- **The centralizer measures match.** The adelic centralizer correspondence
`adelicFibreCentralizerEquiv` carries the division centralizer measure to the unitary centralizer
measure, with constant one. -/
theorem map_adelicFibreCentralizerEquiv_divisionRationalFibreCentralizerMeasure
    (hG : IsConnectedReductive Gd) {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (x : Nd) (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (xu : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = xu⁻¹ * aE * xu)
    (m : Measure (divisionNormOneFibreCentralizer D δ)) :
    Measure.map (adelicFibreCentralizerEquiv D (twistedNorm_mem_unitary_of_rational D δ hp)
        hreg.out (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x.val hx)
        (map_unitaryNormOneHomeo_eq_conj D hG₀ δ xu x' hx'))
      (divisionRationalFibreCentralizerMeasure D δ hG x hx m) =
      unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp xu hx' m := by
  classical
  let hdA := isDivision_of_divisionRing D
  let hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  let Ec := adelicFibreCentralizerEquiv D (twistedNorm_mem_unitary_of_rational D δ hp) hreg.out
    (divisionRationalAdelicEquiv_mul_twist_of_fibre D δ x.val hx)
    (map_unitaryNormOneHomeo_eq_conj D hG₀ δ xu x' hx')
  let Te := twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
    (divisionRationalAdelicEquiv_involution D) x.val
  let Dn := divisionNormOneCentralizerEquiv D hdA hG x
  let T := fun z : divisionNormOneFibreCentralizer D δ =>
    (⟨(z : Nd), by rw [hC]; exact z.2⟩ : twistedCentralizer θN x)
  let Th := twistedCentralizerEquiv (unitaryNormOneHomeo D hdA hG₀) (MonoidHom.id N₀)
    (MonoidHom.id H₀) (unitaryNormOneHomeo_twist D hdA hG₀) x'
  let Cx := unitaryCentralizerAdelicConj D hG₀ δ xu hp hx'
  let DU := divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp
  have hDn : Continuous Dn := by
    refine continuous_induced_rng.2 ?_
    have h : (Subtype.val ∘ Dn) = fun c : twistedCentralizer θN x => c.1.1 :=
      funext fun c => divisionNormOneCentralizerEquiv_val D hdA hG x c
    rw [h]
    exact continuous_subtype_val.comp continuous_subtype_val
  have hT : Continuous T := continuous_induced_rng.2 continuous_subtype_val
  have hL : ∀ z : divisionNormOneFibreCentralizer D δ,
      ((unitaryAdelicEquiv D ((Ec (Te (Dn (T z))) : H₀)) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
        xu⁻¹ * coord ((z : Nd) : AG) * xu := by
    intro z
    have h1 : Ψ (rcoord ((Te (Dn (T z)) : AQ))) = coord ((z : Nd) : AG) := by
      rw [twistedCentralizerEquiv_apply_coe (divisionRationalAdelicEquiv D) θ θQ
        (divisionRationalAdelicEquiv_involution D) x.val, divisionRationalAdelicUnits_rcoord,
        divisionNormOneCentralizerEquiv_val D hdA hG x]
    rw [← divisionRationalAdelicUnits_rcoord_map, adelicFibreCentralizerEquiv_apply]
    simp only [_root_.map_mul, _root_.map_inv]
    rw [divisionRationalAdelicUnits_rcoord_conjugator, h1]
  have hR : ∀ z : divisionNormOneFibreCentralizer D δ,
      ((unitaryAdelicEquiv D ((Th (Cx (DU z)) : H₀)) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
        xu⁻¹ * coord ((z : Nd) : AG) * xu := by
    intro z
    have h1 : ((Th (Cx (DU z)) : H₀)) = (((Cx (DU z)) : N₀) : H₀) := rfl
    rw [h1, ← unitaryNormOneEquiv_apply D hdA hG₀,
      unitaryNormOneEquiv_unitaryCentralizerAdelicConj,
      unitaryNormOneEquiv_divisionUnitaryCentralizerEquiv]
  have hfun : (Ec ∘ (Te ∘ (Dn ∘ T))) = (Th ∘ (Cx ∘ DU)) := by
    funext z
    apply Subtype.ext
    apply (unitaryAdelicEquiv D).injective
    apply Subtype.ext
    exact (hL z).trans (hR z).symm
  change Measure.map Ec (Measure.map Te (Measure.map Dn (transportOrbitSubgroupMeasure hC m))) =
    Measure.map Th (Measure.map Cx (Measure.map DU m))
  rw [transportOrbitSubgroupMeasure_eq_map hC m]
  change Measure.map Ec (Measure.map Te (Measure.map Dn (Measure.map T m))) = _
  have hTe : Continuous Te := Te.continuous
  have hEc : Continuous Ec := Ec.continuous
  have hCx : Continuous Cx := Cx.continuous
  have hDU : Continuous DU := DU.continuous
  have hTh : Continuous Th := Th.continuous
  rw [Measure.map_map hDn.measurable hT.measurable,
    Measure.map_map hTe.measurable (hDn.comp hT).measurable,
    Measure.map_map hEc.measurable (hTe.comp (hDn.comp hT)).measurable,
    Measure.map_map hCx.measurable hDU.measurable,
    Measure.map_map hTh.measurable (hCx.comp hDU).measurable, hfun]

end Langlands.Shimura.HarrisClozel
