import Langlands.BaseChange.Unitary.SimilitudeLeviLinearHaar
import Langlands.BaseChange.Unitary.SimilitudeLeviProductSatake
import Langlands.BaseChange.Unitary.SimilitudeSplitSatakeEvaluation

/-! # Satake integrals in the leading linear Borel charts -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.GeneralLinear Langlands.HarmonicAnalysis
open scoped NNReal

namespace Langlands.BaseChange.Unitary

open Unramified TwistedVanDijk Correspondence

open private normalizedSatakeIntegral from Langlands.BaseChange.Unitary.SimilitudeLeviProductSatake
open private fieldBorelIntegral cycleProductIntegral from
  Langlands.BaseChange.Unitary.SimilitudeSplitSatakeEvaluation

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace
  heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact

private theorem normalizedSatakeIntegral_eq_integral_in_coordinates
    {T U M N : Type*} [Monoid T] [MeasurableSpace T] [MeasurableSpace U]
    [MeasurableSpace M] [MeasurableSpace N]
    (μT : Measure T) (μU : Measure U) (μM : Measure M) (μN : Measure N)
    [SigmaFinite μM] [SigmaFinite μN] (eT : T ≃ᵐ M) (eU : U ≃ᵐ N)
    (hT : μT = Measure.map eT.symm μM) (hU : μU = Measure.map eU.symm μN)
    (d : T → ℝ≥0) (χ : T →* ℂˣ) (f : T → U → ℂ)
    (g : M × N → ℂ) (hg : Integrable g (μM.prod μN))
    (he : ∀ t u, f t u * ((χ t : ℂ) * (Real.sqrt (d t) : ℂ)) = g (eT t, eU u)) :
    normalizedSatakeIntegral μT μU d χ f = ∫ x, g x ∂(μM.prod μN) := by
  have hinner (m : M) :
      (∫ u, f (eT.symm m) u ∂μU) * (χ (eT.symm m) : ℂ) * (Real.sqrt (d (eT.symm m)) : ℂ) =
        ∫ u, g (m, u) ∂μN := by
    rw [mul_assoc, ← integral_mul_const, hU, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => by
      simpa only [eT.apply_symm_apply, eU.apply_symm_apply] using he (eT.symm m) (eU.symm u)
  rw [normalizedSatakeIntegral, hT, integral_map_equiv, integral_prod g hg]
  exact integral_congr_ae (Filter.Eventually.of_forall hinner)

section FieldCharacter

variable {p : ℕ} [Fact p.Prime] (P : PadicField p) {r : ℕ}

/-- The torus character corresponding to a tuple of unramified general linear parameters. -/
def linearBorelCharacter (z : Fin (r + 1) → ℂˣ) : (borelShape r).Levi P.Carrier →* ℂˣ :=
  ∏ a : Fin (borelShape r).length,
    (character P (z a)).toMonoidHom.comp
      (determinant.comp (Pi.evalMonoidHom (fun a => GeneralLinear ((borelShape r).size a) P.Carrier) a))

theorem linearBorelCharacter_apply (z : Fin (r + 1) → ℂˣ) (m : (borelShape r).Levi P.Carrier) :
    linearBorelCharacter P z m =
      ∏ a : Fin (borelShape r).length, character P (z a) (determinant (m a)) := by
  simp only [linearBorelCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    Pi.evalMonoidHom_apply, ContinuousMonoidHom.coe_toMonoidHom]
  rfl

private theorem fieldBorelWeight_eq (T : P.TopologicalData) (z : Fin (r + 1) → ℂˣ)
    (m : (borelShape r).Levi P.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    (linearBorelCharacter P z m : ℂ) * (Real.sqrt (mulEquivHaarChar (unipotentConj (borelShape r) m)) : ℂ) =
      sphericalBorelWeight P z m := by
  rw [T.eq_canonicalTopologicalData]
  rw [sphericalBorelWeight, linearBorelCharacter_apply, Units.coe_prod, mul_comm]
  rw [PadicField.TopologicalData.leviHalfModulus_apply, mulEquivHaarChar_unipotentConj]
  rw [Real.coe_sqrt]
  rfl

end FieldCharacter

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum F n)
  (hE : IsField E.base.M) (i : E.base.unitary.W) (k : ℕ)

local notation "K" => E.base.unitary.B i
local notation "B" => BlockShape.singletons k
local notation "ρ" => E.coefficientFieldEquiv hE i
local notation "hρ" => E.continuous_coefficientFieldEquiv hE i
local notation "hρ'" => E.continuous_coefficientFieldEquiv_symm hE i
local notation "κ" => E.linearBlockBaseEquiv hE i k
local notation "eT" => linearDiagonalRingEquiv k ρ hρ hρ'
local notation "eU" => linearRadicalRingEquiv k ρ hρ hρ'

local instance leviLinearSatakeBaseFieldT2 : T2Space K := (E.base.unitary.localData i).fieldT2

set_option maxHeartbeats 600000 in
/-- The leading-block base modulus agrees with the field Borel modulus. -/
theorem linearBlockModulus_eq_base (t : E.base.diagonalBlock k) :
    E.base.linearBlockModulus t = mulEquivHaarChar (unipotentConj B (eT t)) := by
  let e := eU
  let a := E.base.linearBlockConj t
  let b := unipotentConj B (eT t)
  let : LocallyCompactSpace (upperUnipotent k E.base.M) :=
    e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  change mulEquivHaarChar a = mulEquivHaarChar b
  have h : e.symm.trans (a.trans e) = b := by
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    change (eU (a (e.symm u))).val = (b u).val
    rw [linearRadicalRingEquiv_val, coe_unipotentConj]
    change κ (t.val * (e.symm u).val * t.val⁻¹) =
      (B).leviEmbedding K (eT t) * u.val * ((B).leviEmbedding K (eT t))⁻¹
    have ht : (B).leviEmbedding K (eT t) = κ t.val :=
      linearDiagonalRingEquiv_embedding k ρ hρ hρ' t
    have hu : κ (e.symm u).val = u.val :=
      (linearRadicalRingEquiv_val k ρ hρ hρ' (e.symm u)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply u))
    rw [map_mul, map_mul, map_inv, ht, hu]
  rw [← h, mulEquivHaarChar_conj]

section BaseEvaluation

variable (r : ℕ)

local notation "KP" => CharZeroLocalField.padicField K
local notation "KT" => CharZeroLocalField.topologicalData K

/-- The unramified general linear character in the base leading-block coordinates. -/
def linearBlockBaseCharacter (z : Fin (r + 1) → ℂˣ) : E.base.diagonalBlock (r + 1) →* ℂˣ :=
  (linearBorelCharacter KP z).comp (linearDiagonalRingEquiv (r + 1) ρ hρ hρ').toMonoidHom

set_option maxHeartbeats 900000 in
/-- The normalized Satake integral in the base leading block gives the field Satake value. -/
theorem linearBlockSatakeTransform_eq_base (z : Fin (r + 1) → ℂˣ)
    (ω : SphericalHeckeAlgebra KP r →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter KP r (Eigenvalues.ofTuple z) ω) (f : SphericalHeckeAlgebra KP r) :
    E.base.linearBlockSatakeTransform
      (fun x => sphericalValue r f (E.linearBlockBaseEquiv hE i (r + 1) x))
      (E.linearBlockBaseCharacter hE i r z) = ω f := by
  let M := (borelShape r).Levi K
  let U := (borelShape r).unipotentSubgroup K
  let μ : Measure M := orbitalDescentLeviHaar K (borelShape r)
  let ν : Measure U := orbitalDescentRadicalHaar (E := K) (borelShape r)
  let : BorelSpace M := Pi.borelSpace
  let : SigmaFinite μ := by dsimp [μ, orbitalDescentLeviHaar]; infer_instance
  let : ν.IsHaarMeasure := orbitalDescentRadicalHaar_isHaarMeasure (borelShape r)
  let : SigmaFinite ν := inferInstance
  let g (x : M × U) :=
    sphericalValue r f (parabolicProduct (borelShape r) x).val * sphericalBorelWeight KP z x.1
  have hg : Integrable g (μ.prod ν) ∧ ω f = ∫ x, g x ∂(μ.prod ν) :=
    fieldBorelIntegral KP KT z ω hω f
  let eM := linearDiagonalRingEquiv (r + 1) ρ hρ hρ'
  let eN := linearRadicalRingEquiv (r + 1) ρ hρ hρ'
  let eG := E.linearBlockBaseEquiv hE i (r + 1)
  refine (normalizedSatakeIntegral_eq_integral_in_coordinates _ _ μ ν
    eM.toHomeomorph.toMeasurableEquiv eN.toHomeomorph.toMeasurableEquiv
    (E.diagonalBlockHaar_eq_map_base hE i (r + 1)) (E.radicalBlockHaar_eq_map_base hE i (r + 1))
    _ _ _ g hg.1 ?_).trans hg.2.symm
  intro t u
  have ht : (borelShape r).leviEmbedding K (eM t) = eG t.val :=
    linearDiagonalRingEquiv_embedding (r + 1) ρ hρ hρ' t
  have hu : (eN u).val = eG u.val := linearRadicalRingEquiv_val (r + 1) ρ hρ hρ' u
  have hδ : E.base.linearBlockModulus t = mulEquivHaarChar (unipotentConj (borelShape r) (eM t)) :=
    E.linearBlockModulus_eq_base hE i (r + 1) t
  change sphericalValue r f (eG (t.val * u.val)) *
    ((linearBorelCharacter KP z (eM t) : ℂ) * (Real.sqrt (E.base.linearBlockModulus t) : ℂ)) =
    sphericalValue r f ((borelShape r).leviEmbedding K (eM t) * (eN u).val) *
      sphericalBorelWeight KP z (eM t)
  rw [map_mul, ht, hu, hδ]
  exact congrArg (sphericalValue r f (eG t.val * eG u.val) * ·) (fieldBorelWeight_eq KP KT z (eM t))

end BaseEvaluation

section Cycle

set_option quotPrecheck false

local notation "A" => E.coefficientCycle hE i
local notation "D" => E.coefficientCoordinates hE i
local notation "J" => Fin ((A).lengthPred + 1)
local notation "R" => (D).B (A).index
local notation "c" => (A).coordinates.toRingEquiv
local notation "hc" => (A).continuous_coordinates
local notation "hc'" => E.continuous_coefficientCycleRingEquiv_symm hE i
local notation "κJ" => generalLinearEquivPi k c hc hc'
local notation "eTJ" => linearDiagonalEquivPi k c hc hc'
local notation "eUJ" => linearRadicalEquivPi k c hc hc'

local instance leviLinearSatakeCycleFieldT2 : T2Space R := ((D).localData (A).index).fieldT2

set_option maxHeartbeats 900000 in
/-- The upper leading-block modulus is the product of the cycle field Borel moduli. -/
theorem linearBlockModulus_eq_cycle (t : E.upper.diagonalBlock k) :
    E.upper.linearBlockModulus t =
      ∏ j : J, mulEquivHaarChar (unipotentConj B (eTJ t j)) := by
  let e := eUJ
  let a := E.upper.linearBlockConj t
  let t' : (B).leviSubgroup (D).L := t
  let b (j : J) := unipotentConj B (eTJ t' j)
  let hLc : LocallyCompactSpace (upperUnipotent k (D).L) :=
    e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let hSc : SecondCountableTopology (upperUnipotent k (D).L) :=
    e.toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace (upperUnipotent k (D).L) := hLc
  let : LocallyCompactSpace (upperUnipotent k E.upper.M) := hLc
  let : SecondCountableTopology (upperUnipotent k (D).L) := hSc
  let : SecondCountableTopology (upperUnipotent k E.upper.M) := hSc
  change mulEquivHaarChar a = ∏ j, mulEquivHaarChar (b j)
  apply mulEquivHaarChar_eq_prod_of_coordinates e.symm
  intro u
  apply e.injective
  funext j
  apply Subtype.ext
  change (e (a (e.symm u)) j).val = (e (e.symm (fun j => b j (u j))) j).val
  rw [e.apply_symm_apply]
  change (eUJ (a (e.symm u)) j).val = (b j (u j)).val
  have hconj : (eUJ (a (e.symm u)) j).val =
      κJ (t'.val * (e.symm u).val * t'.val⁻¹) j :=
    linearRadicalEquivPi_val k c hc hc' (a (e.symm u)) j
  have ht : (B).leviEmbedding R (eTJ t' j) = κJ t'.val j :=
    linearDiagonalEquivPi_embedding k c hc hc' t' j
  have hu : κJ (e.symm u).val j = (u j).val :=
    (linearRadicalEquivPi_val k c hc hc' (e.symm u) j).symm.trans
      (congrArg (fun v => (v j).val) (e.apply_symm_apply u))
  rw [hconj, coe_unipotentConj, map_mul, map_mul, map_inv]
  simp only [Pi.mul_apply, Pi.inv_apply, ht, hu]

section Evaluation

variable (r : ℕ)

local notation "LP" => (A).fieldPadic
local notation "LT" => (A).fieldPadicData

/-- The product character on the upper leading block in its cyclic Borel chart. -/
def linearBlockCycleCharacter (z : Fin (r + 1) → ℂˣ) : E.upper.diagonalBlock (r + 1) →* ℂˣ :=
  (∏ j : J, (linearBorelCharacter LP z).comp
    (Pi.evalMonoidHom (fun _ : J => (borelShape r).Levi (LP).Carrier) j)).comp
      (linearDiagonalEquivPi (r + 1) c hc hc').toMonoidHom

theorem linearBlockCycleCharacter_apply (z : Fin (r + 1) → ℂˣ) (t : E.upper.diagonalBlock (r + 1)) :
    E.linearBlockCycleCharacter hE i r z t =
      ∏ j : J, linearBorelCharacter LP z (linearDiagonalEquivPi (r + 1) c hc hc' t j) := by
  let m : J → (borelShape r).Levi (LP).Carrier := linearDiagonalEquivPi (r + 1) c hc hc' t
  change (∏ j : J, (linearBorelCharacter LP z).comp
    (Pi.evalMonoidHom (fun _ : J => (borelShape r).Levi (LP).Carrier) j)) m =
      ∏ j : J, linearBorelCharacter LP z (m j)
  rw [MonoidHom.finsetProd_apply]
  rfl

set_option maxHeartbeats 1300000 in
/-- The Satake integral of a leading-block spherical tensor is the product of its field values. -/
theorem linearBlockSatakeTransform_eq_cycle (z : Fin (r + 1) → ℂˣ)
    (ω : SphericalHeckeAlgebra LP r →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter LP r (Eigenvalues.ofTuple z) ω) (f : J → SphericalHeckeAlgebra LP r) :
    E.upper.linearBlockSatakeTransform
      (fun x => ∏ j, sphericalValue r (f j) ((A).linearCoordinates (r + 1) x j))
      (E.linearBlockCycleCharacter hE i r z) = ∏ j, ω (f j) := by
  let M := (borelShape r).Levi R
  let U := (borelShape r).unipotentSubgroup R
  let μ : Measure M := orbitalDescentLeviHaar R (borelShape r)
  let ν : Measure U := orbitalDescentRadicalHaar (E := R) (borelShape r)
  let : BorelSpace M := Pi.borelSpace
  let : SigmaFinite μ := by dsimp [μ, orbitalDescentLeviHaar]; infer_instance
  let : ν.IsHaarMeasure := orbitalDescentRadicalHaar_isHaarMeasure (borelShape r)
  let : SigmaFinite ν := inferInstance
  let μJ := Measure.pi fun _ : J => μ
  let νJ := Measure.pi fun _ : J => ν
  let : SigmaFinite μJ := inferInstanceAs (SigmaFinite (Measure.pi fun _ : J => μ))
  let : SigmaFinite νJ := inferInstanceAs (SigmaFinite (Measure.pi fun _ : J => ν))
  let : BorelSpace (J → M) := Pi.borelSpace
  let : BorelSpace (J → U) := Pi.borelSpace
  let g (j : J) (x : M × U) :=
    sphericalValue r (f j) (parabolicProduct (borelShape r) x).val * sphericalBorelWeight LP z x.1
  have hg (j : J) : Integrable (g j) (μ.prod ν) ∧ ω (f j) = ∫ x, g j x ∂(μ.prod ν) :=
    fieldBorelIntegral LP LT z ω hω (f j)
  have hprod := cycleProductIntegral μ ν g (fun j => (hg j).1)
  let eM := linearDiagonalEquivPi (r + 1) c hc hc'
  let eN := linearRadicalEquivPi (r + 1) c hc hc'
  let eG := generalLinearEquivPi (r + 1) c hc hc'
  refine (normalizedSatakeIntegral_eq_integral_in_coordinates _ _ μJ νJ
    eM.toHomeomorph.toMeasurableEquiv eN.toHomeomorph.toMeasurableEquiv
    (E.diagonalBlockHaar_eq_map_cycle hE i (r + 1)) (E.radicalBlockHaar_eq_map_cycle hE i (r + 1))
    _ _ _ _ hprod.1 ?_).trans (hprod.2.trans (Finset.prod_congr rfl fun j _ => (hg j).2.symm))
  intro t u
  let t' : E.upper.diagonalBlock (r + 1) := t
  have htu (j : J) : (A).linearCoordinates (r + 1) (t.val * u.val) j =
      (parabolicProduct (borelShape r) (eM t j, eN u j)).val := by
    have ht : (borelShape r).leviEmbedding R (eM t j) = eG t.val j :=
      linearDiagonalEquivPi_embedding (r + 1) c hc hc' t j
    have hu : (eN u j).val = eG u.val j := linearRadicalEquivPi_val (r + 1) c hc hc' u j
    change (A).linearCoordinates (r + 1) (t.val * u.val) j =
      (borelShape r).leviEmbedding R (eM t j) * (eN u j).val
    rw [ht, hu, ← Pi.mul_apply, ← map_mul]
    exact congrFun (E.linearBlockEquivPi_eq_coefficientCycle hE i (r + 1) _).symm j
  let δ (j : J) := mulEquivHaarChar (unipotentConj (borelShape r) (eM t j))
  have hδ : E.upper.linearBlockModulus t' = ∏ j, δ j :=
    E.linearBlockModulus_eq_cycle hE i (r + 1) t'
  have hweight : (E.linearBlockCycleCharacter hE i r z t' : ℂ) *
      (Real.sqrt (E.upper.linearBlockModulus t') : ℂ) =
        ∏ j, sphericalBorelWeight LP z (eM t j) := by
    rw [E.linearBlockCycleCharacter_apply hE i r z t', hδ]
    simp only [Units.coe_prod, NNReal.coe_prod, Real.sqrt_prod _ (fun j _ => NNReal.coe_nonneg (δ j)),
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => fieldBorelWeight_eq LP LT z (eM t j)
  change (∏ j, sphericalValue r (f j) ((A).linearCoordinates (r + 1) (t.val * u.val) j)) *
    ((E.linearBlockCycleCharacter hE i r z t' : ℂ) * (Real.sqrt (E.upper.linearBlockModulus t') : ℂ)) =
      ∏ j, g j (eM t j, eN u j)
  rw [hweight, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (fun x => sphericalValue r (f j) x * sphericalBorelWeight LP z (eM t j)) (htu j)

end Evaluation

end Cycle

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
