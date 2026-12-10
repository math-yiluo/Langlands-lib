import Langlands.BaseChange.Unitary.SimilitudeEtalePadic
import Langlands.BaseChange.CyclicProductSphericalReduction
import Langlands.BaseChange.FundamentalLemma
import Langlands.BaseChange.UnramifiedBaseChangeHom
import Langlands.BaseChange.SatakeBlockConstantTerm

/-! # Spherical transfer from the field fundamental lemma in cycle coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.Unramified Langlands.CharZeroLocalField
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open scoped BigOperators

namespace Langlands.BaseChange.Unitary

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace

section Supplied

variable {p : ℕ} [Fact p.Prime] {K : PadicField p}

/-- Haar normalized on the integral subgroup for supplied p-adic data. -/
abbrev suppliedIntegralLinearHaar (T : K.TopologicalData) (r : ℕ) :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := T.fieldT2
  integralLinearHaar (n := r) (topology := T.topology) T.toLocalFieldData.Integers
    T.toLocalFieldData.isOpen_integers T.toLocalFieldData.isCompact_integers

private theorem sphericalHaar_eq_suppliedIntegral (r : ℕ) :
    sphericalHaar K r = suppliedIntegralLinearHaar K.canonicalTopologicalData (r + 1) := by
  let T := K.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let J := GeneralLinearGroup.integralOpenSubgroup (Fin (r + 1)) T.toLocalFieldData.Integers
    T.toLocalFieldData.isOpen_integers
  have hJ : sphericalOpenSubgroup K r = J := by
    apply OpenSubgroup.toSubgroup_injective
    exact sphericalOpenSubgroup_eq_integralGL K r
  change RankinSelberg.normalizedCompactOpenHaar (sphericalOpenSubgroup K r) _ =
    RankinSelberg.normalizedCompactOpenHaar J _
  congr 1

end Supplied

section Transport

variable {p : ℕ} [Fact p.Prime] (K L : PadicField p)
  {S : Type*} [CommRing S] [Algebra K.Carrier S] [TopologicalSpace S] [IsTopologicalRing S]
  {r l m : ℕ} (σ : S ≃ₐ[K.Carrier] S)

private def SuppliedConcordance (TF : K.TopologicalData) (TL : L.TopologicalData)
    (κinv : (Fin (m + 1) → GeneralLinear r L.Carrier) → GeneralLinear r S)
    (φ : GeneralLinear r S → ℂ) (f : GeneralLinear r K.Carrier → ℂ) : Prop :=
  letI := TF.topology
  letI := TF.valuativeRel
  letI := TF.localField
  letI := TL.topology
  AreConcordant σ l (suppliedIntegralLinearHaar TF r)
    (Measure.map κinv (Measure.pi fun _ => suppliedIntegralLinearHaar TL r)) φ f

variable [Algebra K.Carrier L.Carrier] [IsScalarTower (Padic p) K.Carrier L.Carrier]

private theorem supplied_cyclicProduct (TF : K.TopologicalData) (TL : L.TopologicalData)
    (hModule : @IsModuleTopology K.Carrier TF.topology S _ _ _)
    (τ : L.Carrier ≃ₐ[K.Carrier] L.Carrier) (d r : ℕ)
    (hσ : IsCyclicAlgebra σ ((m + 1) * d)) (hτ : IsCyclicAlgebra τ d)
    (hram : L.canonicalTopologicalData.ramificationIndex = K.canonicalTopologicalData.ramificationIndex)
    (c : S ≃ₐ[K.Carrier] (Fin (m + 1) → L.Carrier))
    (hc : @Continuous S (Fin (m + 1) → L.Carrier) _
      (@Pi.topologicalSpace _ _ (fun _ => TL.topology)) c)
    (hc' : @Continuous (Fin (m + 1) → L.Carrier) S
      (@Pi.topologicalSpace _ _ (fun _ => TL.topology)) _ c.symm)
    (hshift : ∀ (x : S) (i : Fin m), c (σ x) i.castSucc = c x i.succ)
    (hwrap : ∀ x : S, c (σ x) (Fin.last m) = τ (c x 0))
    (b : SphericalHeckeAlgebra L r →ₐ[ℂ] SphericalHeckeAlgebra K r)
    (hb : IsUnramifiedBaseChangeHom K L d r b)
    (ψ : Fin (m + 1) → SphericalHeckeAlgebra L r) :
    letI := TL.topology
    let κ := cyclicProductGLCoordinates (n := r + 1) c hc hc'
    SuppliedConcordance K L (l := (m + 1) * d) σ TF TL κ.symm
      (fun x => ∏ i, ψ i (κ x i)) ⇑(b (List.ofFn ψ).prod) := by
  have hF := TF.eq_canonicalTopologicalData
  have hL := TL.eq_canonicalTopologicalData
  subst TF
  subst TL
  have h := @cyclicProductSphericalReduction fundamentalLemma p _ K L _ _ S _ _ _ _ hModule
    σ τ m d r hσ hτ hram c hc hc' hshift hwrap b hb ψ
  simpa only [SuppliedConcordance, sphericalHaar_eq_suppliedIntegral] using h

end Transport

namespace UnramifiedEtaleCoordinates.Cycle

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {E : UnramifiedEtaleCoordinates F} {σ : E.L ≃ₐ[F] E.L}
  {l : ℕ} (A : E.Cycle σ l)

local notation "p" => CharZeroLocalField.residueChar F
local notation "K" => CharZeroLocalField.padicField F
local notation "L" => A.fieldPadic

/-- The field base-change homomorphism in the reference component. -/
def fieldBaseChange (r : ℕ) : SphericalHeckeAlgebra L r →ₐ[ℂ] SphericalHeckeAlgebra K r :=
  (unramifiedBaseChangeHom p K L A.fieldDegree r).exists.choose

theorem fieldBaseChange_spec (r : ℕ) :
    IsUnramifiedBaseChangeHom K L A.fieldDegree r (A.fieldBaseChange r) :=
  (unramifiedBaseChangeHom p K L A.fieldDegree r).exists.choose_spec

set_option maxHeartbeats 600000 in
/-- The tensor of spherical functions in the cycle has as its transfer the field base change
of the ordered product in the spherical Hecke algebra. -/
theorem areConcordant_sphericalTensor (hσ : IsCyclicAlgebra σ l) (r : ℕ)
    (ψ : Fin (A.lengthPred + 1) → SphericalHeckeAlgebra L r) :
    AreConcordant σ l (baseIntegralLinearHaar F (r + 1)) (etaleIntegralLinearHaar E (r + 1))
      (fun x => ∏ i, ψ i (A.linearCoordinates (r + 1) x i))
      (fun x => A.fieldBaseChange r (List.ofFn ψ).prod x) := by
  let TF := CharZeroLocalField.topologicalData F
  let TL := A.fieldPadicData
  let : Algebra (K).Carrier E.L := inferInstanceAs (Algebra F E.L)
  have h := @supplied_cyclicProduct p _ K L E.L _ _ _ _ A.lengthPred σ
    A.fieldAlgebra A.isScalarTower_fieldPadic TF TL E.isModuleTopology A.fieldAction A.fieldDegree r
    (A.degree_eq.symm ▸ hσ) A.cyclic A.fieldPadic_unramified A.coordinates A.continuous_coordinates
    A.continuous_coordinates_symm A.shift A.wrap (A.fieldBaseChange r) (A.fieldBaseChange_spec r) ψ
  rw [A.etaleIntegralLinearHaar_eq_cycle (r + 1)]
  let C (d : ℕ) := SuppliedConcordance K L (l := d) σ TF TL
    (A.linearCoordinates (r + 1)).symm (fun x => ∏ i, ψ i (A.linearCoordinates (r + 1) x i))
    (fun x => A.fieldBaseChange r (List.ofFn ψ).prod x)
  have hh : C ((A.lengthPred + 1) * A.fieldDegree) := h
  exact (show C l from A.degree_eq ▸ hh)

end UnramifiedEtaleCoordinates.Cycle

end Langlands.BaseChange.Unitary
