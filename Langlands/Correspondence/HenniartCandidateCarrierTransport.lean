import Langlands.Correspondence.HenniartExtensionDeterminant
import Langlands.Correspondence.HenniartNumericalCarrierEquiv
import Langlands.VirtualRepresentation.DescentProof
import Langlands.VirtualRepresentation.Supercuspidal.CarrierTransport
import Langlands.Representation.Smooth.Contragredient.Equivalence

/-!
# Carrier transport of Henniart's candidate properties

Reindex the target unitary supercuspidal lattice using the canonical
equivalence of classes across carrier universes. This transports the
Library's formulation of the properties in Henniart (2000), §3.8.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uV uX uE

namespace Langlands.VirtualRepresentation.PadicSupercuspidal

open Correspondence GeneralLinear

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

local instance : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n K.Carrier) :=
  K.canonicalGeneralLinearTopologicalGroup n

private theorem carrier_mem_support_iff (x : UnitaryLattice.{uK, uV} K)
    (b : UnitaryBasis.{uK, uV} K) :
    carrierUnitaryBasisEquiv.{uK, uV, uX} K b ∈
      (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x).support ↔ b ∈ x.support := by
  simp only [Finsupp.mem_support_iff, carrierUnitaryLatticeEquiv, reindex,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

theorem unitaryPairing_carrierUnitaryLatticeEquiv
    (x y : UnitaryLattice.{uK, uV} K) :
    unitaryPairing K (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x)
      (carrierUnitaryLatticeEquiv K y) = unitaryPairing K x y := by
  change pairing (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x)
    (carrierUnitaryLatticeEquiv K y) = pairing x y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single b m =>
    have h : Finsupp.single b m = m • generator b := by simp [generator]
    rw [h, map_smul, carrierUnitaryLatticeEquiv_generator]
    simp only [map_smul, LinearMap.smul_apply, pairing_generator_left, carrierUnitaryLatticeEquiv,
      reindex, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply]

private theorem unitaryDegree_carrier_generator (b : UnitaryBasis.{uK, uV} K) :
    unitaryDegree K (generator b) = (b.val.1 : ℕ) := by
  change VirtualRepresentation.degree (fun a : Basis.{uK, uV} K => (a.1 : ℕ))
    (includeUnitary K (generator b)) = _
  rw [show includeUnitary K (generator b) = generator b.val by
    simp [includeUnitary, Supercuspidal.includeUnitary, includeSubset, map, generator],
    degree_generator]

theorem unitaryDegree_carrierUnitaryLatticeEquiv (x : UnitaryLattice.{uK, uV} K) :
    unitaryDegree K (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) = unitaryDegree K x := by
  suffices h : (unitaryDegree K).comp (carrierUnitaryLatticeEquiv.{uK, uV, uX} K).toLinearMap =
      unitaryDegree K from LinearMap.congr_fun h x
  apply integral_hom_ext
  intro b
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, carrierUnitaryLatticeEquiv_generator,
    unitaryDegree_carrier_generator, unitaryDegree_carrier_generator]
  rfl

private theorem carrier_contragredient_class (n : ℕ)
    (a : GeneralLinear.SupercuspidalClass.{uV, uK} (F := K.Carrier) (n := n)) :
    K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX} n
      (K.canonicalTopologicalData.supercuspidalClassContragredient
        GeneralLinear.supercuspidalContragredient n a) =
    K.canonicalTopologicalData.supercuspidalClassContragredient
      GeneralLinear.supercuspidalContragredient n
      (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX} n a) := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep a
  obtain ⟨B, hB⟩ := Quotient.exists_rep
    (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX} n A.isoClass)
  change B.isoClass = K.canonicalTopologicalData.supercuspidalClassCarrierEquiv n A.isoClass at hB
  obtain ⟨i⟩ := (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff n
    A B).mp hB.symm
  change K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX} n
      (K.canonicalTopologicalData.supercuspidalClassContragredient
        GeneralLinear.supercuspidalContragredient n A.isoClass) =
    K.canonicalTopologicalData.supercuspidalClassContragredient
      GeneralLinear.supercuspidalContragredient n
      (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX} n A.isoClass)
  rw [← hB]
  exact (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff n
    (SupercuspidalRep.contragredient _ _ A) (SupercuspidalRep.contragredient _ _ B)).mpr
      ⟨(smoothContragredientEquiv i).symm⟩

theorem carrierUnitaryLatticeEquiv_contragredient (x : UnitaryLattice.{uK, uV} K) :
    carrierUnitaryLatticeEquiv.{uK, uV, uX} K (unitaryContragredientLatticeEquiv K x) =
      unitaryContragredientLatticeEquiv K (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) := by
  let C := (carrierUnitaryLatticeEquiv.{uK, uV, uX} K).toLinearMap
  suffices h : C.comp (unitaryContragredientLatticeEquiv K).toLinearMap =
      (unitaryContragredientLatticeEquiv K).toLinearMap.comp C from
    LinearMap.congr_fun h x
  apply integral_hom_ext
  intro b
  simp only [C, LinearMap.comp_apply, LinearEquiv.coe_coe,
    unitaryContragredientLatticeEquiv_generator, carrierUnitaryLatticeEquiv_generator]
  congr 1
  apply Subtype.ext
  rcases b with ⟨⟨n, a⟩, ha⟩
  exact congrArg (Sigma.mk n) (carrier_contragredient_class K n a)

set_option maxHeartbeats 1000000 in
theorem carrierUnitaryLatticeEquiv_characterTwist (χ : QuasiCharacter K)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (x : UnitaryLattice.{uK, uV} K) :
    carrierUnitaryLatticeEquiv.{uK, uV, uX} K (unitaryCharacterTwistLatticeEquiv K χ hχ x) =
      unitaryCharacterTwistLatticeEquiv K χ hχ (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) := by
  let C := (carrierUnitaryLatticeEquiv.{uK, uV, uX} K).toLinearMap
  suffices h : C.comp (unitaryCharacterTwistLatticeEquiv K χ hχ).toLinearMap =
      (unitaryCharacterTwistLatticeEquiv K χ hχ).toLinearMap.comp C from
    LinearMap.congr_fun h x
  apply integral_hom_ext
  intro b
  simp only [C, LinearMap.comp_apply, LinearEquiv.coe_coe, unitaryCharacterTwistLatticeEquiv]
  erw [Supercuspidal.unitaryTwistLatticeEquiv_generator, carrierUnitaryLatticeEquiv_generator,
    carrierUnitaryLatticeEquiv_generator, Supercuspidal.unitaryTwistLatticeEquiv_generator]
  congr 1
  apply Subtype.ext
  rcases b with ⟨⟨n, a⟩, ha⟩
  exact congrArg (Sigma.mk n)
    (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_twist n _ _ _ a)

theorem carrierLatticeEquiv_rankOne (χ : QuasiCharacter K) :
    carrierLatticeEquiv.{uK, uV, uX} K
        (generator (⟨1, rankOneSupercuspidalClass K χ⟩ : Basis.{uK, uV} K)) =
      generator (⟨1, rankOneSupercuspidalClass K χ⟩ : Basis.{uK, uX} K) := by
  rw [carrierLatticeEquiv_generator]
  congr 1
  apply congrArg (Sigma.mk 1)
  exact (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff 1
    (rankOneSupercuspidalObject K χ) (rankOneSupercuspidalObject K χ)).mpr
      ⟨(FiniteRepresentation.characterLineEquiv _).trans
        (FiniteRepresentation.characterLineEquiv _).symm⟩

private theorem carrier_basisCentralCharacter (b : UnitaryBasis.{uK, uV} K)
    (ω : K.Carrierˣ →* ℂˣ) (h : IsUnitaryBasisCentralCharacter K b ω) :
    IsUnitaryBasisCentralCharacter K (carrierUnitaryBasisEquiv.{uK, uV, uX} K b) ω := by
  rcases b with ⟨⟨n, a⟩, ha⟩
  obtain ⟨A, rfl⟩ := Quotient.exists_rep a
  obtain ⟨B, hB⟩ := Quotient.exists_rep
    (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX} n A.isoClass)
  change B.isoClass = K.canonicalTopologicalData.supercuspidalClassCarrierEquiv n A.isoClass at hB
  obtain ⟨i⟩ := (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff n
    A B).mp hB.symm
  intro s
  change SupercuspidalCentralActsBy K (n := n)
    (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv n A.isoClass) s (ω s)
  rw [← hB, Henniart.Extension.supercuspidalCentralActsBy_iff K B]
  intro v
  obtain ⟨v, rfl⟩ := i.toLinearEquiv.surjective v
  have hA := (Henniart.Extension.supercuspidalCentralActsBy_iff K A s (ω s)).mp (h s) v
  have hcomm := LinearMap.congr_fun
    (i.toIntertwiningMap.isIntertwining' (GeneralLinear.scalar s)) v
  change i.toLinearEquiv (A.obj.representation (GeneralLinear.scalar s) v) =
    B.obj.representation (GeneralLinear.scalar s) (i.toLinearEquiv v) at hcomm
  rw [← hcomm]
  rw [hA, map_smul]

theorem isUnitaryCentralCharacter_carrierUnitaryLatticeEquiv
    (x : UnitaryLattice.{uK, uV} K) (ω : K.Carrierˣ →* ℂˣ)
    (h : IsUnitaryCentralCharacter K x ω) :
    IsUnitaryCentralCharacter K (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) ω := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨fun b => f ((carrierUnitaryBasisEquiv.{uK, uV, uX} K).symm b), ?_, ?_⟩
  · rintro b hb
    obtain ⟨b, rfl⟩ := (carrierUnitaryBasisEquiv.{uK, uV, uX} K).surjective b
    simpa only [Equiv.symm_apply_apply] using
      carrier_basisCentralCharacter.{uK, uV, uX} K b _
        (hf b ((carrier_mem_support_iff K x b).mp hb))
  · simp only [carrierUnitaryLatticeEquiv, reindex, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.prod_equivMapDomain, Equiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
private theorem carrier_basisPairLPolynomial
    (ψ : NontrivialAdditiveCharacter K) (ν : LocalAdditiveHaarMeasure K)
    (a b : UnitaryBasis.{uK, uV} K) (P : Polynomial ℂ)
    (h : IsUnitaryBasisPairLPolynomial K ψ ν a b P) :
    IsUnitaryBasisPairLPolynomial K ψ ν
      (carrierUnitaryBasisEquiv.{uK, uV, uX} K a) (carrierUnitaryBasisEquiv K b) P := by
  obtain ⟨⟨⟨_ | r, hr⟩, π⟩, hπ⟩ := a
  · exact absurd hr (lt_irrefl 0)
  obtain ⟨⟨⟨_ | n, hn⟩, τ⟩, hτ⟩ := b
  · exact absurd hn (lt_irrefl 0)
  obtain ⟨A, rfl⟩ := Quotient.exists_rep π
  obtain ⟨B, rfl⟩ := Quotient.exists_rep τ
  let C := K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX}
  obtain ⟨A', hA'⟩ := Quotient.exists_rep (C (r + 1) A.isoClass)
  obtain ⟨B', hB'⟩ := Quotient.exists_rep (C (n + 1) B.isoClass)
  change A'.isoClass = C (r + 1) A.isoClass at hA'
  change B'.isoClass = C (n + 1) B.isoClass at hB'
  obtain ⟨i⟩ := (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff
    (r + 1) A A').mp hA'.symm
  obtain ⟨j⟩ := (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff
    (n + 1) B B').mp hB'.symm
  change IsSupercuspidalPairLPolynomial K ψ ν (C (r + 1) A.isoClass)
    (C (n + 1) B.isoClass) P
  rw [← hA', ← hB']
  change RankinSelberg.IsPadicSymmetricLPolynomial K ψ ν
    A.obj.representation B.obj.representation P at h
  exact (RankinSelberg.IsPadicSymmetricLPolynomial.congr_equiv i j).mp h

set_option maxHeartbeats 1000000 in
private theorem carrier_basisPairEpsilonFactor
    (ψ : NontrivialAdditiveCharacter K) (ν : LocalAdditiveHaarMeasure K)
    (a b : UnitaryBasis.{uK, uV} K) (c : ℂˣ × ℤ)
    (h : IsUnitaryBasisPairEpsilonFactor K ψ ν a b c) :
    IsUnitaryBasisPairEpsilonFactor K ψ ν
      (carrierUnitaryBasisEquiv.{uK, uV, uX} K a) (carrierUnitaryBasisEquiv K b) c := by
  obtain ⟨⟨⟨_ | r, hr⟩, π⟩, hπ⟩ := a
  · exact absurd hr (lt_irrefl 0)
  obtain ⟨⟨⟨_ | n, hn⟩, τ⟩, hτ⟩ := b
  · exact absurd hn (lt_irrefl 0)
  obtain ⟨A, rfl⟩ := Quotient.exists_rep π
  obtain ⟨B, rfl⟩ := Quotient.exists_rep τ
  let C := K.canonicalTopologicalData.supercuspidalClassCarrierEquiv.{uK, uV, uX}
  obtain ⟨A', hA'⟩ := Quotient.exists_rep (C (r + 1) A.isoClass)
  obtain ⟨B', hB'⟩ := Quotient.exists_rep (C (n + 1) B.isoClass)
  change A'.isoClass = C (r + 1) A.isoClass at hA'
  change B'.isoClass = C (n + 1) B.isoClass at hB'
  obtain ⟨i⟩ := (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff
    (r + 1) A A').mp hA'.symm
  obtain ⟨j⟩ := (K.canonicalTopologicalData.supercuspidalClassCarrierEquiv_isoClass_eq_iff
    (n + 1) B B').mp hB'.symm
  change IsSupercuspidalPairEpsilonFactor K ψ ν (C (r + 1) A.isoClass)
    (C (n + 1) B.isoClass) c
  rw [← hA', ← hB']
  change RankinSelberg.IsPadicSymmetricEpsilonFactor K ψ ν
    A.obj.representation B.obj.representation c at h
  exact (RankinSelberg.IsPadicSymmetricEpsilonFactor.congr_equiv i j).mp h

theorem isUnitaryPairLFactor_carrierUnitaryLatticeEquiv
    (ψ : NontrivialAdditiveCharacter K) (ν : LocalAdditiveHaarMeasure K)
    (x y : UnitaryLattice.{uK, uV} K) (L : RatFunc ℂ)
    (h : IsUnitaryPairLFactor K ψ ν x y L) :
    IsUnitaryPairLFactor K ψ ν
      (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) (carrierUnitaryLatticeEquiv K y) L := by
  obtain ⟨P, hP, rfl⟩ := h
  let C := carrierUnitaryBasisEquiv.{uK, uV, uX} K
  refine ⟨fun a b => P (C.symm a) (C.symm b), ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := C.surjective a
    obtain ⟨b, rfl⟩ := C.surjective b
    simp only [Equiv.symm_apply_apply]
    exact carrier_basisPairLPolynomial K ψ ν a b _
      (hP a ((carrier_mem_support_iff K x a).mp ha) b ((carrier_mem_support_iff K y b).mp hb))
  · simp only [C, carrierUnitaryLatticeEquiv, reindex, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.prod_equivMapDomain, Equiv.symm_apply_apply]

theorem isUnitaryPairEpsilonFactor_carrierUnitaryLatticeEquiv
    (ψ : NontrivialAdditiveCharacter K) (ν : LocalAdditiveHaarMeasure K)
    (x y : UnitaryLattice.{uK, uV} K) (c : ℂˣ × ℤ)
    (h : IsUnitaryPairEpsilonFactor K ψ ν x y c) :
    IsUnitaryPairEpsilonFactor K ψ ν
      (carrierUnitaryLatticeEquiv.{uK, uV, uX} K x) (carrierUnitaryLatticeEquiv K y) c := by
  obtain ⟨f, hf, rfl⟩ := h
  let C := carrierUnitaryBasisEquiv.{uK, uV, uX} K
  refine ⟨fun a b => f (C.symm a) (C.symm b), ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := C.surjective a
    obtain ⟨b, rfl⟩ := C.surjective b
    simp only [Equiv.symm_apply_apply]
    exact carrier_basisPairEpsilonFactor K ψ ν a b _
      (hf a ((carrier_mem_support_iff K x a).mp ha) b ((carrier_mem_support_iff K y b).mp hb))
  · simp only [C, carrierUnitaryLatticeEquiv, reindex, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.prod_equivMapDomain, Finsupp.sum_equivMapDomain, Equiv.symm_apply_apply]

end Langlands.VirtualRepresentation.PadicSupercuspidal

namespace Langlands.Correspondence.LatticeMap

open VirtualRepresentation PadicSupercuspidal

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
  {W : Submodule ℤ (LocalWeil.UnitaryLattice.{uK, uW} K)}
  {A : Submodule ℤ (UnitaryLattice.{uK, uV} K)}

/-- Reindex the automorphic range of a lattice isomorphism in a different
supercuspidal carrier universe. -/
def carrierPostcompose (T : W ≃ₗ[ℤ] A) :
    W ≃ₗ[ℤ] A.map (carrierUnitaryLatticeEquiv.{uK, uV, uX} K).toLinearMap :=
  T ≪≫ₗ (carrierUnitaryLatticeEquiv.{uK, uV, uX} K).submoduleMap A

@[simp]
theorem carrierPostcompose_apply (T : W ≃ₗ[ℤ] A) (x : W) :
    (carrierPostcompose.{uK, uW, uV, uX} K T x : UnitaryLattice.{uK, uX} K) =
      carrierUnitaryLatticeEquiv.{uK, uV, uX} K (T x) := rfl

/-- Changing the automorphic carrier universe preserves the Henniart candidate
properties. -/
theorem henniartProperties_carrierPostcompose (T : W ≃ₗ[ℤ] A)
    (hT : HenniartProperties.{uK, uW, uV, uE} K T) :
    HenniartProperties.{uK, uW, uX, uE} K (carrierPostcompose K T) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y
    rw [carrierPostcompose_apply, carrierPostcompose_apply, unitaryPairing_carrierUnitaryLatticeEquiv]
    exact hT.1.1.1 x y
  · intro x
    rw [carrierPostcompose_apply, unitaryDegree_carrierUnitaryLatticeEquiv]
    exact hT.1.1.2 x
  · intro x
    rw [hT.1.2.1 x]
    simp only [carrierPostcompose_apply]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨carrierUnitaryBasisEquiv K a, by rw [ha, carrierUnitaryLatticeEquiv_generator]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := (carrierUnitaryBasisEquiv K).surjective a
      exact ⟨a, (carrierUnitaryLatticeEquiv.{uK, uV, uX} K).injective
        (ha.trans (carrierUnitaryLatticeEquiv_generator K a).symm)⟩
  · intro x
    obtain ⟨hx, h⟩ := hT.1.2.2.1 x
    exact ⟨hx, by rw [carrierPostcompose_apply, carrierPostcompose_apply, h,
      carrierUnitaryLatticeEquiv_contragredient]⟩
  · intro rec hrec χ hχ
    obtain ⟨hTw, x, hW, hA⟩ := hT.1.2.2.2 rec hrec χ hχ
    constructor
    · intro y
      obtain ⟨hy, h⟩ := hTw y
      exact ⟨hy, by rw [carrierPostcompose_apply, carrierPostcompose_apply, h,
        carrierUnitaryLatticeEquiv_characterTwist]⟩
    · exact ⟨x, hW, by rw [carrierPostcompose_apply, includeUnitary_carrierUnitaryLatticeEquiv,
        hA, carrierLatticeEquiv_rankOne]⟩
  · intro rec hrec x
    obtain ⟨ω, hω, hdet⟩ := hT.2.1 rec hrec x
    exact ⟨ω, isUnitaryCentralCharacter_carrierUnitaryLatticeEquiv K _ _ hω, hdet⟩
  · intro ψ
    obtain ⟨hν, hPair⟩ := hT.2.2 ψ
    refine ⟨hν, fun ν hν' x y => ?_⟩
    obtain ⟨hL, hε⟩ := hPair ν hν' x y
    refine ⟨isUnitaryPairLFactor_carrierUnitaryLatticeEquiv K ψ ν _ _ _ hL, ?_⟩
    intro rec ε hSys
    obtain ⟨c, hW, hA⟩ := hε rec ε hSys
    exact ⟨c, hW, isUnitaryPairEpsilonFactor_carrierUnitaryLatticeEquiv K ψ ν _ _ _ hA⟩

end Langlands.Correspondence.LatticeMap
