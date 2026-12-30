import Langlands.Endoscopy.LClassNormalizationProof
import Langlands.Correspondence.AutomorphicPairFactors
import Langlands.Representation.NormalizedIntertwining.LanglandsPairShiftedFactors
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor
import Langlands.Representation.Classification.SupercuspidalContragredientAux
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Smooth.Contragredient.Equivalence

/-! # Euler polynomials of the two mixed pairs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.Middle
open Parameter Parameter.LocalKind Langlands.Weil.Local Langlands.Correspondence
open Langlands.LocalFactor GeneralLinear NormalizedIntertwining _root_.Polynomial
open GLNormalization RankinSelberg
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime]

section Standalone
variable {K : PadicField.{u} p} {c : FullMap.{u,t,max u l} K}
local instance : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
local instance (n : ℕ) : TopologicalSpace (GeneralLinear n K.Carrier) := K.canonicalGeneralLinearTopology n
local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n K.Carrier) :=
  K.canonicalGeneralLinearTopologicalGroup n

/-- A representation of the Artin image class, possibly on another carrier. -/
def Realizes {a : ℕ} (c : FullMap.{u,t,max u l} K) (ha : 0 < a)
    (φ : LRep nonarchimedean (localWeilGroup K) a)
    (Q : SmoothRep.{0,u,max u l} ℂ (GeneralLinear a K.Carrier)) : Prop :=
  ∃ A : AutomorphicObject.{u,max u l} K ⟨a,ha⟩,
    onLClasses K (artinMap K c) ⟨a,ha⟩ (lClassOf φ) = automorphicClassOf K A ∧
    Nonempty (A.obj.representation.Equiv Q.representation)

/-- Transport a realization along an equivariant linear equivalence. -/
theorem Realizes.trans {a : ℕ} {ha : 0 < a}
    {φ : LRep nonarchimedean (localWeilGroup K) a}
    {Q Q' : SmoothRep.{0,u,max u l} ℂ (GeneralLinear a K.Carrier)}
    (hQ : Realizes c ha φ Q) (e : Q.representation.Equiv Q'.representation) :
    Realizes c ha φ Q' := by
  obtain ⟨A,hA,⟨i⟩⟩ := hQ
  exact ⟨A,hA,⟨i.trans e⟩⟩

/-- The image object supplies the two hypotheses for existence of block factors. -/
theorem Realizes.irred_adm {a : ℕ} {ha : 0 < a}
    {φ : LRep nonarchimedean (localWeilGroup K) a}
    {Q : SmoothRep.{0,u,max u l} ℂ (GeneralLinear a K.Carrier)}
    (hQ : Realizes c ha φ Q) :
    Q.representation.IsIrreducible ∧ Q.IsAdmissible := by
  obtain ⟨A,_,⟨i⟩⟩ := hQ
  exact ⟨(Langlands.isIrreducible_iff_of_equiv i).mp A.property.1,
    isAdmissible_of_equiv i A.property.2⟩

/-- Under the Artin convention the second block's smooth dual cancels
the parameter dual on that block. -/
theorem Realizes.pair (hc : IsFullCorrespondence K c)
    (ψ : NontrivialAdditiveCharacter K) (ν : PadicAbelian.SelfDualHaar K.canonicalTopologicalData ψ)
    {a b : ℕ} {ha : 0 < a} {hb : 0 < b}
    {φ : LRep nonarchimedean (localWeilGroup K) a}
    {ρ : LRep nonarchimedean (localWeilGroup K) b}
    {Q : SmoothRep.{0,u,max u l} ℂ (GeneralLinear a K.Carrier)}
    {P : SmoothRep.{0,u,max u l} ℂ (GeneralLinear b K.Carrier)}
    (hQ : Realizes c ha φ Q) (hP : Realizes c hb ρ P) {L : ℂ[X]}
    (hL : IsBlockPairLPolynomial.{u,l} K ψ ν Q P.contragredient L) :
    L = WeilDeligne.eulerPolynomial (localWDPair.{u,t} K (tensorL (dualL φ) ρ))
      (localInertia K) (localGeometricFrobenius K) := by
  obtain ⟨r,rfl⟩ : ∃ r, a = r+1 := ⟨a-1, by omega⟩
  obtain ⟨s,rfl⟩ : ∃ s, b = s+1 := ⟨b-1, by omega⟩
  obtain ⟨A,hA,⟨e⟩⟩ := hQ
  obtain ⟨B,hB,⟨f⟩⟩ := hP
  let D := localWDClass.{u,t} K r.succPNat (dualLClass (lClassOf φ))
  let H := localWDClass.{u,t} K s.succPNat (lClassOf ρ)
  have hD : c _ D = automorphicClassOf K A := by
    unfold D
    rw [localWDClass_dual_eq]
    exact hA
  have hd : IsSmoothDual K (automorphicClassOf K B) (c _ H) := by
    rw [← hB]
    have h := artin_smoothDual K hc.2.1 s.succPNat (parameterDual K H)
    unfold artinMap at h
    rw [parameterDual_involutive K H] at h
    exact h
  obtain ⟨B',C,hB',hC,⟨g⟩⟩ := hd
  obtain ⟨i⟩ := (automorphicClassOf_eq_iff K B' B).mp hB'
  have hcert : IsAutomorphicPairLPolynomial K ψ ν.val (c _ D) (c _ H) L := by
    refine ⟨A,C,Q,P.contragredient,hD.symm,hC,⟨e.symm⟩,
      ⟨(smoothContragredientEquiv (i.trans f)).trans g⟩,?_⟩
    exact IsLanglandsPairLPolynomial.saturated.{u,l,l} K ψ ν hL
  obtain ⟨_,_,_,_,_,hpair,_⟩ := hc.2.2
  obtain ⟨M,hM,he⟩ := (hpair ψ r s D H).2 ν.val ν.property
  rw [hcert.unique hM]
  change WeilDeligne.rationalLFactorClass (localInertia K) (localGeometricFrobenius K)
    (WeilDeligneRepresentation.tensorClass (parameterForget K D) (parameterForget K H)) = _ at he
  erw [← localWDClass_tensor.{u,t} K r.succPNat s.succPNat (dualLClass (lClassOf φ)) (lClassOf ρ)] at he
  exact RatFunc.algebraMap_injective ℂ (inv_inj.mp he.symm)

end Standalone

end Langlands.Endoscopy.CoTempered.MixedOperators.Middle
