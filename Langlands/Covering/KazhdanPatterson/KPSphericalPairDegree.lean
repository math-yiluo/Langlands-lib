import Langlands.BaseChange.DualSphericalSpectrumAtCompletion
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Correspondence.AutomorphicActualGamma
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonBlockExistence
import Langlands.Representation.RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityProof
import Langlands.Representation.Whittaker.PadicCharacterIndependence
import Langlands.Group.GL.RankReindex

/-! # Degree of a spherical pair polynomial -/

noncomputable section
namespace Langlands.KazhdanPatterson
open RankinSelberg MeasureTheory HarmonicAnalysis GeneralLinear _root_.Polynomial
open Correspondence Unramified Global.CuspidalPairFunctionalEquation

private theorem euler_degree {n : ℕ} (s t : Eigenvalues n) :
    (pairEulerPolynomial s t).natDegree = n * n := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective n s
  obtain ⟨w, rfl⟩ := Eigenvalues.ofTuple_surjective n t
  let R (i j : Fin n) : ℂ[X] := 1 - C ((z i : ℂ) * ↑(w j)) * X
  have hr (i j) : R i j ≠ 0 := ne_zero_of_coeff_zero_eq_one (by simp [R])
  have hd (i j) : (R i j).natDegree = 1 := by
    have hu := mul_ne_zero (z i).ne_zero (w j).ne_zero
    unfold R
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp only [natDegree_C_mul hu, natDegree_X, natDegree_one, zero_lt_one]
  have hi (i) : (∏ j, R i j).natDegree = n := by
    rw [natDegree_prod _ _ (fun j _ => hr i j)]
    simp [hd]
  rw [pairEulerPolynomial_ofTuple]
  change (∏ i, ∏ j, R i j).natDegree = n * n
  rw [natDegree_prod _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hr i j))]
  simp [hi]

section Padic
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local notation "T" => F.canonicalTopologicalData
local instance degreeTopology : TopologicalSpace F.Carrier := (T).topology
local instance degreeGroupTopology (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearTopologicalGroup n

set_option maxHeartbeats 1200000 in
private theorem degree_padic {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r+1) F.Carrier) V)
    (ρ : Representation ℂ (GeneralLinear (r+1) F.Carrier) W)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (P : ℂ[X])
    (hP : IsPadicSymmetricLPolynomial F ψ ν π (smoothContragredient ρ) P)
    (hg : Whittaker.IsGeneric ψ r π) (hg' : Whittaker.IsGeneric ψ r ρ)
    (hs : fixedVectors π (sphericalSubgroup F r) ≠ ⊥)
    (hs' : fixedVectors ρ (sphericalSubgroup F r) ≠ ⊥) :
    P.natDegree = (r+1)*(r+1) := by
  let A : AutomorphicObject.{0,0} F r.succPNat := ⟨SmoothRep.of π hg.2.1.1, hg.1, hg.2.1⟩
  let B : AutomorphicObject.{0,0} F r.succPNat := ⟨SmoothRep.of ρ hg'.2.1.1, hg'.1, hg'.2.1⟩
  have hd := isGeneric_contragredient (F := F) (π := B.obj) hg'
  let D : AutomorphicObject.{0,0} F r.succPNat := ⟨B.obj.contragredient, hd.1, hd.2.1⟩
  obtain ⟨s, hA⟩ := sphericalHeckeSpectrumExistence p F r A hs
  obtain ⟨t, hB⟩ := sphericalHeckeSpectrumExistence p F r B hs'
  have hD := BaseChange.hasSphericalHeckeSpectrum_of_smoothContragredient F B D
    (Representation.Equiv.refl _) t hB
  obtain ⟨ν₀⟩ := HighlyRamified.nonempty_selfDualHaar F ψ
  obtain ⟨Q, hQ⟩ := langlandsPairLFactorExistence.{0,0,0} p F ψ ν₀ r r A.obj D.obj hg.1 hg.2.1 hd.1 hd.2.1
  have hpq : P = Q := hP.unique_of_measure (hQ.isPadicSymmetricLPolynomial hg hd)
  have hqe := isAutomorphicPairLPolynomial_eq_pairEulerPolynomial F ψ ν₀.property A D
    (hasSphericalSpectrum_of_hasSphericalHeckeSpectrum F A s hA)
    (hasSphericalSpectrum_of_hasSphericalHeckeSpectrum F D _ hD)
    ((isAutomorphicPairLPolynomial_iff F A D A.obj D.obj
      (Representation.Equiv.refl _) (Representation.Equiv.refl _)).mpr hQ)
  rw [hpq, hqe]
  exact euler_degree _ _

end Padic

open ValuativeRel

/-- The Rankin–Selberg polynomial pairing a generic spherical representation
with the dual of another of the same rank has full degree. -/
def KPSphericalPairDegree (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ) : Prop :=
  0 < n → ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n K) V) (ρ : Representation ℂ (GeneralLinear n K) W),
    (∃ (r : ℕ) (hr : r+1 = n) (ψ : UnitaryAdditiveCharacter K),
      Whittaker.IsGeneric ψ r (π.comp (GeneralLinear.reindex (R := K) (finCongr hr)).toMonoidHom)) →
    (∃ (r : ℕ) (hr : r+1 = n) (ψ : UnitaryAdditiveCharacter K),
      Whittaker.IsGeneric ψ r (ρ.comp (GeneralLinear.reindex (R := K) (finCongr hr)).toMonoidHom)) →
    fixedVectors π (GeneralLinearGroup.integralSubgroup (Fin n) (valuation K).integer) ≠ ⊥ →
    fixedVectors ρ (GeneralLinearGroup.integralSubgroup (Fin n) (valuation K).integer) ≠ ⊥ →
    ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (P : ℂ[X]),
      AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient ρ) P →
      P.natDegree = n * n

set_option maxHeartbeats 800000 in
private theorem degree_with_topology {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
    [CharZero F.Carrier] (S : F.TopologicalData) (r : ℕ) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    KPSphericalPairDegree F.Carrier (r+1) := by
  obtain rfl := S.eq_canonicalTopologicalData
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ V W _ _ _ _ π ρ hg hg' hs hs' ψ ν P hP
  have hK : GeneralLinearGroup.integralSubgroup (Fin (r+1)) (valuation F.Carrier).integer =
      sphericalSubgroup F r := by
    ext g
    rw [GeneralLinearGroup.mem_integralSubgroup, sphericalSubgroup, Conductor.mem_integralSubgroup]
  rw [hK] at hs hs'
  refine degree_padic F π ρ ψ ν P hP ?_ ?_ hs hs'
  · obtain ⟨k, hk, χ, hχ⟩ := hg
    have he := Nat.succ.inj hk
    subst k
    rw [reindex_finCongr_rfl] at hχ
    exact (T.isGeneric_iff_character π χ ψ).mp hχ
  · obtain ⟨k, hk, χ, hχ⟩ := hg'
    have he := Nat.succ.inj hk
    subst k
    rw [reindex_finCongr_rfl] at hχ
    exact (T.isGeneric_iff_character ρ χ ψ).mp hχ

theorem kpSphericalPairDegree {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {n : ℕ} : KPSphericalPairDegree K n := by
  intro hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let : CharZero (CharZeroLocalField.padicField K).Carrier := inferInstanceAs (CharZero K)
  exact degree_with_topology (CharZeroLocalField.padicField K) (CharZeroLocalField.topologicalData K) r hn

end Langlands.KazhdanPatterson
