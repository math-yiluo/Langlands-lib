import Langlands.BaseChange.DualSphericalSpectrumAtCompletion
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Correspondence.AutomorphicActualGamma
import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonBlockExistence
import Langlands.Representation.RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityProof
import Langlands.Representation.Whittaker.PadicCharacterIndependence
import Langlands.Group.GL.RankReindex

/-! # The self-pair pole of a spherical generic representation -/

noncomputable section
namespace Langlands.KazhdanPatterson
open RankinSelberg MeasureTheory HarmonicAnalysis GeneralLinear _root_.Polynomial
open Correspondence Unramified Global.CuspidalPairFunctionalEquation

private theorem diagonal_poles {n : ℕ} (s : Eigenvalues n) :
    n ≤ (pairEulerPolynomial s (s.map (fun x => x⁻¹))).rootMultiplicity 1 := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective n s
  have hm : (Eigenvalues.ofTuple z).map (fun x => x⁻¹) =
      Eigenvalues.ofTuple (fun i => (z i)⁻¹) := by
    apply Sym.ext
    change Multiset.map (fun x : ℂˣ => x⁻¹) (List.ofFn z : Multiset ℂˣ) =
      (List.ofFn (fun i => (z i)⁻¹) : Multiset ℂˣ)
    rw [← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [hm, pairEulerPolynomial_ofTuple]
  let R (i j : Fin n) : ℂ[X] := 1 - C ((z i : ℂ) * ↑((z j)⁻¹)) * X
  have hr (i j) : R i j ≠ 0 := ne_zero_of_coeff_zero_eq_one (by simp [R])
  have hd (i) : 1 ≤ lPolynomialPoleOrderAtZero (R i i) :=
    (rootMultiplicity_pos (hr i i)).mpr (by simp [IsRoot, R, (z i).ne_zero])
  change n ≤ lPolynomialPoleOrderAtZero (∏ i, ∏ j, R i j)
  rw [lPolynomialPoleOrderAtZero_prod _ _ (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j _ => hr i j))]
  calc
    n = ∑ _ : Fin n, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [lPolynomialPoleOrderAtZero_prod _ _ (fun j _ => hr i j)]
      exact (hd i).trans (Finset.single_le_sum (f := fun j => lPolynomialPoleOrderAtZero (R i j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

section Padic
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
local notation "T" => F.canonicalTopologicalData
local instance selfTopology : TopologicalSpace F.Carrier := (T).topology
local instance selfGroupTopology (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearTopologicalGroup n

set_option maxHeartbeats 1200000 in
private theorem spherical_padic {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (r+1) F.Carrier) V)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (P : ℂ[X])
    (hP : IsPadicSymmetricLPolynomial F ψ ν π (smoothContragredient π) P)
    (hg : Whittaker.IsGeneric ψ r π) (hs : fixedVectors π (sphericalSubgroup F r) ≠ ⊥) :
    r+1 ≤ P.rootMultiplicity 1 := by
  let A : AutomorphicObject.{0,0} F r.succPNat := ⟨SmoothRep.of π hg.2.1.1, hg.1, hg.2.1⟩
  have hd := isGeneric_contragredient (F := F) (π := A.obj) hg
  let D : AutomorphicObject.{0,0} F r.succPNat := ⟨A.obj.contragredient, hd.1, hd.2.1⟩
  obtain ⟨s, hA⟩ := sphericalHeckeSpectrumExistence p F r A hs
  have hD := BaseChange.hasSphericalHeckeSpectrum_of_smoothContragredient F A D
    (Representation.Equiv.refl _) s hA
  obtain ⟨ν₀⟩ := HighlyRamified.nonempty_selfDualHaar F ψ
  obtain ⟨Q, hQ⟩ := langlandsPairLFactorExistence.{0,0,0} p F ψ ν₀ r r A.obj D.obj hg.1 hg.2.1 hd.1 hd.2.1
  have hpq : P = Q := hP.unique_of_measure (hQ.isPadicSymmetricLPolynomial hg hd)
  have hqe := isAutomorphicPairLPolynomial_eq_pairEulerPolynomial F ψ ν₀.property A D
    (hasSphericalSpectrum_of_hasSphericalHeckeSpectrum F A s hA)
    (hasSphericalSpectrum_of_hasSphericalHeckeSpectrum F D _ hD)
    ((isAutomorphicPairLPolynomial_iff F A D A.obj D.obj
      (Representation.Equiv.refl _) (Representation.Equiv.refl _)).mpr hQ)
  rw [hpq, hqe]
  exact diagonal_poles s

end Padic

open ValuativeRel

/-- The diagonal Satake factors give at least the rank in the self-pair pole
order of an irreducible spherical representation that is generic or discrete series. -/
def KPSphericalSelfPole (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ) : Prop :=
  0 < n → ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n K) V), π.IsIrreducible →
    (JacquetLanglands.IsSquareIntegrable π ∨
      ∃ (r : ℕ) (hr : r+1 = n) (ψ : UnitaryAdditiveCharacter K),
        Whittaker.IsGeneric ψ r (π.comp (GeneralLinear.reindex (R := K) (finCongr hr)).toMonoidHom)) →
    fixedVectors π (GeneralLinearGroup.integralSubgroup (Fin n) (valuation K).integer) ≠ ⊥ →
    ∀ (ψ : UnitaryAdditiveCharacter K) (ν : letI := borel K; AdditiveHaarMeasure K) (P : ℂ[X]),
      AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient π) P →
      n ≤ P.rootMultiplicity 1

set_option maxHeartbeats 800000 in
private theorem self_with_topology {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
    [CharZero F.Carrier] (S : F.TopologicalData) (r : ℕ) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    KPSphericalSelfPole F.Carrier (r+1) := by
  obtain rfl := S.eq_canonicalTopologicalData
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ V _ _ π hi hg hs ψ ν P hP
  have hK : GeneralLinearGroup.integralSubgroup (Fin (r+1)) (valuation F.Carrier).integer =
      sphericalSubgroup F r := by
    ext g
    rw [GeneralLinearGroup.mem_integralSubgroup, sphericalSubgroup, Conductor.mem_integralSubgroup]
  rw [hK] at hs
  refine spherical_padic F π ψ ν P hP ?_ hs
  rcases hg with hsq | ⟨k, hk, χ, hχ⟩
  · have hsq' : T.IsSquareIntegrable π := hsq
    exact essentiallySquareIntegrable_isGeneric F T r (SmoothRep.of π hsq'.isAdmissible.1)
      hi hsq'.isEssentiallySquareIntegrable ψ
  · have he := Nat.succ.inj hk
    subst k
    rw [reindex_finCongr_rfl] at hχ
    exact (T.isGeneric_iff_character π χ ψ).mp hχ

theorem kpSphericalSelfPole {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] {n : ℕ} : KPSphericalSelfPole K n := by
  intro hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let : CharZero (CharZeroLocalField.padicField K).Carrier := inferInstanceAs (CharZero K)
  exact self_with_topology (CharZeroLocalField.padicField K) (CharZeroLocalField.topologicalData K) r hn

end Langlands.KazhdanPatterson
