import Langlands.Representation.RankinSelberg.UnitarySupportPairGammaOrder
import Langlands.Representation.RankinSelberg.SupportFieldTransport

/-! # Gamma orders at zero from supercuspidal supports over an identified field -/

noncomputable section

set_option autoImplicit false

universe uK uJ uV uV₂ uW₂

namespace Langlands.RankinSelberg

open GeneralLinear Correspondence HarmonicAnalysis LocalFactor Whittaker
open VirtualRepresentation.PadicSupercuspidal (continuous_algEquiv)
open scoped Classical

/-- For two finite families, the number of pairs `(x, y)` with `x` in the first
multiset and `y` in the second and `x = y`, counted with multiplicity, is the number
of index pairs `(i, j)` with `a i = b j`. -/
theorem sum_map_count_ofFn {X : Type*} [DecidableEq X] {k l : ℕ} (a : Fin k → X)
    (b : Fin l → X) :
    ((List.ofFn a : Multiset X).map fun x => ((List.ofFn b : Multiset X).count x : ℤ)).sum =
      ∑ i, ∑ j, if a i = b j then (1 : ℤ) else 0 := by
  rw [← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.map_map]
  apply Finset.sum_congr rfl
  intro i _
  change ((Finset.univ.val.map b).count (a i) : ℤ) = _
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.sum_ite]
  simp

set_option maxHeartbeats 1600000 in
/-- Let `π`, `σ` be representations of `GL_{r+1}(J)`, `GL_{t+1}(J)` whose pullbacks
along `α : K ≃ J` are equivalent to smooth representations of `GL(K)` with
supercuspidal supports `sπ`, `sσ` consisting of unitarizable classes. The order at
`s = 0` of the symmetric gamma factor of `(π, σ)` is the number of pairs
`(x, y) ∈ sπ × sσ` with `x = y^∨`, counted with multiplicity. -/
theorem supportPairGammaOrder_fieldEquiv
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (J : PadicField.{uJ} p)
    (α : K.Carrier ≃ₐ[Padic p] J.Carrier)
    (ψ : letI := J.canonicalTopologicalData.topology; UnitaryAdditiveCharacter J.Carrier)
    (ν : PadicAbelian.SelfDualHaar J.canonicalTopologicalData ψ) {r t : ℕ}
    (ρπ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (r + 1) K.Carrier))
    (ρσ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear (t + 1) K.Carrier))
    (sπ sσ : Multiset (Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat))
    (hsπ : K.canonicalTopologicalData.IsSupercuspidalSupport ρπ
      (sπ.map (supercuspidalSupportDatum K)))
    (hsσ : K.canonicalTopologicalData.IsSupercuspidalSupport ρσ
      (sσ.map (supercuspidalSupportDatum K)))
    (huπ : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sπ, SupercuspidalClass.IsUnitarizable x.2)
    (huσ : letI := K.canonicalTopologicalData.topology
      ∀ x ∈ sσ, SupercuspidalClass.IsUnitarizable x.2)
    {V₂ : Type uV₂} [AddCommGroup V₂] [Module ℂ V₂]
    {W₂ : Type uW₂} [AddCommGroup W₂] [Module ℂ W₂]
    (π : Representation ℂ (GeneralLinear (r + 1) J.Carrier) V₂)
    (σ : Representation ℂ (GeneralLinear (t + 1) J.Carrier) W₂)
    (eπ : letI := K.canonicalTopologicalData.topology
      letI := J.canonicalTopologicalData.topology
      Representation.Equiv (π.comp (GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
        (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm)).toMonoidHom)
        ρπ.representation)
    (eσ : letI := K.canonicalTopologicalData.topology
      letI := J.canonicalTopologicalData.topology
      Representation.Equiv (σ.comp (GeneralLinear.fieldEquiv (t + 1) α.toRingEquiv
        (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm)).toMonoidHom)
        ρσ.representation)
    (G : RatFunc ℂ) (hG : IsPadicSymmetricGammaFactor J ψ ν.val π σ G) :
    meromorphicOrderAt
        (rationalSpectralValue J.canonicalTopologicalData.residueCardinality G) 0 =
      (((sπ.map fun x => ((sσ.map fun y =>
          (⟨y.1, supercuspidalDual K y.2⟩ :
            Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)).count x : ℤ)).sum :
        ℤ) : WithTop ℤ) := by
  let := K.canonicalTopologicalData.topology
  let := J.canonicalTopologicalData.topology
  obtain ⟨k, a, hk, A, ha, hA, hπ⟩ :=
    exists_irreducibleComponent_of_fieldEquiv_support K J α ρπ sπ hsπ π eπ
  obtain ⟨l, b, hl, B, hb, hB, hσ⟩ :=
    exists_irreducibleComponent_of_fieldEquiv_support K J α ρσ sσ hsσ σ eσ
  have hAu (i : Fin k) : IsUnitarizable (A i).obj.representation := by
    have h := huπ (a i) (by rw [← ha]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    rw [← hA i] at h
    exact (SupercuspidalClass.isUnitarizable_fieldPullback_iff α.toRingEquiv
      (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm) (A i).isoClass).mp h
  have hBu (j : Fin l) : IsUnitarizable (B j).obj.representation := by
    have h := huσ (b j) (by rw [← hb]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
    rw [← hB j] at h
    exact (SupercuspidalClass.isUnitarizable_fieldPullback_iff α.toRingEquiv
      (continuous_algEquiv K J α) (continuous_algEquiv J K α.symm) (B j).isoClass).mp h
  rw [unitarySupportPairGammaOrder p J ψ ν (fun i => (a i).1) (fun j => (b j).1) hk hl A B
    hAu hBu π σ hπ hσ G hG]
  apply congrArg (fun x : ℤ => (x : WithTop ℤ))
  have hbd : (sσ.map fun y =>
      (⟨y.1, supercuspidalDual K y.2⟩ :
        Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)) =
      (List.ofFn (fun j => (⟨(b j).1, supercuspidalDual K (b j).2⟩ :
        Σ m : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K m.succPNat)) : Multiset _) := by
    rw [← hb, Multiset.map_coe, List.map_ofFn]
    rfl
  rw [hbd, ← ha, sum_map_count_ofFn]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact if_congr (isRankContragredient_iff_fieldPullback_eq_dual K J α (A i) (B j)
    (a i).2 (b j).2 (hA i) (hB j)) rfl rfl

end Langlands.RankinSelberg
