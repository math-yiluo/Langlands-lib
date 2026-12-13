import Langlands.Covering.KazhdanPatterson.KPSatakeExpansion

/-! # Products of cuspidal Euler factors in the KP comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Automorphic Langlands.Unramified

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- The good-place Euler factors are products of the factors of the given blocks
outside a finite set. The list may have repetitions and mixed ranks. -/
def KPIsobaricBlockProduct {r k : ℕ} {V : Finset (FinitePlace K)}
    (c : Fin k → PositiveRankCuspidalClass K)
    (u : {v // v ∉ V} → Eigenvalues (r + 1)) : Prop :=
  ∃ s : ∀ i, SpectralSystem (FinitePlace K) (c i).rank,
    (∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} (c i) (s i)) ∧
    ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hs : v ∉ SpectralSystem.familyExceptional s),
      (u ⟨v, hv⟩).eulerPolynomial =
        ∏ i, (s i).eulerPolynomial v (SpectralSystem.not_mem_exceptional s v hs i)

variable {r k : ℕ} {V : Finset (FinitePlace K)} {c : Fin k → PositiveRankCuspidalClass K}
  {u : {v // v ∉ V} → Eigenvalues (r + 1)} {D : IsobaricData K}

theorem KPIsobaricBlockProduct.isobaric (h : KPIsobaricBlockProduct (V := V) c u) :
    KPHasIsobaricParameters (V := V) (Finset.univ.val.map c) u := by
  obtain ⟨s, hs, hp⟩ := h
  have hrank : (∑ i, (c i).rank) = IsobaricData.rank (Finset.univ.val.map c) := by
    rw [IsobaricData.rank, Multiset.map_map]
    rfl
  have hsame : ∀ {m : ℕ} (e : (∑ i, (c i).rank) = m),
      (SpectralSystem.finiteSum s).SameEulerPolynomials (e ▸ SpectralSystem.finiteSum s) := by
    intro m e
    subst m
    exact SpectralSystem.sameEulerPolynomials_refl _
  refine ⟨hrank ▸ SpectralSystem.finiteSum s, ⟨k, c, rfl, s, hs, hsame hrank⟩, ?_⟩
  filter_upwards [hp, hsame hrank, (SpectralSystem.familyExceptional s).eventually_cofinite_notMem]
    with v he he' hs' hv ht
  exact ((he hv hs').trans (SpectralSystem.finiteSum_eulerPolynomial s v hs').symm).trans
    (he' hs' ht)

theorem KPHasIsobaricParameters.iff_blocks : KPHasIsobaricParameters (V := V) D u ↔
    ∃ (m : ℕ) (a : Fin m → PositiveRankCuspidalClass K),
      Finset.univ.val.map a = D ∧ KPIsobaricBlockProduct (V := V) a u := by
  constructor
  · rintro ⟨t, ⟨m, a, ha, s, hs, hst⟩, ht⟩
    refine ⟨m, a, ha, s, hs, ?_⟩
    filter_upwards [ht, hst, t.exceptional.eventually_cofinite_notMem] with v he he' ht' hv hs'
    exact ((he hv ht').trans (he' hs' ht').symm).trans
      (SpectralSystem.finiteSum_eulerPolynomial s v hs')
  · rintro ⟨m, a, rfl, h⟩
    exact h.isobaric

theorem KPIsobaricBlockProduct.proper (h : KPIsobaricBlockProduct (V := V) c u) (hk : k ≠ 1) :
    ∃ D : IsobaricData K, Multiset.card D ≠ 1 ∧ KPHasIsobaricParameters (V := V) D u :=
  ⟨Finset.univ.val.map c, by simpa using hk, h.isobaric⟩

/-- Even after ignoring further exceptional places, the parameters still determine
all the classes and their multiplicities. -/
theorem KPHasIsobaricParameters.unique {W : Finset (FinitePlace K)} {m : ℕ}
    {a : {v // v ∉ W} → Eigenvalues (m + 1)} {E : IsobaricData K}
    (hu : KPHasIsobaricParameters (V := V) D u) (ha : KPHasIsobaricParameters (V := W) E a)
    (h : ∀ᶠ v in cofinite, ∀ (hv : v ∉ V) (hw : v ∉ W),
      (u ⟨v, hv⟩).eulerPolynomial = (a ⟨v, hw⟩).eulerPolynomial) : D = E := by
  obtain ⟨p, f, rfl, s, hs, hu⟩ := KPHasIsobaricParameters.iff_blocks.mp hu
  obtain ⟨q, g, rfl, t, ht, ha⟩ := KPHasIsobaricParameters.iff_blocks.mp ha
  have he : (SpectralSystem.finiteSum s).SameEulerPolynomials (SpectralSystem.finiteSum t) := by
    filter_upwards [hu, ha, h, V.eventually_cofinite_notMem, W.eventually_cofinite_notMem]
      with v h₁ h₂ h₃ hv hw hs' ht'
    refine (SpectralSystem.finiteSum_eulerPolynomial s v hs').trans
      (Eq.trans ?_ (SpectralSystem.finiteSum_eulerPolynomial t v ht').symm)
    exact ((h₁ hv hs').symm.trans (h₃ hv hw)).trans (h₂ hw ht')
  obtain ⟨e, he⟩ :=
    Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2 K p q f g s t hs ht he
  simp only [show f = g ∘ e from funext he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem KPIsobaricBlockProduct.separate_singleton {C : PositiveRankCuspidalClass K}
    {a : {v // v ∉ V} → Eigenvalues (r + 1)}
    (h : KPIsobaricBlockProduct (V := V) c u) (hk : k ≠ 1)
    (ha : KPHasIsobaricParameters (V := V) (IsobaricData.ofCuspidal C) a)
    (S : Finset (FinitePlace K)) : ∃ w : {v // v ∉ V}, w.val ∉ S ∧ u w ≠ a w := by
  by_contra! hsame
  obtain ⟨D, hD, hu⟩ := h.proper hk
  apply hD
  have he : D = IsobaricData.ofCuspidal C := by
    apply hu.unique ha
    filter_upwards [S.eventually_cofinite_notMem] with v hv hV _
    rw [hsame ⟨v, hV⟩ hv]
  rw [he, IsobaricData.ofCuspidal, Multiset.card_singleton]

end Langlands.KazhdanPatterson
