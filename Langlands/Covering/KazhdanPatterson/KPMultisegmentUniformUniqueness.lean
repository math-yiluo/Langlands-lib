import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordUniqueness
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumerationClause
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility

/-! # Isomorphic Zelevinsky socles of one cuspidal rank have weakly equivalent multisegments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section UniformRank

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- All segments of the ordering `d` have cuspidal rank `d₀`. -/
def KPMultisegmentOrdering.HasUniformCuspidalRank {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (d₀ : ℕ) : Prop :=
  ∀ i, (d.segments i).val.rank = d₀

/-- Uniform cuspidal rank depends only on the multisegment of an ordering. -/
theorem KPMultisegmentOrdering.HasUniformCuspidalRank.of_multisegment_eq {r d₀ : ℕ}
    {d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (hm : d'.multisegment = d.multisegment) (hrank : d.HasUniformCuspidalRank d₀) :
    d'.HasUniformCuspidalRank d₀ := by
  intro i
  have hmem : d'.segments i ∈ d.multisegment := by
    rw [← hm]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  rw [← hk]
  exact hrank k

end UniformRank

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

include hH hψ in
/-- For the Hilbert-pairing family, under the statements used for enumeration independence and
existence of the products, a representation realizing `Z(m)_ω` along an allowed ordering of one
cuspidal rank embeds in the socle product along a word-sorted allowed reordering. -/
theorem KPMultisegmentOrdering.exists_isWordSorted_injective_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    {r d₀ : ℕ} (hr : 0 < r) (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (hrank : d.HasUniformCuspidalRank d₀)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε) (hX : d.IsZelevinskySocle ω X) :
    ∃ d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r,
      d'.multisegment = d.multisegment ∧ d'.HasUniformCuspidalRank d₀ ∧
      d'.IsWordSorted a ∧
      ∃ P : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε, d'.IsSocleProduct ω P ∧
        ∃ j : (letI := (D r).topology; X.obj ⟶ P.obj),
          (letI := (D r).topology; Function.Injective (SmoothRep.hom j)) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨hallowed, Q, hQ, hsoc⟩ := hX
  obtain ⟨d', hm, hallowed', hsorted⟩ := d.exists_isWordSorted hExp a ha
  have hrank' : d'.HasUniformCuspidalRank d₀ :=
    KPMultisegmentOrdering.HasUniformCuspidalRank.of_multisegment_eq hm hrank
  have hcompat : d.IsCompatible ω :=
    KPMultisegmentOrdering.IsSocleProduct.isCompatible
      (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ)
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ
  have hweak : d.multisegment.IsWeaklyEquivalent d'.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm])
  have hcompat' : d'.IsCompatible ω :=
    (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H hH hn hA c hc
      ψ hψ D ε hr d d' hweak ω).mp hcompat
  obtain ⟨P, hP⟩ := KPMultisegmentOrdering.exists_socleProduct_hilbertFamily hζ H hH hn hA c hc
    ψ hψ D ε hS hr d' ω hcompat'
  have hsame : d.multisegment.SameSegments d'.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hm]
  obtain ⟨e⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
    hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d d' ω hallowed hallowed' hsame).1
      Q P hQ hP
  obtain ⟨_, j₀, hj₀, -⟩ := hsoc
  let e' := (ObjectProperty.ι _).mapIso e
  refine ⟨d', hm, hrank', hsorted, P, hP, SmoothRep.ofHom j₀ ≫ e'.hom, ?_⟩
  rw [SmoothRep.hom_comp, SmoothRep.hom_ofHom]
  exact (SmoothRep.hom_hom_injective e').comp hj₀

include hH hψ in
/-- **Isomorphic Zelevinsky socles of one cuspidal rank.** For the Hilbert-pairing family, under
the statements used for enumeration independence and existence of the products, let `d` and
`d'` be orderings of rank `N * d₀` whose segments all have cuspidal rank `d₀ > 0`, with `N > 0`.
If `X` realizes `Z(m)_ω` along `d`, `X'` realizes `Z(m')_ω'` along `d'`, and `X ≅ X'`, then the
multisegments `m` and `m'` are weakly equivalent. -/
theorem KPMultisegmentOrdering.isWeaklyEquivalent_of_isZelevinskySocle_iso_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {N d₀ : ℕ} (hd : 0 < d₀) (hN : 0 < N)
    (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε (N * d₀))
    (hrank : d.HasUniformCuspidalRank d₀) (hrank' : d'.HasUniformCuspidalRank d₀)
    (ω ω' : Subgroup.center (Gₕ (N * d₀)).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ (N * d₀)) (D (N * d₀)).topology ε)
    (hX : d.IsZelevinskySocle ω X) (hX' : d'.IsZelevinskySocle ω' X')
    (e : letI := (D (N * d₀)).topology; X ≅ X') :
    d.multisegment.IsWeaklyEquivalent d'.multisegment := by
  let _ : TopologicalSpace (Gₕ (N * d₀)).Extension := (D (N * d₀)).topology
  have hr : 0 < N * d₀ := Nat.mul_pos hN hd
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hπ : X.obj.IsIrreducible := by
    obtain ⟨_, _, _, hsoc⟩ := hX
    exact hsoc.1
  obtain ⟨ds, hm, hranks, hs, P, hP, j, hj⟩ :=
    d.exists_isWordSorted_injective_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone
      hcomm htwo a ha hr hrank ω X hX
  obtain ⟨ds', hm', hranks', hs', P', hP', j', hj'⟩ :=
    d'.exists_isWordSorted_injective_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone
      hcomm htwo a ha hr hrank' ω' X' hX'
  let e' := (ObjectProperty.ι _).mapIso e
  have hj'' : Function.Injective (SmoothRep.hom (e'.hom ≫ j')) := by
    rw [SmoothRep.hom_comp]
    exact hj'.comp (SmoothRep.hom_hom_injective e')
  have h := KPMultisegmentOrdering.isWeaklyEquivalent_of_injective (hn := hn) (hA := hA)
    (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε) (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    (fun s hs C => kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs C)
    (fun _ _ _ _ => rfl) (kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε) a ha hd hN
    ds ds' hranks hranks' hs hs' ω ω' P P' hP hP' X hπ j hj (e'.hom ≫ j') hj''
  rwa [hm, hm'] at h

end Langlands.KazhdanPatterson
