import Langlands.Covering.KazhdanPatterson.KPLeviConjugateInduction
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryReduction
import Langlands.Covering.KazhdanPatterson.CoverCuspidalEmbedding
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Representation.Classification.SegmentHeadSupportGeneric
import Langlands.Representation.Aubert.General.AssociatedCokernelTransport

/-! # Cuspidal data attached to a grade of the geometric lemma

A grade of the geometric lemma for `r^{A'} (i^{A} ρ)` has the form `i^{A'}_{Jw}(ᵍ r^A_{Iw} ρ)`
for a minimal permutation `w` and a lift `g` of its permutation matrix. If an irreducible
representation `τ` of `M̃_{A'}` is a subquotient of this grade and `ρ` is irreducible, then there
is one cuspidal datum `(J₀, ρ_c)` with `J₀ ⊆ Iw` such that `ρ ↪ i^A_{J₀} ρ_c` and `τ` is a
subquotient of `i^{A'}_{wJ₀}(ᵍρ_c)`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (permutation)
open Geometric (IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u

section Linear

variable {r : ℕ}

/-- A minimal representative for two root sets is a minimal representative for any smaller
root sets. -/
theorem IsMinimalRepresentative.kp_mono {A A' J J' : Finset (Fin (r - 1))}
    {w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r A) (kpRootShape r A') w) (hJ : J ⊆ A)
    (hJ' : J' ⊆ A') : IsMinimalRepresentative (kpRootShape r J) (kpRootShape r J') w := by
  refine ⟨fun i a b hab => ?_, fun j a b hab => ?_⟩
  · exact IsMinimalRepresentative.lt_of_lt hw
      (kpBlock_eq_of_subset hJ (by simp [kpBlock]))
      (Geometric.index_strictMono _ _ hab)
  · exact IsMinimalRepresentative.inv_lt_of_lt hw
      (kpBlock_eq_of_subset hJ' (by simp [kpBlock]))
      (Geometric.index_strictMono _ _ hab)

/-- `BlocksInto` passes to a finer source root set. -/
theorem BlocksInto.mono_left {I I' J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}
    (h : BlocksInto I J w) (hI' : I' ⊆ I) : BlocksInto I' J w := fun a b hab =>
  h a b (kpBlock_eq_of_subset hI' hab)

end Linear

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If conjugation by a lift `g` of the permutation matrix of `w` carries `M̃_{Iw}` onto
`M̃_{Jw}`, then `w` carries the blocks of `Iw` into the blocks of `Jw`. -/
theorem blocksInto_of_kpStandardLevi_conj {Iw Jw : Finset (Fin (r - 1))}
    {w : Equiv.Perm (Fin r)} {g : σ.Extension} (hgw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw) :
    BlocksInto Iw Jw w := by
  refine blocksInto_of_conj_le (R := F) fun m hm => ?_
  obtain ⟨x, hx⟩ := projection_surjective σ
    (permutation r F w * m * (permutation r F w)⁻¹)
  have hxm : g⁻¹ * x * g ∈ kpStandardLevi σ Iw := by
    rw [mem_kpStandardLevi, map_mul, map_mul, map_inv, hgw, hx]
    have hc : (permutation r F w)⁻¹ * (permutation r F w * m * (permutation r F w)⁻¹) *
        permutation r F w = m := by group
    rw [hc]
    exact hm
  have h := (hg x).mpr hxm
  rw [mem_kpStandardLevi, hx] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- Cuspidal data attached to a grade of the geometric lemma containing an irreducible
representation `τ`. Given a minimal representative `w` for `(A, A')`, root sets `Iw ⊆ A`,
`Jw ⊆ A'`, a lift `g` of the permutation matrix of `w` with `M̃_{Jw} = g M̃_{Iw} g⁻¹`, an
irreducible `ρ` of `M̃_A`, and an irreducible `τ` of `M̃_{A'}` that is a subquotient of
`i^{A'}_{Jw}(ᵍ r^A_{Iw} ρ)`, there is an irreducible cuspidal `ρ_c` of `M̃_{J₀}`, `J₀ ⊆ Iw`,
with `ρ ↪ i^A_{J₀} ρ_c` and `τ` a subquotient of `i^{A'}_{wJ₀}(ᵍρ_c)`. -/
theorem exists_cuspidalData_of_isSubquotient_kpGeometricGrade
    {A A' Iw Jw : Finset (Fin (r - 1))} (hIw : Iw ⊆ A) (hJw : Jw ⊆ A')
    {w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r A) (kpRootShape r A') w)
    (g : σ.Extension) (hgw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ A))
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ A')) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ρ.IsIrreducible → τ.IsIrreducible →
    τ.IsSubquotient ((kpLeviInduction.{u, u} σ D hn hJw).obj
      ((conjugationFunctor g hg).obj ((kpLeviJacquet.{u, u} σ D hn hIw).obj ρ))) →
    ∃ (J₀ : Finset (Fin (r - 1))) (hJ₀ : J₀ ⊆ Iw)
      (ρc : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J₀)),
      ρc.IsIrreducible ∧ IsKPStandardCuspidal σ D hn J₀ ρc ∧
      SmoothRep.IsSubrepresentation ρ ((kpLeviInduction.{u, u} σ D hn (hJ₀.trans hIw)).obj ρc) ∧
      ∃ (hw₀ : IsMinimalRepresentative (kpRootShape r J₀) (kpRootShape r Jw) w)
        (hs : BlocksInto J₀ Jw w),
        τ.IsSubquotient
          ((kpLeviInduction.{u, u} σ D hn ((conjugateRoots_subset hs).trans hJw)).obj
            ((conjugationFunctor g (mem_kpStandardLevi_conjugateRoots_iff σ hw₀ hs hgw)).obj
              ρc)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hρ hτ hsub
  -- An irreducible subquotient `ν` of `r^A_{Iw} ρ` carries `τ`.
  have hfinJ := kpLeviJacquet_hasFiniteLength_of_isIrreducible σ D hn hIw ρ hρ
  have hIndJw := kpLeviInduction_mapsShortExactIntertwiners σ D hn hJw
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 Jw A' hJw)
  have hΦ : Classification.SegmentHeadSupport.PreservesShortExact
      (conjugationFunctor g hg ⋙ kpLeviInduction.{u, u} σ D hn hJw) := by
    intro S P Q i q hi hq hex
    obtain ⟨h1, h2, h3⟩ :=
      Aubert.General.conjugationFunctor_mapsShortExactIntertwiners g hg S P Q i q hi hq hex
    exact hIndJw _ _ _ _ _ h1 h3 h2
  obtain ⟨ν, hν, hνsub, hτν⟩ :=
    Classification.SegmentHeadSupport.exists_irreducible_of_isSubquotient_map hΦ hfinJ hτ hsub
  -- A cuspidal datum of `ν`.
  obtain ⟨J₀, hJ₀, ρc, hρc, hcusp, q, hq, j, hj⟩ :=
    exists_kpLeviCuspidalQuotient_and_embedding kpLeviParabolicGeometry kpLeviParabolicStages
      F r n σ D hn Iw ν hν
  refine ⟨J₀, hJ₀, ρc, hρc, hcusp, ?_, ?_⟩
  · -- `ρ ↪ i^A_{J₀} ρ_c`.
    have hsq1 : ρc.IsSubquotient
        ((kpLeviJacquet.{u, u} σ D hn hJ₀).obj ((kpLeviJacquet.{u, u} σ D hn hIw).obj ρ)) :=
      isSubquotient_kpLeviJacquet_of_isSubquotient σ D hn kpLeviParabolicGeometry hJ₀ ν _ ρc q
        hq hνsub
    obtain ⟨est⟩ := (kpLeviParabolicStages F r n σ D hn).1 J₀ Iw A hJ₀ hIw
    have hsq2 : ρc.IsSubquotient ((kpLeviJacquet.{u, u} σ D hn (hJ₀.trans hIw)).obj ρ) :=
      SmoothRep.IsSubquotient.of_iso_right hsq1 (est.app ρ)
    obtain ⟨p, hp⟩ := (kpLeviCuspidalSplitting F r n σ D hn).2 J₀ _ ρc
      (kpLeviJacquet_hasFiniteLength_of_isIrreducible σ D hn (hJ₀.trans hIw) ρ hρ) hρc hcusp
      hsq2
    let : ρc.representation.IsIrreducible := hρc
    have hnt : Nontrivial ρc := CuspidalSupport.nontrivial_of_isIrreducible ρc.representation
    obtain ⟨f, x, hx⟩ := exists_kpLeviInduction_hom_ne_zero_of_surjective σ D hn
      kpLeviParabolicGeometry (hJ₀.trans hIw) ρ ρc hnt p hp
    have hf : SmoothRep.hom f ≠ 0 := fun h => hx (by rw [h]; rfl)
    let : ρ.representation.IsIrreducible := hρ
    exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom f)).resolve_right
      hf⟩
  · -- `τ` is a subquotient of `i^{A'}_{wJ₀}(ᵍρ_c)`.
    have hs : BlocksInto J₀ Jw w :=
      (blocksInto_of_kpStandardLevi_conj σ hgw hg).mono_left hJ₀
    have hw₀ : IsMinimalRepresentative (kpRootShape r J₀) (kpRootShape r Jw) w :=
      IsMinimalRepresentative.kp_mono hw (hJ₀.trans hIw) hJw
    refine ⟨hw₀, hs, ?_⟩
    let hgJ := mem_kpStandardLevi_conjugateRoots_iff σ hw₀ hs hgw
    let eCI := kpLeviInductionConjugationIso σ D hn hJ₀ hw₀ hs g hgw hg hgJ ρc
    let cj := (conjugationFunctor g hg).map j
    have hcj : Function.Injective (SmoothRep.hom cj) := hj
    let IndJw := kpLeviInduction.{u, u} σ D hn hJw
    let k := IndJw.map (cj ≫ eCI.hom)
    have hk : Function.Injective (SmoothRep.hom k) :=
      ExactSmoothTransport.map_injective IndJw hIndJw _
        ((SmoothRep.hom_hom_injective eCI).comp hcj)
    obtain ⟨est2⟩ := (kpLeviParabolicStages F r n σ D hn).2 (conjugateRoots J₀ w) Jw A'
      (conjugateRoots_subset hs) hJw
    let e2 := est2.app ((conjugationFunctor g hgJ).obj ρc)
    have he2 : Function.Injective (SmoothRep.hom e2.hom) := SmoothRep.hom_hom_injective e2
    have hsubrep : SmoothRep.IsSubrepresentation
        (IndJw.obj ((conjugationFunctor g hg).obj ν))
        ((kpLeviInduction.{u, u} σ D hn ((conjugateRoots_subset hs).trans hJw)).obj
          ((conjugationFunctor g hgJ).obj ρc)) :=
      ⟨k ≫ e2.hom, he2.comp hk⟩
    have hτν' : τ.IsSubquotient (IndJw.obj ((conjugationFunctor g hg).obj ν)) := hτν
    exact smoothSubquotientTransitivity ℂ _ _ _ _ hτν' hsubrep.isSubquotient

end Cover

end Langlands.KazhdanPatterson
