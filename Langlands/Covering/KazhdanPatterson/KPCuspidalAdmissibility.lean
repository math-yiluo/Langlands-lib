import Langlands.Covering.KazhdanPatterson.CoverHarishChandraForwardProof
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Group.GL.SingleBlock
import Langlands.Representation.Geometric.BlockShapeCutCounts
import Langlands.Representation.Smooth.RenardCentralCharacterProof
import Langlands.Representation.Aubert.General.RationalRootAssociationCuspidalityTransport
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Hecke.ActionIntegrand

/-! # Admissibility of irreducible cuspidal representations of covered Levis -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape permutation permutation_entry)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The average of each determinant-unit orbit has finite image. A nonzero vector generates
an irreducible representation, and the finitely many cosets of the product of the
determinant-unit subgroup with the center therefore give a finite spanning set at
each compact open level. -/
theorem isAdmissible_of_isKPStandardCuspidal (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (τ : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible → IsKPStandardCuspidal σ D hn K τ → τ.IsAdmissible := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro τ hirr hcuspidal
  let G := kpStandardLevi σ K
  let H := kpLeviDeterminantUnit σ K
  let N := H ⊔ Subgroup.center G
  have : H.Normal := kpLeviDeterminantUnit_normal σ K
  have : N.Normal := Subgroup.sup_normal _ _
  have : N.FiniteIndex := kpLeviDeterminantUnit_sup_center_finiteIndex σ hn K
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : LocallyCompactSpace G := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : T2Space σ.Extension := D.t2Space
  have : T2Space G := inferInstanceAs (T2Space (kpStandardLevi σ K))
  have : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  have : TotallyDisconnectedSpace G :=
    inferInstanceAs (TotallyDisconnectedSpace (kpStandardLevi σ K))
  have : SigmaCompactSpace σ.Extension := sigmaCompactSpace_extension σ D hn
  have : SigmaCompactSpace G := (kpStandardLevi_isClosed σ D hn K).sigmaCompactSpace
  obtain ⟨χ, hχ⟩ := (Renard.Smooth.centralCharacter.{u, v, v} G (Subgroup.center G)
    le_rfl).1 τ τ.representation τ.isSmooth hirr
  obtain ⟨v₀, hv₀⟩ := FiniteIndexRestriction.exists_ne_zero τ.representation hirr
  refine ⟨τ.isSmooth, fun J => ?_⟩
  obtain ⟨L, hL, hLJ⟩ := kpStandardLevi_exists_compact_openSubgroup_subset σ D hn K _
    (J.isOpen.mem_nhds J.one_mem)
  let avg := Compact.averageMap τ.representation τ.isSmooth L hL
  let f (q : G ⧸ N) (h : H) := avg (τ.representation h.val (τ.representation q.out v₀))
  have hf (q : G ⧸ N) : (Set.range (f q)).Finite := by
    apply HarmonicAnalysis.finite_range_of_locallyConstant_of_hasCompactSupport
    · exact ((Hecke.orbitMap_locallyConstant τ.representation
        (τ.isSmooth (τ.representation q.out v₀))).comp avg).comp_continuous continuous_subtype_val
    · exact hasCompactSupport_average_kpLeviDeterminantUnit σ D hn K τ hcuspidal L hL _
  let S : Submodule ℂ τ := Submodule.span ℂ (⋃ q : G ⧸ N, Set.range (f q))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_iUnion hf)
  have hspan : Submodule.span ℂ (Set.range fun g => τ.representation g v₀) ≤ S.comap avg := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨m, hm, hg⟩ := FiniteIndexRestriction.exists_mem_mul_out N g
    obtain ⟨h, hh, z, hz, heq⟩ := Subgroup.mem_sup_of_normal_right.mp hm
    change avg (τ.representation g v₀) ∈ S
    rw [hg, ← heq, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
      hχ ⟨z, hz⟩, map_smul, map_smul]
    exact S.smul_mem _ (Submodule.subset_span (Set.mem_iUnion.mpr
      ⟨QuotientGroup.mk g, ⟨⟨h, hh⟩, rfl⟩⟩))
  rw [FiniteIndexRestriction.span_orbit_eq_top τ.representation hirr hv₀] at hspan
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  intro x hx
  have hxL : x ∈ fixedVectors τ.representation L.toSubgroup :=
    fun l => hx ⟨l.val, hLJ l.property⟩
  have hxS := hspan (show x ∈ (⊤ : Submodule ℂ τ) from trivial)
  change avg x ∈ S at hxS
  rwa [Compact.averageMap_id τ.representation τ.isSmooth L hL x hxL] at hxS

private theorem kpRootShape_univ_length (hr : 0 < r) :
    (kpRootShape r Finset.univ).length = 1 := by
  have hc := (kpRootShape r Finset.univ).cuts_card
  rw [kpRootShape_cuts, Finset.compl_univ, Finset.card_empty] at hc
  have hp : (kpRootShape r Finset.univ).length ≠ 0 := by
    intro h
    have hs := (kpRootShape r Finset.univ).sum_eq
    have : IsEmpty (Fin (kpRootShape r Finset.univ).length) := Fin.isEmpty_iff.mpr h
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    omega
  omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpStandardLevi_univ (hr : 0 < r) :
    kpStandardLevi σ Finset.univ = ⊤ := by
  apply top_unique
  intro g _
  exact (kpRootShape r Finset.univ).singleBlock_leviEmbedding_surjective
    (kpRootShape_univ_length hr) F (projection σ g)

/-- The covered standard Levi with the full set of simple roots is the whole cover. -/
def kpFullLeviEquiv (hr : 0 < r) :
    letI : TopologicalSpace σ.Extension := D.topology
    kpStandardLevi σ Finset.univ ≃ₜ* σ.Extension := by
  letI : TopologicalSpace σ.Extension := D.topology
  exact
    { toFun := Subtype.val
      invFun := fun g => ⟨g, by rw [kpStandardLevi_univ σ hr]; trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk
        (fun g => by rw [kpStandardLevi_univ σ hr]; trivial) }

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpRootShape_parabolic_ne_top {J : Finset (Fin (r - 1))}
    (hJ : J ⊂ Finset.univ) : (kpRootShape r J).parabolic F ≠ ⊤ := by
  let B := kpRootShape r J
  have hJ' : J ≠ Finset.univ := ne_of_lt hJ
  have hcuts : B.cuts.Nonempty := by
    rw [kpRootShape_cuts, Finset.nonempty_iff_ne_empty]
    intro h
    apply hJ'
    have hc := congrArg (fun s : Finset (Fin (r - 1)) => sᶜ) h
    simpa only [Finset.compl_empty, compl_compl] using hc
  have hlen : 1 < B.length := by
    have := Finset.card_pos.mpr hcuts
    rw [B.cuts_card] at this
    omega
  let i : Fin B.length := ⟨0, by omega⟩
  let j : Fin B.length := ⟨1, hlen⟩
  let a : Fin (B.size j) := ⟨0, B.positive j⟩
  let b : Fin (B.size i) := ⟨0, B.positive i⟩
  let w := Equiv.swap (B.index i b) (B.index j a)
  intro heq
  have hmem : permutation r F w ∈ B.parabolic F := by
    change _ ∈ (kpRootShape r J).parabolic F
    rw [heq]
    trivial
  have hz := (B.mem_parabolic_iff F _).mp hmem j i a b (show i < j from Nat.zero_lt_one)
  apply one_ne_zero (α := F)
  simpa only [permutation_entry, w, Equiv.swap_apply_left, ite_true] using hz

/-- Quasicuspidality on the whole cover gives the Jacquet vanishing on the
standard Levi with the full root set. -/
theorem isKPStandardCuspidal_fullLevi (hr : 0 < r) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ τ : SmoothRep.{0, u, v} ℂ σ.Extension,
      IsKPQuasicuspidal σ D hn τ.representation →
      IsKPStandardCuspidal σ D hn Finset.univ
        (SmoothRep.restrictSubgroup (kpStandardLevi σ Finset.univ) τ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro τ hτ J hJ
  let M := kpStandardLevi σ Finset.univ
  let U := kpStandardUnipotent σ D hn J
  let A := SmoothRep.restrictSubgroup M τ
  have hmap : (U.subgroupOf M).map M.subtype = U := by
    rw [Subgroup.map_subgroupOf_eq_of_le]
    change U ≤ kpStandardLevi σ Finset.univ
    rw [kpStandardLevi_univ σ hr]
    exact le_top
  have hun : Subsingleton (Jacquet.Coinvariants τ.representation U) :=
    hτ (kpRootShape r J) (kpRootShape_parabolic_ne_top (F := F) hJ)
  have hcoin : Subsingleton (Jacquet.Coinvariants A.representation (U.subgroupOf M)) := by
    let e := Jacquet.coinvariantsMapEquiv τ.representation M.subtype (U.subgroupOf M)
    rw [hmap] at e
    exact e.injective.subsingleton
  change Subsingleton (Jacquet.Localization.Coinvariants A.representation (U.subgroupOf M) 1)
  have he := Submodule.quotEquivOfEq _ _ (Jacquet.Localization.relations_one A.representation
    (U.subgroupOf M))
  exact ⟨fun x y => he.injective (@Subsingleton.elim _ hcoin (he x) (he y))⟩

/-- An irreducible quasicuspidal smooth representation of the whole cover is admissible. -/
theorem isAdmissible_of_isKPQuasicuspidal (hr : 0 < r) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ τ : SmoothRep.{0, u, v} ℂ σ.Extension,
      τ.IsIrreducible → IsKPQuasicuspidal σ D hn τ.representation → τ.IsAdmissible := by
  let _ : TopologicalSpace σ.Extension := D.topology
  intro τ hirr hτ
  let e := kpFullLeviEquiv σ D hr
  apply (isAdmissible_comp_continuousMulEquiv_iff τ.representation e).mp
  exact isAdmissible_of_isKPStandardCuspidal σ D hn Finset.univ
    (SmoothRep.restrictSubgroup (kpStandardLevi σ Finset.univ) τ)
    (by
      change Representation.IsIrreducible (τ.representation.comp e.toMonoidHom)
      exact (isIrreducible_comp_continuousMulEquiv_iff τ.representation e).mpr hirr)
    (isKPStandardCuspidal_fullLevi σ D hn hr τ hτ)

end Langlands.KazhdanPatterson
