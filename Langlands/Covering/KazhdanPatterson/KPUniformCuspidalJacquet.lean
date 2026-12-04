import Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Geometric.BlockDivisibility
import Langlands.Covering.KazhdanPatterson.CoverLeviBlockDivisibility
import Langlands.Representation.Smooth.LengthTwoEndpoints

/-! # Jacquet detection and divisibility for uniform cuspidal data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric
open CuspidalSupport (ConjugatesLevi)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u
attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_linear_conjugatesLevi {I J : Finset (Fin (r - 1))}
    (g : σ.Extension) (hw : KPWeylAssociate σ I J g)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    ∃ w, ConjugatesLevi (F := F) (kpRootShape r I) (kpRootShape r J) w := by
  obtain ⟨w, hw⟩ := hw
  refine ⟨w, ?_⟩
  ext x
  rw [Subgroup.mem_map_equiv]
  obtain ⟨y, rfl⟩ := projection_surjective σ x
  simpa only [mem_kpStandardLevi, map_mul, map_inv, hw, MulAut.conj_symm_apply] using (hg y).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem eq_of_uniform_associated {I J : Finset (Fin (r - 1))} {d : ℕ}
    (hI : ∀ i, (kpRootShape r I).size i = d) {w : Equiv.Perm (Fin r)}
    (hw : ConjugatesLevi (F := F) (kpRootShape r I) (kpRootShape r J) w) : I = J := by
  exact (BlockShape.leviRootSubsetEquiv r).symm.injective (eq_shape_of_uniform_conjugatesLevi hI hw)

/-- In the cuspidal theory of a covered standard Levi, the Jacquet functor for
an inducing datum whose blocks all have size `d` detects every irreducible
subquotient of its normalized induction. Association preserves the block sizes,
so any associated standard Levi has the same root index. -/
theorem kpLeviJacquet_nontrivial_of_uniform_cuspidalInduction_subquotient
    (htheory : KPLeviCuspidalTheoryStatement.{u}) {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    {d : ℕ} (hI : ∀ i, (kpRootShape r I).size i = d) :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpLeviJacquet.{u, u} σ D hn hIK ⊣ kpLeviInduction.{u, u} σ D hn hIK) →
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ X : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), X.IsIrreducible →
      SmoothRep.IsSubquotient X ((kpLeviInduction σ D hn hIK).obj ρ) →
      Nontrivial ((kpLeviJacquet σ D hn hIK).obj X) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro adj ρ hρ hc X hX hsub
  obtain ⟨hembed, -, hassoc, -⟩ := htheory F r n σ D hn K
  obtain ⟨J, hJK, τ, hτ, hcτ, hemm⟩ := hembed X hX
  obtain ⟨g, -, hw, hconj, -⟩ := hassoc I J hIK hJK ρ τ X hρ hc hτ hcτ hX hsub
    hemm.isSubquotient
  obtain ⟨w, hw⟩ := exists_linear_conjugatesLevi σ g hw hconj
  have hIJ : I = J := eq_of_uniform_associated hI hw
  subst J
  obtain ⟨j, hj⟩ := hemm
  let Ind := kpLeviInduction.{u, u} σ D hn hIK
  let Jac := kpLeviJacquet.{u, u} σ D hn hIK
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 I K hIK)
  let : Ind.PreservesZeroMorphisms :=
    Aubert.General.RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners Ind hInd
  let : Nontrivial X := repLength_pos_iff.mp (by rw [repLength_eq_one_iff.mpr hX]; norm_num)
  by_contra hnt
  let : Subsingleton (Jac.obj X) := not_nontrivial_iff_subsingleton.mp hnt
  let q := (adj.homEquiv X τ).symm j
  have hq : q = 0 := (SmoothRep.isZero_iff_subsingleton_carrier _).mpr inferInstance |>.eq_of_src _ _
  have h := (adj.homEquiv X τ).apply_symm_apply j
  change (adj.homEquiv X τ) q = j at h
  rw [hq, Adjunction.homEquiv_unit] at h
  have hj0 : j = 0 := by simpa only [Functor.map_zero, comp_zero] using h.symm
  exact LinearMap.ne_zero_of_injective hj (congrArg (fun f => (SmoothRep.hom f).toLinearMap) hj0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem dvd_blockSize_of_coveredLevi_associated_refinement
    {I J' J : Finset (Fin (r - 1))} (hJ : J' ⊆ J) {d : ℕ}
    (hd : ∀ i, d ∣ (kpRootShape r I).size i) (g : σ.Extension)
    (hw : KPWeylAssociate σ I J' g)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (j : Fin (kpRootShape r J).length) : d ∣ (kpRootShape r J).size j := by
  let B := kpRootShape r I
  let C := kpRootShape r J
  obtain ⟨w, hw⟩ := exists_linear_conjugatesLevi σ g hw hg
  have hle : (B.leviSubgroup F).map (MulAut.conj (permutation r F w)).toMonoidHom ≤
      C.leviSubgroup F := by
    rw [show (B.leviSubgroup F).map (MulAut.conj (permutation r F w)).toMonoidHom =
      (kpRootShape r J').leviSubgroup F from hw]
    exact leviSubgroup_kpRootShape_mono hJ
  suffices hinto : ∀ a b, Geometric.blockIndex B a = Geometric.blockIndex B b →
      Geometric.blockIndex C (w a) = Geometric.blockIndex C (w b) by
    rw [Geometric.size_eq_sum_of_permuted_blocks B C w hinto j]
    exact Finset.dvd_sum fun i _ => by split_ifs; exacts [hd i, dvd_zero d]
  intro a b hab
  by_cases he : a = b
  · simp [he]
  have ht := (kpTransvection_mem_leviSubgroup_iff (F := F) B a b he).mpr hab
  have hin := hle (show permutation r F w * kpTransvection a b he * (permutation r F w)⁻¹ ∈
      (B.leviSubgroup F).map (MulAut.conj (permutation r F w)).toMonoidHom from ⟨_, ht, rfl⟩)
  have hm := permutation_inv_mul_kpTransvection_mul (F := F) w⁻¹ a b he
  have heq : permutation r F w * kpTransvection a b he * (permutation r F w)⁻¹ =
      kpTransvection (w a) (w b) (w.injective.ne he) := by
    simpa only [GeneralLinear.permutation_inv, inv_inv] using hm
  rw [heq, kpTransvection_mem_leviSubgroup_iff] at hin
  exact hin

/-- The cuspidal geometric filtration vanishes at a target Levi with a block
size indivisible by a common divisor of the source block sizes. -/
theorem kpLeviJacquet_induction_subsingleton_of_not_dvd
    (hgeom : KPLeviCuspidalGeometricLemmaStatement.{u})
    {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hJK : J ⊆ K) {d : ℕ}
    (hd : ∀ i, d ∣ (kpRootShape r I).size i)
    (hJ : ∃ j, ¬ d ∣ (kpRootShape r J).size j) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), IsKPStandardCuspidal σ D hn I ρ →
      Subsingleton ((kpLeviJacquet.{u, u} σ D hn hJK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ hc
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨m, s, full, g, hfull, hrest, -, -⟩ := hgeom F r n σ D hn I J K hIK hJK ρ hc
  have hs (i : Fin m) : Subsingleton (s.smoothGradedObject i) := by
    by_cases hi : i ∈ full
    · obtain ⟨-, hw, hg, -⟩ := hfull i hi
      exact (hj (dvd_blockSize_of_coveredLevi_associated_refinement σ subset_rfl hd _ hw hg j)).elim
    · rcases hrest i hi with hz | ⟨J', hJ', -, -, hw, hg, -⟩
      · exact hz
      · exact (hj (dvd_blockSize_of_coveredLevi_associated_refinement σ hJ'.subset hd _ hw hg j)).elim
  apply (repLength_eq_zero_iff (k := ℂ) (ρ := ((kpLeviJacquet.{u, u} σ D hn hJK).obj
    ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).obj.ρ)).mp
  rw [repLength_eq_sum_of_filtration s]
  exact Finset.sum_eq_zero fun i _ => repLength_eq_zero_iff.mpr (hs i)

end Langlands.KazhdanPatterson
