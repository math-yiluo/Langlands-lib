import Langlands.Covering.KazhdanPatterson.KPAdjacentBlockReducibility

/-!
# A coinvariant scalar on a proper subrepresentation of an adjacent relative induction

Let `Y` be an irreducible cuspidal representation of the uniform covered Levi `M̃_I` of
`GL_{md}`, not isomorphic to its transposed word, and suppose that the relative induction
`i^J_I Y` to the covered Levi of an adjacent merge is reducible. If an element `z` of `M̃_I` acts
on `Y` by a scalar, then some nonzero invariant subspace of `i^J_I Y` has
`Ũ_I ∩ M̃_J`-coinvariants on which `z` acts by a single scalar: by the relative Jacquet
calculation, the relative Jacquet module of any proper nonzero invariant subspace is isomorphic
to `Y`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

variable {k : ℕ} (hk : k + 1 < m)

local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk)
local notation "hIJ" => kpUniform_roots_subset_adjacentMerge hd hk

set_option maxHeartbeats 8000000 in
/-- If the relative induction of an irreducible cuspidal `Y` to an adjacent merge is reducible
and `Y` is not isomorphic to its transposed word, then an element `z` acting on `Y` by a scalar
acts, through any `z'` of `M̃_J` with the same underlying element, by a single scalar on the
`Ũ_I ∩ M̃_J`-coinvariants of some nonzero invariant subspace of the relative induction. -/
theorem kpAdjacentInduction_exists_coinvariant_scalar
    (Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hY : letI := D.topology; Y.IsIrreducible) (hCus : IsKPStandardCuspidal σ D hn I Y)
    (hne : letI := D.topology; letI := D.isTopologicalGroup;
      IsEmpty (Representation.Equiv Y.representation
        (kpAdjacentSwappedWord hd σ D k hk Y).representation))
    (hred : letI := D.topology; ¬ ((kpLeviInduction σ D hn hIJ).obj Y).IsIrreducible)
    (z : kpStandardLevi σ I) (a : ℂ)
    (hz : letI := D.topology; ∀ v, Y.representation z v = a • v)
    (z' : kpStandardLevi σ J) (hz' : (z' : σ.Extension) = z) :
    letI := D.topology
    ∃ V : Subrepresentation ((kpLeviInduction σ D hn hIJ).obj Y).representation, V ≠ ⊥ ∧
      ∃ c : ℂ, ∀ w : V.toSubmodule,
        V.toRepresentation z' w - c • w ∈
          Jacquet.Localization.relations V.toRepresentation
            ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)) 1 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear (m * d) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (m * d)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ J) :=
    (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  let Mi := (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J)
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIJ)
  have hzJ : ((e.symm z : Mi) : kpStandardLevi σ J) = z' := Subtype.ext
    ((subgroupOfContinuousEquiv_symm_apply (kpStandardLevi_mono σ hIJ) z).trans hz'.symm)
  let P := (kpLeviInduction σ D hn hIJ).obj Y
  -- nontriviality of the relative induction
  have hYnt : Nontrivial Y := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hY
  have hPnt : Nontrivial P := by
    have hR : Nontrivial ((kpLeviJacquet σ D hn hIJ).obj P) :=
      @Function.Surjective.nontrivial _ _ hYnt _
        (kpLeviFirstAdjunction_counit_surjective σ D hn hIJ Y)
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := ExactFunctorIrreducibility.obj_subsingleton (kpLeviJacquet σ D hn hIJ)
      (kpLeviJacquet_isExact σ D hn hIJ) P
    exact (not_nontrivial_iff_subsingleton.mpr this) hR
  -- a proper nonzero invariant subspace
  obtain ⟨S, hS0, hS1⟩ := exists_proper_subrepresentation_of_not_isIrreducible (A := P) hred
  -- its relative Jacquet module is `Y`, so `z` acts on it by `a`
  obtain ⟨-, -, ⟨eS⟩, -⟩ := kpAdjacentRelativeJacquet_of_proper_subrepresentation hd σ D hn k hk
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages Y hY hCus hne S hS0 hS1
  have hzR : ∀ x : (kpLeviJacquet σ D hn hIJ).obj (P.subrepresentation S),
      ((kpLeviJacquet σ D hn hIJ).obj (P.subrepresentation S)).representation z x = a • x :=
    CentralEigenspaceSplitting.apply_eq_smul_of_equiv eS z a hz
  -- translate to the coinvariant relations
  let U := (kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)
  have hdec := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  have hzN : ∀ x, ((normalizedJacquetFunctor U Mi
      ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
      hdec.levi_le_normalizer).obj (P.subrepresentation S)).representation (e.symm z) x =
      a • x := fun x => hzR x
  obtain ⟨c, hc⟩ := normalizedJacquetFunctor_subrepresentation_exists_sub_smul_mem_relations U Mi
    ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
    hdec.levi_le_normalizer P S (e.symm z) z' hzJ a hzN
  exact ⟨S, hS0, c, hc⟩

end Langlands.KazhdanPatterson
