import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPLeviParabolicTopology
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Filtration.HomBounds
import Langlands.Representation.Schur.TwistedHom
import Langlands.Representation.Schur.RationalPoints

/-! # Intertwiners between inductions of cuspidal representations of covered standard Levis

For a cover `G̃` of `GL_r(F)` with an open local splitting, covered standard Levis
`M̃_I ⊆ M̃_K` and irreducible cuspidal representations `ρ, ρ'` of `M̃_I`, this module proves:

* Frobenius reciprocity `Hom(Y, i^K_I ρ) ≃ Hom(r^K_I Y, ρ)` as a linear equivalence;
* Schur's lemma for smooth irreducible representations of `M̃_I`: intertwiners between two of
  them form a space of length at most one;
* if `Hom(i^K_I ρ', i^K_I ρ) ≠ 0`, then some `g ∈ M̃_K` normalizing `M̃_I` carries `ρ'` to `ρ`;
* if every `g ∈ M̃_K` normalizing `M̃_I` with `ᵍρ ≅ ρ` lies in `M̃_I`, then every endomorphism of
  `i^K_I ρ` is scalar.

The last two use the geometric lemma `kpLeviCuspidalGeometricLemma` with `J = I`: the graded
pieces of `r^K_I i^K_I ρ'` are the conjugates `ᵍʲρ'` for the full pieces and are zero
otherwise, because a proper subset of `I` has fewer elements than `I`.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u uY uV

section Transport

variable {H G : Type*} [Group H] [Group G] {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Intertwiners into a pulled-back representation are the intertwiners out of the inverse
pullback, with the same underlying linear maps. -/
def intertwiningMapCompSymmEquiv (e : H ≃* G) (ρ : Representation ℂ H V)
    (τ : Representation ℂ G W) :
    ρ.IntertwiningMap (τ.comp e.toMonoidHom) ≃ₗ[ℂ]
      Representation.IntertwiningMap (ρ.comp e.symm.toMonoidHom) τ where
  toFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' := fun g => by
        have h := f.isIntertwining' (e.symm g)
        simpa using h }
  invFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' := fun x => by
        have h := f.isIntertwining' (e x)
        simpa using h }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Transport

section Schur

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn in
/-- Schur's lemma on a covered standard Levi: the intertwiners from one smooth irreducible
representation of `M̃_I` to another form a space of length at most one. -/
theorem kpLevi_length_hom_le_one (I : Finset (Fin (r - 1)))
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (B : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uY} ℂ (kpStandardLevi σ I))
    (hA : letI : TopologicalSpace σ.Extension := D.topology
      A.IsIrreducible)
    (hB : letI : TopologicalSpace σ.Extension := D.topology
      B.IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    HomSpace.length A.representation B.representation ≤ 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology (kpStandardLevi σ I) :=
    TopologicalSpace.Subtype.secondCountableTopology (kpStandardLevi σ I : Set σ.Extension)
  have : A.representation.IsIrreducible := hA
  have : B.representation.IsIrreducible := hB
  exact Schur.length_hom_le_one_of_scalar A.representation B.representation
    (fun f => (Schur.separableSmooth_scalarEndomorphism A.representation A.isSmooth hA f).exists)

/-- Intertwiners out of a zero representation form a space of length zero. -/
theorem length_hom_eq_zero_of_subsingleton {k : Type*} [Field k] {H : Type*} [Monoid H]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k H V) (τ : Representation k H W) [Subsingleton V] :
    HomSpace.length ρ τ = 0 := by
  apply Module.length_eq_zero_iff.mpr
  constructor
  intro f g
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  rw [Subsingleton.elim v 0, map_zero, map_zero]

end Schur

section Frobenius

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Frobenius reciprocity between covered standard Levis `M̃_I ⊆ M̃_K`:
`Hom_{M̃_K}(Y, i^K_I ρ) ≃ Hom_{M̃_I}(r^K_I Y, ρ)`. -/
def kpLeviInductionHomEquiv {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (Y : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uY} ℂ (kpStandardLevi σ K))
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Y.representation.IntertwiningMap
        ((kpLeviInduction.{u, uV} σ D hn hIK).obj ρ).representation ≃ₗ[ℂ]
      ((kpLeviJacquet.{u, uY} σ D hn hIK).obj Y).representation.IntertwiningMap
        ρ.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  have hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ K))
  have h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  have hδ := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU
    (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn I K)
  let e := Aubert.General.subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  exact (Aubert.General.FirstAdjointness.equiv h hU hδ Y
    ((SmoothRep.pullbackFunctor e).obj ρ)).trans
    (intertwiningMapCompSymmEquiv e.toMulEquiv
      ((Aubert.General.jacquetFunctor h hU).obj Y).representation ρ.representation)

end Frobenius

section Intertwiners

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- For irreducible cuspidal `ρ'` and irreducible `ρ` on `M̃_I`, every graded piece of the
geometric-lemma filtration of `r^K_I i^K_I ρ'` has intertwiners to `ρ` of length at most one,
and of length zero unless it is a full piece whose conjugate of `ρ'` is isomorphic to `ρ`. -/
theorem exists_kpLeviInduction_jacquet_filtration {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (ρ ρ' : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hρ' : letI : TopologicalSpace σ.Extension := D.topology
      ρ'.IsIrreducible)
    (hc' : IsKPStandardCuspidal σ D hn I ρ') :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (s : ObjectRepFiltration
        ((kpLeviJacquet.{u, u} σ D hn hIK).obj
          ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ')).obj m)
      (full : Finset (Fin m)) (g : Fin m → σ.Extension),
      (∀ j, HomSpace.length (s.gradedRepresentation j).ρ ρ.representation ≤ 1) ∧
      (∀ j, HomSpace.length (s.gradedRepresentation j).ρ ρ.representation ≠ 0 →
        j ∈ full ∧ g j ∈ kpStandardLevi σ K ∧
          ∃ hg : ∀ x : σ.Extension,
              x ∈ kpStandardLevi σ I ↔ (g j)⁻¹ * x * g j ∈ kpStandardLevi σ I,
            Nonempty ((conjugationFunctor (g j) hg).obj ρ' ≅ ρ)) ∧
      (∀ j ∈ full, ∀ j' ∈ full, (g j)⁻¹ * g j' ∈ kpStandardLevi σ I → j = j') := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨m, s, full, g, hfull, hnon, hdist, -⟩ :=
    kpLeviCuspidalGeometricLemma F r n σ D hn I I K hIK hIK ρ' hc'
  refine ⟨m, s, full, g, fun j => ?_, fun j hj => ?_, hdist⟩
  · by_cases hjf : j ∈ full
    · obtain ⟨-, -, hg, ⟨φ⟩⟩ := hfull j hjf
      change HomSpace.length (s.smoothGradedObject j).representation ρ.representation ≤ 1
      rw [HomSpace.length_congr_left ρ.representation (SmoothRep.equivOfIso φ)]
      exact kpLevi_length_hom_le_one σ D hn I _ ρ
        ((isIrreducible_conjugationFunctor_obj_iff _ hg ρ').mpr hρ') hρ
    · rcases hnon j hjf with hs | ⟨J', hJ', hcard, -⟩
      · have : Subsingleton ↑(s.gradedRepresentation j) := hs
        rw [length_hom_eq_zero_of_subsingleton]
        exact zero_le_one
      · exact absurd hcard (Finset.card_lt_card hJ').ne
  · by_cases hjf : j ∈ full
    · obtain ⟨hgK, -, hg, ⟨φ⟩⟩ := hfull j hjf
      refine ⟨hjf, hgK, hg, ?_⟩
      by_contra hne
      apply hj
      change HomSpace.length (s.smoothGradedObject j).representation ρ.representation = 0
      rw [HomSpace.length_congr_left ρ.representation (SmoothRep.equivOfIso φ)]
      have : ((conjugationFunctor (g j) hg).obj ρ').representation.IsIrreducible :=
        (isIrreducible_conjugationFunctor_obj_iff _ hg ρ').mpr hρ'
      have : ρ.representation.IsIrreducible := hρ
      exact Schur.length_hom_eq_zero_of_not_equiv _ _
        (fun ⟨e⟩ => hne ⟨SmoothRep.mkIso e⟩)
    · exfalso
      apply hj
      rcases hnon j hjf with hs | ⟨J', hJ', hcard, -⟩
      · have : Subsingleton ↑(s.gradedRepresentation j) := hs
        exact length_hom_eq_zero_of_subsingleton _ _
      · exact absurd hcard (Finset.card_lt_card hJ').ne

/-- A nonzero intertwiner `i^K_I ρ' → i^K_I ρ` between inductions of irreducible
representations of `M̃_I`, with `ρ'` cuspidal, forces an element `g ∈ M̃_K` normalizing
`M̃_I` with `ᵍρ' ≅ ρ`. -/
theorem exists_conjugate_iso_of_kpLeviInduction_hom_ne_zero {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K)
    (ρ ρ' : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hρ' : letI : TopologicalSpace σ.Extension := D.topology
      ρ'.IsIrreducible)
    (hc' : IsKPStandardCuspidal σ D hn I ρ')
    (f : letI : TopologicalSpace σ.Extension := D.topology
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ').representation.IntertwiningMap
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation)
    (hf : f ≠ 0) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ g ∈ kpStandardLevi σ K, ∃ hg : ∀ x : σ.Extension,
        x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
      Nonempty ((conjugationFunctor g hg).obj ρ' ≅ ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨m, s, full, g, -, hpos, -⟩ :=
    exists_kpLeviInduction_jacquet_filtration σ D hn hIK ρ ρ' hρ hρ' hc'
  let φ := kpLeviInductionHomEquiv σ D hn hIK _ ρ f
  have hφ : φ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).mpr hf
  by_contra hcon
  have hzero : ∀ j, HomSpace.length (s.gradedRepresentation j).ρ ρ.representation = 0 := by
    intro j
    by_contra hj
    obtain ⟨-, hgK, hg, hiso⟩ := hpos j hj
    exact hcon ⟨g j, hgK, hg, hiso⟩
  have hle := HomSpace.length_le_sum s ρ.representation
  simp only [hzero, Finset.sum_const_zero, nonpos_iff_eq_zero] at hle
  have : Subsingleton (((kpLeviJacquet.{u, u} σ D hn hIK).obj
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ')).representation.IntertwiningMap
        ρ.representation) := Module.length_eq_zero_iff.mp hle
  exact hφ (Subsingleton.elim _ _)

/-- If every element of `M̃_K` normalizing `M̃_I` and fixing the class of the irreducible
cuspidal `ρ` lies in `M̃_I`, then every endomorphism of `i^K_I ρ` is scalar. -/
theorem kpLeviInduction_endomorphism_eq_smul_id {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (ρ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hρ : letI : TopologicalSpace σ.Extension := D.topology
      ρ.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I ρ)
    (hnorm : letI : TopologicalSpace σ.Extension := D.topology
      ∀ g ∈ kpStandardLevi σ K, ∀ hg : ∀ x : σ.Extension,
        x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
        Nonempty ((conjugationFunctor g hg).obj ρ ≅ ρ) → g ∈ kpStandardLevi σ I)
    (f : letI : TopologicalSpace σ.Extension := D.topology
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation.IntertwiningMap
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation) :
    ∃ c : ℂ, f = c • Representation.IntertwiningMap.id _ := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨m, s, full, g, hle1, hpos, hdist⟩ :=
    exists_kpLeviInduction_jacquet_filtration σ D hn hIK ρ ρ hρ hρ hc
  let S := full.filter fun j => g j ∈ kpStandardLevi σ I
  have hS : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j hj j' hj' => ?_
    simp only [S, Finset.mem_filter] at hj hj'
    exact hdist j hj.1 j' hj'.1 ((kpStandardLevi σ I).mul_mem
      ((kpStandardLevi σ I).inv_mem hj.2) hj'.2)
  have hout : ∀ j, j ∉ S →
      HomSpace.length (s.gradedRepresentation j).ρ ρ.representation = 0 := by
    intro j hj
    by_contra hne
    obtain ⟨hjf, hgK, hg, hiso⟩ := hpos j hne
    exact hj (Finset.mem_filter.mpr ⟨hjf, hnorm (g j) hgK hg hiso⟩)
  have hlen : HomSpace.length
      ((kpLeviJacquet.{u, u} σ D hn hIK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).representation ρ.representation ≤ 1 := by
    by_cases hm : Nonempty (Fin m)
    swap
    · have hle := HomSpace.length_le_sum s ρ.representation
      rw [not_nonempty_iff] at hm
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hle
      exact hle.trans zero_le_one
    obtain ⟨j₀, hj₀⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
    refine (HomSpace.length_le_of_single_piece s ρ.representation j₀ fun j hj => ?_).trans
      (hle1 j₀)
    exact hout j fun hjS => hj (Finset.mem_singleton.mp (hj₀ hjS))
  have hend : HomSpace.length ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation ≤ 1 := by
    rw [HomSpace.length, (kpLeviInductionHomEquiv σ D hn hIK _ ρ).length_eq]
    exact hlen
  by_cases hid : Representation.IntertwiningMap.id
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).representation = 0
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v = 0 := congrArg (fun t => t.toLinearMap v) hid
    simp [hv]
  · exact HomSpace.exists_smul_eq_of_length_le_one _ _ hend _ f hid

end Intertwiners

end Langlands.KazhdanPatterson
