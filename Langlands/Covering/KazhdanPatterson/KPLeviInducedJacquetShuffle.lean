import Langlands.Covering.KazhdanPatterson.KPLeviContragredient
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalMinimalFiltration
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Representation.Aubert.General.InducedHomGradedDuality
import Langlands.Representation.Geometric.BlockDivisibility

/-! # Jacquet profiles of an induction detected by cuspidal geometric grades -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open Aubert.General SmoothRep
open CuspidalSupport (ConjugatesLevi blockMap)
open CuspidalSupport.TotalConjugatingCount (blockIndex_apply blockMap_bijective conjugatesLevi_iff)
open Geometric
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The Jacquet quotient of `A` at a minimal representative `w` carrying the
blocks of `I` into those of `J`: the normalized Jacquet module of `A` along the
covered standard Levi of `conjugateRoots I w` has a nonzero map to the conjugate
of `τ` by the lift of `w`. -/
def HasKPConjugateJacquetQuotient {I J K : Finset (Fin (r - 1))}
    (w : KPLeviMinimalReps I J K) (hw : BlocksInto I J w.val) :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J) →
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I) → Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  fun A τ => ∃ g : (kpLeviJacquet.{u, u} σ D hn (conjugateRoots_subset hw)).obj A ⟶
      (conjugationFunctor (kpPermutationLift σ w.val)
        (kpLeviRepresentative_conjugation σ w hw)).obj τ, g ≠ 0

set_option maxHeartbeats 1500000 in
/-- A nonzero map from induction of an admissible representation `A` of a
covered Levi into a cuspidally induced representation with datum `τ`
detects a Jacquet quotient of `A` with the ordered inducing blocks of some
surviving minimal representative. -/
theorem exists_kpLeviJacquet_map_ne_zero_of_induced_map
    (htheory : KPLeviCuspidalTheoryStatement.{u})
    {I J K : Finset (Fin (r - 1))} (hIK : I ⊆ K) (hJK : J ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J), A.IsAdmissible →
      ∀ τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I),
      τ.IsIrreducible → IsKPStandardCuspidal σ D hn I τ →
      ∀ f : (kpLeviInduction.{u, u} σ D hn hJK).obj A ⟶
          (kpLeviInduction.{u, u} σ D hn hIK).obj τ,
        f ≠ 0 →
        ∃ (w : KPLeviMinimalReps I J K) (hw : BlocksInto I J w.val),
          HasKPConjugateJacquetQuotient σ D hn w hw A τ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro A hA τ hτ hc f hf
  have hcofK := compactOpenCofinal_of_isClosed (kpStandardLevi_isClosed σ D hn K)
  have hcofJ := compactOpenCofinal_of_isClosed (kpStandardLevi_isClosed σ D hn J)
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let IJK := kpLeviInduction.{u, u} σ D hn hJK
  let : IJK.PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners IJK
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hJK (geo.2.2.1 J K hJK))
  obtain ⟨eA⟩ := nonempty_kpLeviInduction_contragredientIso σ D hn hJK A hA
  have hτadm := isAdmissible_of_isKPStandardCuspidal σ D hn I τ hτ hc
  obtain ⟨eτ⟩ := nonempty_kpLeviInduction_contragredientIso σ D hn hIK τ hτadm
  have hτdual := isKPStandardCuspidal_contragredient σ D hn htheory I τ hτ hc
  obtain ⟨m, s, w, hsurv, hvan⟩ := kpLeviCuspidalMinimalFiltration σ D hn hIK hJK τ.contragredient hτdual
  obtain ⟨i, d, hd⟩ := exists_gradedHom_of_inducedHom
    (kpLeviFirstAdjunction σ D hn hJK) hcofK eA eτ s hf
  have hwi : BlocksInto I J (w i).val := by
    by_contra hb
    let : Subsingleton (s.smoothGradedObject i) := hvan i hb
    apply hd
    apply hom_ext'
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  obtain ⟨eGrade⟩ := hsurv i hwi
  let B := conjugateRoots I (w i).val
  let hBJ : B ⊆ J := conjugateRoots_subset hwi
  let a := kpPermutationLift σ (w i).val
  let hconj := kpLeviRepresentative_conjugation σ (w i) hwi
  let c := conjugationEquiv a hconj
  let C := (conjugationFunctor a hconj).obj τ
  let Ind := kpLeviInduction.{u, u} σ D hn hBJ
  let Jac := kpLeviJacquet.{u, u} σ D hn hBJ
  have hCadm : C.IsAdmissible := isAdmissible_comp_continuousMulEquiv τ.representation c hτadm
  obtain ⟨eC⟩ := nonempty_kpLeviInduction_contragredientIso σ D hn hBJ C hCadm
  let e := eC ≪≫ Ind.mapIso (contragredientPullbackIso c τ) ≪≫ eGrade.symm
  have hne : e.hom ≫ d ≠ 0 := fun h => hd
    ((cancel_epi e.hom).mp (by simpa only [Limits.comp_zero] using h))
  obtain ⟨g, hg⟩ := exists_ne_zero_of_contragredientHom hcofJ
    (kpLeviInduction_obj_isAdmissible σ D hn hBJ C hCadm) hne
  let : Ind.PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners Ind
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hBJ (geo.2.2.1 B J hBJ))
  let adj := kpLeviFirstAdjunction σ D hn hBJ
  let q : Jac.obj A ⟶ C := (adj.homEquiv A C).symm g
  refine ⟨w i, hwi, Exists.intro q (fun h => hg ?_)⟩
  calc
    g = adj.homEquiv A C q := ((adj.homEquiv A C).apply_symm_apply g).symm
    _ = 0 := by rw [h, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]

/-- For a uniform fine source, a surviving minimal representative transports
the source Levi to itself. Its inverse preserves the order of the fine blocks
inside any one coarse target block. -/
theorem kpUniformConjugateRoots_order {I J : Finset (Fin (r - 1))}
    {d : ℕ} (hI : ∀ i, (kpRootShape r I).size i = d) {w : Equiv.Perm (Fin r)}
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (hb : BlocksInto I J w) :
    conjugateRoots I w = I ∧
      let B := kpRootShape r I
      let C := kpRootShape r J
      let p := blockMap B B w.symm
      Function.Bijective p ∧ ∀ {i j : Fin B.length}, i < j →
        blockIndex C (B.index i ⟨0, B.positive i⟩) =
          blockIndex C (B.index j ⟨0, B.positive j⟩) → p i < p j := by
  have hconj : ConjugatesLevi (F := ℚ) (kpRootShape r I) (kpRootShape r (conjugateRoots I w)) w := by
    apply Subgroup.ext
    intro x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    exact (mem_conjugateRoots_levi_iff hw hb x).symm
  have he : conjugateRoots I w = I :=
    (GeneralLinear.BlockShape.leviRootSubsetEquiv r).symm.injective
      (eq_shape_of_uniform_conjugatesLevi hI hconj).symm
  refine ⟨he, ?_⟩
  rw [he] at hconj
  let B := kpRootShape r I
  let C := kpRootShape r J
  have hback : ConjugatesLevi (F := ℚ) B B w.symm := by
    apply (conjugatesLevi_iff B B w.symm).mpr
    intro a b
    simpa only [Equiv.apply_symm_apply] using
      ((conjugatesLevi_iff B B w).mp hconj (w.symm a) (w.symm b)).symm
  let p := blockMap B B w.symm
  refine ⟨blockMap_bijective hback, ?_⟩
  intro i j hij hcoarse
  exact blockMap_lt_of_same_coarse_block (B := C)
    (show IsMinimalRepresentative C B w.symm from ⟨hw.2, hw.1⟩)
    ⟨p, (blockMap_bijective hback).injective⟩ (blockIndex_apply hback) hij hcoarse

end Langlands.KazhdanPatterson
