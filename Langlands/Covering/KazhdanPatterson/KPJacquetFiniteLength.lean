import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalAssociates
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof

/-! # Finite length of induced representations and Jacquet modules of covered Levis

For the covers of `GL_r`: normalized induction `i^K_I` between covered standard Levis takes
irreducible representations to representations of finite length, and the normalized Jacquet
module of an irreducible representation along a covered standard Levi, or along the parabolic of
a block shape, has finite length (Bernstein–Zelevinsky 2.8 and its consequences). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor conjugationEquiv)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction between covered standard Levis takes irreducible representations to
representations of finite length. -/
theorem kpLeviInduction_hasFiniteLength_of_isIrreducible {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) :
    letI := D.topology
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), ρ.IsIrreducible →
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  intro ρ hρ
  obtain ⟨I', hI'I, ρ', hρ', hcusp, j, hj⟩ := (kpLeviCuspidalTheory F r n σ D hn I).1 ρ hρ
  have hfin := (kpLeviCuspidalTheory F r n σ D hn K).2.1 I' (hI'I.trans hIK) ρ' hρ' hcusp
  obtain ⟨e⟩ := (kpLeviParabolicStages F r n σ D hn).2 I' I K hI'I hIK
  let Ind := kpLeviInduction.{u, u} σ D hn hIK
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 I K hIK)
  have hfin' : (Ind.obj ((kpLeviInduction.{u, u} σ D hn hI'I).obj ρ')).HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_iso (e.app ρ').symm hfin
  exact Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (Ind.map j)
    (ExactSmoothTransport.map_injective Ind hInd j hj) hfin'

/-- The normalized Jacquet module `r^K_J (i^K_I ρ)` of a representation induced from an
irreducible cuspidal representation has finite length. -/
theorem kpLeviJacquet_kpLeviInduction_hasFiniteLength {I J K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) (hJK : J ⊆ K) :
    letI := D.topology
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), ρ.IsIrreducible →
      IsKPStandardCuspidal σ D hn I ρ →
      ((kpLeviJacquet.{u, u} σ D hn hJK).obj
        ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ hirr hρ
  obtain ⟨m, s, full, g, hfull, hnon, -, -⟩ :=
    kpLeviCuspidalGeometricLemma F r n σ D hn I J K hIK hJK ρ hρ
  have hgr : ∀ j, repLength (s.gradedRepresentation j).ρ ≠ ⊤ := by
    intro j
    by_cases hj : j ∈ full
    · obtain ⟨-, -, hg, ⟨e⟩⟩ := hfull j hj
      exact ne_top_of_le_ne_top ENat.one_ne_top
        (Aubert.General.RationalPointFamily.repLength_le_one_of_iso_conjugation (g j) hg hirr e)
    · rcases hnon j hj with hsub | ⟨J', hJ', -, -, -, hg, ⟨e⟩⟩
      · have h0 : repLength (s.gradedRepresentation j).ρ = 0 := repLength_eq_zero_iff.mpr hsub
        rw [h0]
        exact ENat.zero_ne_top
      · have hci : ((conjugationFunctor (g j) hg).obj ρ).IsIrreducible :=
          (Langlands.isIrreducible_comp_continuousMulEquiv_iff ρ.representation
            (conjugationEquiv (g j) hg)).mpr hirr
        have hf := kpLeviInduction_hasFiniteLength_of_isIrreducible σ D hn hJ'.subset _ hci
        exact Module.length_ne_top_iff.mpr (SmoothRep.hasFiniteLength_of_iso e.symm hf)
  apply Module.length_ne_top_iff.mp
  change repLength _ ≠ ⊤
  rw [repLength_eq_sum_of_filtration s]
  exact ENat.sum_ne_top.mpr fun j _ => hgr j

/-- The normalized Jacquet module `r^K_J τ` of an irreducible representation `τ` of a covered
standard Levi has finite length. -/
theorem kpLeviJacquet_hasFiniteLength_of_isIrreducible {J K : Finset (Fin (r - 1))}
    (hJK : J ⊆ K) :
    letI := D.topology
    ∀ τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), τ.IsIrreducible →
      ((kpLeviJacquet.{u, u} σ D hn hJK).obj τ).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  intro τ hτ
  obtain ⟨I, hIK, ρ, hρ, hcusp, j, hj⟩ := (kpLeviCuspidalTheory F r n σ D hn K).1 τ hτ
  let Jac := kpLeviJacquet.{u, u} σ D hn hJK
  have hJac := kpLeviJacquet_mapsShortExactIntertwiners σ D hn hJK
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 J K hJK)
  exact Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (Jac.map j)
    (ExactSmoothTransport.map_injective Jac hJac j hj)
    (kpLeviJacquet_kpLeviInduction_hasFiniteLength σ D hn hIK hJK ρ hρ hcusp)

set_option maxHeartbeats 1000000 in
/-- The normalized Jacquet module along a block shape of an irreducible genuine representation
of the cover has finite length. -/
theorem kpNormalizedJacquet_hasFiniteLength_of_isIrreducible
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (S : BlockShape r)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε) :
    letI := D.topology
    π.obj.IsIrreducible → ((kpNormalizedJacquet σ D hn ε S).obj π).obj.HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  intro hπ
  let I := BlockShape.leviRootSubsetEquiv r S
  have hI : kpRootShape r I = S := kpRootShape_leviRootSubsetEquiv r S
  have hirr : (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj).IsIrreducible :=
    (Langlands.isIrreducible_comp_continuousMulEquiv_iff π.obj.representation
      (kpWholeLeviEquiv σ D)).mpr hπ
  have hf := SmoothRep.hasFiniteLength_of_iso (kpNormalizedJacquetShapeIso σ D hn ε I hI π).symm
    (kpLeviJacquet_hasFiniteLength_of_isIrreducible σ D hn (Finset.subset_univ I) _ hirr)
  exact (FiniteLengthAssembly.finiteLength_comp_surjective_iff _
    (kpShapeLeviEquiv σ D I hI).toMonoidHom (kpShapeLeviEquiv σ D I hI).surjective).mpr hf

end Langlands.KazhdanPatterson
