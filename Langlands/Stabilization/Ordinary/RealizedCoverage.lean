import Langlands.Stabilization.Ordinary.RealizedComparison
import Langlands.Stabilization.Ordinary.RealizedRefinements
import Langlands.Stabilization.Ordinary.RealizedFamily
import Langlands.Stabilization.Ordinary.RealizedLevelsExistence
import Langlands.Stabilization.Ordinary.CoverageProof

/-! # Coverage by the ordinary source and auxiliary realizations -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction

namespace Langlands.Stabilization.Ordinary.RealizedComparison

open RealizedLevels
universe w

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F]

section General

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  {Lv : TransferLevels G} {i : G.Index} {A : CentralDatum F (G.component i).G}
  (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)

include hA hK in
/-- The component comparison follows from the central and archimedean
identifications. -/
theorem comparison : Comparison Lv ζ i A :=
  ⟨hA, hK, fitsStatement F G Z ζ Lv, coverage F G Z ζ Lv,
    enlargement F G Z ζ Lv, levels F G Z ζ Lv⟩

/-- Geometric enlargement followed by restriction is spectral enlargement of
the restricted test, as an equality in the larger level space. -/
theorem component_enlargeHeight {L M : A.Level} (h : L.V ⊆ M.V)
    (ha : ∀ w, Sum.inl w ∈ L.V)
    (hl : OutsideFits (coordinates Lv ζ) i L) (hm : OutsideFits (coordinates Lv ζ) i M)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ M.V → Sum.inr p ∉ L.V → (Lv.tests ζ).Good p)
    (f : (model Lv ζ ha).tests.space) :
    component hA hK M (fun w => h (ha w)) (enlargeHeight Lv ζ ha h hg f) =
      (hl.enlarges hm h).enlarge hA.closed (component hA hK L ha f) := by
  apply M.adelic_injective
  rw [Enlarges.adelic_enlarge]
  exact Subtype.ext (adelic_enlargeHeight hA hK L ha h hl hm hg f)

end General

variable {S : Setting F} {d : S.Datum} {R : Realization d}

section Transfer

variable {Z : GlobalCentralTorus S.G} {ζ : Z.Character} (T : TransferSetup R ζ)
  {i : S.G.Index} {A : CentralDatum F (S.G.component i).G}
  (hA : Matches Z ζ i A) (hK : ArchFits (coordinates T.sourceLevels ζ) i A)
  {B : CentralDatum F (T.aux.H.component T.aux.index).G}
  (hB : Matches T.central.torus T.targetCharacter T.aux.index B)
  (hK' : ArchFits (coordinates T.targetLevels T.targetCharacter) T.aux.index B)

/-- Source tensors realized through the geometric space on the component. -/
def sourceLevel (L : A.Level) (ha : ∀ w, Sum.inl w ∈ L.V) :
    T.source.At L.V →ₗ[ℂ] L.space :=
  (component hA hK L ha).comp (source T ha)

/-- Original target tensors realized through the auxiliary height domain. -/
def targetLevel (L : B.Level) (ha : ∀ w, Sum.inl w ∈ L.V) :
    T.target.At L.V →ₗ[ℂ] L.space :=
  (component hB hK' L ha).comp (target T ha)

theorem sourceLevel_eq (L : A.Level) (ha : ∀ w, Sum.inl w ∈ L.V) :
    sourceLevel T hA hK L ha = realize (comparison hA hK).fits hA hK L ha :=
  LinearMap.ext (component_toHeight hA hK L ha)

theorem targetLevel_eq (L : B.Level) (ha : ∀ w, Sum.inl w ∈ L.V) :
    targetLevel T hB hK' L ha = Target.realize T (comparison hB hK').fits hB hK' L ha :=
  LinearMap.ext (component_target T hB hK' L ha)

variable {T} (D : TransferData T) (E : Finset (Place F))
  {I J : Type*} [Fintype I] [Fintype J]

/-- Coverage on the source component alone, with arbitrary extra places. -/
theorem source_covers (f : I → A.D.normOne) :
    ∃ (L : A.Level) (h : D.exceptional ∪ E ⊆ L.V),
      OutsideFits (coordinates T.sourceLevels ζ) i L ∧
      ∀ j, ∃ g : L.space, g ∈ (sourceLevel T hA hK L
        (fun w => h (Finset.mem_union_left _ (D.good.admissible.infinite_mem w)))).range ∧
        A.project (f j) = (L.adelic g).val := by
  let C := comparison hA hK
  have ha := D.good.admissible.infinite_mem
  have hv := C.levels D.exceptional ha D.good.sourceIntegral
    (fun p hp => (D.sourceGood p hp).1) i A hA
  obtain ⟨L, h, ho, hc⟩ := RealizedLevels.covers_finite C.fits hA hK C.coverage
    (E := D.exceptional ∪ E) (fun w => Finset.mem_union_left _ (ha w))
    (fun V he => hv V (Finset.subset_union_left.trans he)) f
  refine ⟨L, h, ho, ?_⟩
  simp only [sourceLevel_eq]
  exact hc

/-- Coverage for the auxiliary central projection alone. -/
theorem target_covers (f : J → B.D.normOne) :
    ∃ (L : B.Level) (h : D.exceptional ∪ E ⊆ L.V),
      OutsideFits (coordinates T.targetLevels T.targetCharacter) T.aux.index L ∧
      ∀ j, ∃ g : L.space, g ∈ (targetLevel T hB hK' L
        (fun w => h (Finset.mem_union_left _ (D.good.admissible.infinite_mem w)))).range ∧
        B.project (f j) = (L.adelic g).val := by
  let C := comparison hB hK'
  have ha := D.good.admissible.infinite_mem
  have hv := C.levels D.exceptional ha D.good.targetIntegral
    (fun p hp => (Target.good_iff T p).mpr (D.targetGood p hp).1) T.aux.index B hB
  obtain ⟨L, h, ho, hc⟩ := Target.covers_finite T C.fits hB hK' C.coverage
    (E := D.exceptional ∪ E) (fun w => Finset.mem_union_left _ (ha w))
    (fun V he => hv V (Finset.subset_union_left.trans he)) f
  refine ⟨L, h, ho, ?_⟩
  simp only [targetLevel_eq]
  exact hc

/-- Both finite families can be realized over one set of places containing
the transfer exceptional set and the prescribed set. -/
theorem common_coverage (f : I → A.D.normOne) (g : J → B.D.normOne) :
    ∃ P : Common.Pair D i A B, E ⊆ P.src.V ∧
      (∀ a, ∃ t, A.project (f a) =
        (P.src.adelic (sourceLevel T hA hK P.src P.arch t)).val) ∧
      (∀ b, ∃ u, B.project (g b) =
        (P.tgt.adelic (targetLevel T hB hK' P.tgt P.targetArch u)).val) := by
  obtain ⟨P, h, hf, hg⟩ :=
    Common.covers_finite D (comparison hA hK) (comparison hB hK') E f g
  refine ⟨P, h, ?_⟩
  simp only [sourceLevel_eq, targetLevel_eq]
  exact ⟨hf, hg⟩

end Transfer

section Discrete

variable {D : DiscreteSystem.{w} S.G} {T : TransferSetup R D.ζ} (P : TransferData T)
  (hK : ∀ i, ArchFits (coordinates T.sourceLevels D.ζ) i (D.component i).A)

include hK in
/-- The realized source maps on the levels of the discrete system. -/
theorem discreteFits (L : D.Level) : (coordinates T.sourceLevels D.ζ).Fits L L.V :=
  fits D (fitsStatement F S.G D.Z D.ζ T.sourceLevels) hK L

/-- A single refinement realizes every projected tuple in a finite family.
At that level the component tuple recovers the same function as the
geometric source realization. -/
theorem discrete_coverage (L : D.Level) (E : Finset (Place F))
    {I : Type*} [Fintype I] (x : I → AdelicDiscrete.Tests D) :
    ∃ M ∈ Discrete.refinements T.sourceLevels L (P.exceptional ∪ E),
      ∀ j, ∃ t : T.source.At M.V, (discreteFits hK M).adelic t = x j ∧
        DiscreteDomain.geometric M ((discreteFits hK M).atLevel t) = (source T M.arch t).val := by
  obtain ⟨M, hm, hu⟩ := Discrete.source_covers_finite P L
    (levels F _ _ _ _) (fitsStatement F _ _ _ _) (coverage F _ _ _ _) hK E x
  refine ⟨M, hm, fun j => ?_⟩
  obtain ⟨t, ht⟩ := hu j
  exact ⟨t, ht, geometric_atLevel M T.sourceLevels (discreteFits hK M) t⟩

end Discrete
end Langlands.Stabilization.Ordinary.RealizedComparison
