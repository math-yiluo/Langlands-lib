import Langlands.BaseChange.Unitary.SimilitudeUnitaryTrace
import Langlands.Representation.Category.FiniteGenerationExhaustion
import Langlands.LinearAlgebra.FiniteRankTranspose

/-! # Compression to a summand containing the fixed vectors -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.BaseChange.Unitary

open HarmonicAnalysis MeasureTheory

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : OpenSubgroup G)

/-- A finitely generated summand containing all vectors fixed by the given level. -/
structure LevelSummand where
  S : Subrepresentation ρ
  contains : fixedVectors ρ K.toSubgroup ≤ S.toSubmodule
  finite : Module.Finite (MonoidAlgebra ℂ G) S.toRepresentation.asModule
  retract : ρ.IntertwiningMap S.toRepresentation
  leftInverse : ∀ x : S.toSubmodule, retract x.val = x

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Finite generation comes from admissibility, and splitting from unitarizability. -/
theorem exists_levelSummand (ha : IsAdmissible ρ) (hu : IsUnitarizable ρ) :
    Nonempty (LevelSummand ρ K) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (ha.2 K)
  let D := SmoothRep.of ρ ha.1
  let t := s.image ρ.asModuleEquiv.symm
  let S : Subrepresentation ρ := SmoothRep.finiteSpanSubrepresentation D t
  have hS : fixedVectors ρ K.toSubgroup ≤ S.toSubmodule := by
    rw [← hs]
    refine Submodule.span_le.mpr fun x hx => ?_
    change ρ.asModuleEquiv.symm x ∈ Submodule.span (MonoidAlgebra ℂ G) (t : Set ρ.asModule)
    exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
  have hcofinal (U : OpenSubgroup G) :
      ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ U := by
    obtain ⟨L, hLU, hL, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ U
    exact ⟨L, hL, hLU⟩
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      (admissibleUnitarySemisimplicity G hcofinal _ ρ ha hu)
  let i : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let j := Representation.IntertwiningMap.equivLinearMapAsModule _ _ i
  have hj : Function.Injective i := Subtype.val_injective
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property j hj
    (LinearMap.id : S.toRepresentation.asModule →ₗ[MonoidAlgebra ℂ G] S.toRepresentation.asModule)
  refine ⟨⟨S, hS, SmoothRep.finiteSpanSubrepresentation_finite D t,
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm r, fun x => ?_⟩⟩
  exact DFunLike.congr_fun hr (S.toRepresentation.asModuleEquiv.symm x)

variable {ρ K} (P : LevelSummand ρ K) {θ : G ≃* G}
  (T : ρ.IntertwiningMap (ρ.comp θ.toMonoidHom))

/-- Compress a twisted intertwiner by inclusion and equivariant retraction. -/
def LevelSummand.compress : P.S.toRepresentation.IntertwiningMap
    (P.S.toRepresentation.comp θ.toMonoidHom) where
  toLinearMap := P.retract.toLinearMap.comp (T.toLinearMap.comp P.S.toSubmodule.subtype)
  isIntertwining' g := by
    ext x
    change (P.retract (T (ρ g x.val))).val = (P.S.toRepresentation (θ g) (P.retract (T x.val))).val
    rw [T.isIntertwining]
    exact congrArg Subtype.val (P.retract.isIntertwining _ _ (θ g) (T x.val))

/-- The resulting finitely generated trace model. -/
def LevelSummand.model (ha : IsAdmissible ρ) (hu : IsUnitarizable ρ) : UnitaryTraceModel θ :=
  let i : P.S.toRepresentation.IntertwiningMap ρ := ⟨P.S.toSubmodule.subtype, fun _ => rfl⟩
  let hi : Function.Injective i := Subtype.val_injective
  ⟨Rep.of P.S.toRepresentation, isAdmissible_of_injective i hi ha, hu.of_injective i hi,
    P.finite, P.compress T⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- The same compressed model works for every test left invariant under the level,
without requiring the twisting automorphism to preserve that level. -/
theorem LevelSummand.distribution_eq (ha : IsAdmissible ρ) (hu : IsUnitarizable ρ)
    {J : Subgroup G} {f : SchwartzBruhat G}
    (hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup J) :
    twistedDistribution μ ρ ha T.toLinearMap f = (P.model T ha hu).distribution μ f := by
  let A : finiteRankEnd V := ⟨(Character.finiteRankIntegratedAction μ ρ ha f).val.comp T.toLinearMap,
    (Character.finiteRankIntegratedAction μ ρ ha f).property.comp_right _⟩
  have hA : A.val.range ≤ P.S.toSubmodule :=
    (LinearMap.range_comp_le_range _ _).trans
      ((Hecke.integratedAction_range_le_fixedVectors μ ρ ha.1 hf).trans P.contains)
  change FiniteRankEnd.trace A = _
  rw [← FiniteRankEnd.trace_restrict A P.S.toSubmodule hA, UnitaryTraceModel.distribution,
    twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  let hs : IsSmooth P.S.toRepresentation := (P.model T ha hu).admissible.1
  change (⟨Hecke.integratedAction μ ρ ha.1 f (T x.val), hA ⟨x.val, rfl⟩⟩ : P.S.toSubmodule) =
    Hecke.integratedAction μ P.S.toRepresentation hs f (P.retract (T x.val))
  rw [← Hecke.integratedAction_intertwiner μ ha.1 hs P.retract f (T x.val)]
  exact (P.leftInverse _).symm

end Langlands.BaseChange.Unitary
