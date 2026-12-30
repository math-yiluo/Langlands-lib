import Langlands.Stabilization.Ordinary.Spectral.HeightSeparation
import Langlands.Stabilization.Ordinary.Spectral.LevelDensity

/-! Product expansion of the ordinary density for two-sided compact-finite outer tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj Classical InnerProductSpace CompactlySupported

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open CentralDatum.Level
open private orbit includeTest include_apply intertwine from Langlands.Stabilization.Ordinary.Spectral.KernelRank
attribute [local instance] Measures.haar secondCountableDomain

/-- Integration against a left compact-finite test produces compact-finite vectors. -/
theorem finite_integrated {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (K : Subgroup G) (f : C_c(G, ℂ)) (dg : Measure G) [dg.IsHaarMeasure] (π : UnitaryClass G)
    (hf : IsFiniteVector (left K) (f : G → ℂ)) (x : π.model.P.space) :
    IsFiniteVector (linearRepresentation ((UnitaryOrbit.action π.model).comp K.subtype))
      (π.integratedLinear dg f x) := by
  let U := orbit K f
  let : FiniteDimensional ℂ U.toSubmodule := hf
  let T := (ContinuousLinearMap.apply ℂ (↥π.model.P.space) x).toLinearMap.comp
    ((π.integratedLinear dg).comp (includeTest K f))
  let b : U.toSubmodule := ⟨f,self_mem_orbitSpan _ _⟩
  have hb : includeTest K f b = f := CompactlySupportedContinuousMap.ext (include_apply K f b)
  unfold IsFiniteVector orbitSpan
  apply Submodule.finiteDimensional_of_le (S₂ := T.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  refine ⟨U.toRepresentation k b,?_⟩
  exact (intertwine K f dg π x k b).trans (by rw [hb]; rfl)

private theorem trace_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T S : H →L[ℂ] H) [FiniteDimensional ℂ T.range] :
    let e := stdOrthonormalBasis ℂ T.range
    operatorTrace (T * S * T.adjoint) = ∑ j, ⟪T.adjoint (e j).val,S (T.adjoint (e j).val)⟫_ℂ := by
  intro e
  let B := T.rangeRestrict.comp (S.comp T.adjoint)
  have he : T * S * T.adjoint = T.range.subtypeL.comp B := by ext; rfl
  rw [he, (operatorTrace_finite_compression T.range.subtypeL B).2, operatorTrace_eq_sum_diagonal e]
  exact Finset.sum_congr rfl fun j _ => (T.adjoint_inner_left _ _).symm

namespace Factors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}

/-- Each factor already controls left translates of its involution. Here the
original test also has a finite-dimensional span of left translates. -/
def BiFinite (i : Index Q) : Prop :=
  ∀ v, IsFiniteVector (left (Q v).H)
    ((Q v).kernel (i v) : PlaceGroupPoints F G v.val → ℂ)

variable [LocallyOfFiniteType G.X.hom] {m : L.Measures} (R : Realization m Q)
    (π : L.Unitary.{0}) (i : Index Q)

local notation "K" => subgroup (L := L) Q
local notation "ρ" => UnitaryOrbit.action π.val.model

theorem Realization.finite_adjoint (hi : BiFinite i) (x : π.val.model.P.space) :
    IsFiniteVector (linearRepresentation ((ρ).comp (K).subtype))
      ((π.val.integratedLinear m.dg (R.level i).kernel).adjoint x) := by
  have := R.invariant
  rw [← UnitaryOrbit.integrated_involution]
  apply finite_integrated
  change IsFiniteVector (left K) (LevelKernel.middle R.level i : L.Domain → ℂ)
  rw [show (LevelKernel.middle R.level i : L.Domain → ℂ) =
    fun g => ∏ v, (Q v).kernel (i v) (g.val v) from funext (R.middle_apply i)]
  exact finite_product _ K (fun v => (Q v).H)
    (fun v => ((Q v).kernel (i v) : PlaceGroupPoints F G v.val → ℂ)) (fun k => k.property) hi

/-- A diagonal expression that retains compact finiteness of every vector. -/
theorem Realization.finite_diagonal (hi : BiFinite i) :
    ∃ (n : ℕ) (b : Fin n → π.val.model.P.space),
      (∀ j, IsFiniteVector (linearRepresentation ((ρ).comp (K).subtype)) (b j)) ∧
      ∀ g, (R.level i).density π g = ∑ j, ⟪b j,ρ g (b j)⟫_ℂ := by
  let T := π.val.integratedLinear m.dg (R.level i).kernel
  let : FiniteDimensional ℂ T.range := (R.level i).finite π
  let e := stdOrthonormalBasis ℂ T.range
  refine ⟨_,fun j => T.adjoint (e j).val,fun j => R.finite_adjoint π i hi (e j).val,fun g => ?_⟩
  exact trace_adjoint T (ρ g)

/-- The length is uniform over the full family of height representatives, with
no tensor decomposition assumed for the representation. -/
theorem Realization.density_expansion (hi : BiFinite i) (hG : IsConnectedReductive G)
    (hV : ∀ v, Sum.inl v ∈ L.V) {X : Type*} (s : X → L.Domain) :
    ∃ (n : ℕ) (w : X → Fin n → ℂ) (c : X → Fin n → ∀ v, C(LocalHeightProduct.localKernel L v, ℂ)),
      ∀ x y, (R.level i).density π (s x * (LocalHeightProduct.coordinates L y).val) =
        ∑ t, w x t * ∏ v, c x t v (y v) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp (subgroup_compact m Q)
  obtain ⟨D⟩ := LocalHeightProduct.separated L Q s hG hV
  obtain ⟨n,b,hb,he⟩ := R.finite_diagonal π i hi
  have hc (u : π.val.model.P.space) : Continuous fun g => ρ g u :=
    continuous_induced_rng.mpr (π.val.model.continuous u.val)
  obtain ⟨d,w,c,h⟩ := D.expansion ρ (UnitaryOrbit.unitary π.val.model) hc (R.admissible π) b hb
  exact ⟨d,w,c,fun x y => (he _).trans (h x y)⟩

end Factors
end Langlands.Stabilization.Ordinary.Spectral.KernelRank

#check Langlands.Stabilization.Ordinary.Spectral.KernelRank.Factors.BiFinite
