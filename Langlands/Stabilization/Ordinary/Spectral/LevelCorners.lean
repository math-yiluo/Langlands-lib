import Langlands.Stabilization.Ordinary.Spectral.RangeInterpolation
import Langlands.Stabilization.Ordinary.Spectral.MatrixCompression

/-! Level compressions from a compact kernel and projected Hecke lifts. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 85000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Analysis (compactlySupportedMulConvolution)

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralDatum.Level
attribute [local instance] Measures.haar Measures.haarZ Measures.rightZ secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G}
    {L : A.Level} (m : L.Measures)

def outerProduct (k b : C_c(L.Domain, ℂ)) : C_c(L.Domain, ℂ) :=
  letI := m.lc
  compactlySupportedMulConvolution m.dg (compactlySupportedMulConvolution m.dg k b)
    (UnitaryOrbit.involution k)

/-- Only the extension of the central projection with the prescribed
outside unit must lift to a global norm-one test. -/
structure LevelKernel where
  kernel : C_c(L.Domain, ℂ)
  invariant : m.dg.IsInvInvariant
  finite : ∀ π : L.Unitary.{0}, FiniteDimensional ℂ (π.val.integratedLinear m.dg kernel).range
  lift : ∀ b : C_c(L.Domain, ℂ), ∃ g : A.D.normOne, A.project g =
    CentralFibre.extend L.V A.Z L.K A.ζ
      (CentralLift.project m.dz L.character (outerProduct m kernel b))

namespace LevelKernel

variable {m} (K : LevelKernel m)

def test (b : C_c(L.Domain, ℂ)) : L.space :=
  letI := m.lc
  ⟨CentralLift.project m.dz L.character (outerProduct m K.kernel b),
    CentralLift.project_mem L.closed_centre m.dz L.character L.continuous_character _, K.lift b⟩

theorem projected (b : C_c(L.Domain, ℂ)) :
    ∀ π : L.Unitary.{0},
      action m π (K.test b) = π.val.integratedLinear m.dg (outerProduct m K.kernel b) :=
  fun π => action_eq m π (K.test b) (g := outerProduct m K.kernel b) rfl

private theorem triple {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    (dg : Measure D) [dg.IsHaarMeasure] [dg.IsInvInvariant]
    (k b : C_c(D, ℂ)) (σ : UnitaryClass.{0,0} D) :
    σ.integratedLinear dg (compactlySupportedMulConvolution dg
      (compactlySupportedMulConvolution dg k b) (UnitaryOrbit.involution k)) =
      σ.integratedLinear dg k * σ.integratedLinear dg b * (σ.integratedLinear dg k).adjoint := by
  rw [UnitaryOrbit.integrated_product, UnitaryOrbit.integrated_product,
    UnitaryOrbit.integrated_involution]

theorem represents (f : C_c(L.Domain, ℂ)) :
    ∃ b : C_c(L.Domain, ℂ), ∀ π : L.Unitary.{0},
      action m π (K.test b) = UnitaryOrbit.corner m.dg π.val K.kernel f := by
  have := m.lc
  have := K.invariant
  obtain ⟨b,hb⟩ := UnitaryOrbit.corner_factors.{0,0} m.dg K.kernel f
  exact ⟨b, fun π => (K.projected b π).trans
    ((triple m.dg K.kernel b π.val).trans (hb π.val).symm)⟩

theorem realizes (f : C_c(L.Domain, ℂ)) :
    ∃ t : L.space, ∀ π : L.Unitary.{0},
      action m π t = UnitaryOrbit.corner m.dg π.val K.kernel f := by
  obtain ⟨b,hb⟩ := K.represents f
  exact ⟨K.test b,hb⟩

section General

variable {D : Type} {X T : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D] [LocallyCompactSpace D]
    (dg : Measure D) [dg.IsHaarMeasure] [dg.IsInvInvariant]
    (r : X → UnitaryClass.{0,0} D) (k : C_c(D, ℂ))
    [AddCommGroup T] [Module ℂ T]
    (ρ : ∀ a, T →ₗ[ℂ] (UnitaryOrbit.Space r a →L[ℂ] UnitaryOrbit.Space r a))
    (hfin : ∀ a, FiniteDimensional ℂ (UnitaryOrbit.imageSpace dg r k a))
    (hr : ∀ f : C_c(D, ℂ), ∃ t : T, ∀ a, ρ a t = UnitaryOrbit.corner dg (r a) k f)

private def common : Submodule ℂ T where
  carrier := {t | ∃ f : C_c(D, ℂ), ∀ a, ρ a t = UnitaryOrbit.corner dg (r a) k f}
  zero_mem' := ⟨0, fun a => by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro t u ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f + g, fun a => by rw [map_add, map_add, hf, hg]⟩
  smul_mem' := by
    rintro c t ⟨f,hf⟩
    exact ⟨c • f, fun a => by rw [map_smul, map_smul, hf]⟩

private def build : MatrixCompression (E := UnitaryOrbit.Space r) ρ where
  tests := common dg r k ρ
  space := UnitaryOrbit.imageSpace dg r k
  finite := hfin
  range := by
    intro a t x
    obtain ⟨f,hf⟩ := t.property
    rw [hf]
    exact UnitaryOrbit.corner_mem dg r k a f x
  product := by
    intro t u
    obtain ⟨f,hf⟩ := t.property
    obtain ⟨g,hg⟩ := u.property
    obtain ⟨b,hb⟩ := UnitaryOrbit.corner_product.{0,0} dg k f g
    obtain ⟨v,hv⟩ := hr b
    refine ⟨⟨v,b,hv⟩,fun a => ?_⟩
    exact (hv a).trans ((hb (r a)).trans (congrArg₂ ContinuousLinearMap.comp (hf a).symm
      (hg a).symm))
  adjoint := by
    intro t
    obtain ⟨f,hf⟩ := t.property
    obtain ⟨v,hv⟩ := hr (UnitaryOrbit.involution f)
    refine ⟨⟨v,UnitaryOrbit.involution f,hv⟩, fun a => ?_⟩
    exact (hv a).trans ((UnitaryOrbit.corner_adjoint dg (r a) k f).trans
      (congrArg ContinuousLinearMap.adjoint (hf a).symm))

private theorem build_interpolate [T2Space D] (hi : Function.Injective r) (s : Finset X)
    (B : ∀ a, Module.End ℂ (UnitaryOrbit.imageSpace dg r k a)) :
    ∃ t : (build dg r k ρ hfin hr).tests,
      ∀ a ∈ s, (build dg r k ρ hfin hr).restrict a t = B a := by
  obtain ⟨f,hf⟩ := UnitaryOrbit.corner_interpolate dg r k hi hfin s B
  obtain ⟨t,ht⟩ := hr f
  refine ⟨⟨t,f,ht⟩, fun a ha => LinearMap.ext fun x => Subtype.ext ?_⟩
  exact (DFunLike.congr_fun (ht a) x.val).trans (hf a ha x)

end General

/-- All level tests whose actions agree with a common corner family. -/
def compression : LevelCompression m :=
  letI := m.lc
  letI := K.invariant
  build m.dg (fun π : L.Unitary.{0} => π.val) K.kernel (action m) K.finite K.realizes

theorem same (t : K.compression.tests) :
    ∃ b : C_c(L.Domain, ℂ), ∀ π : L.Unitary.{0}, action m π t.val = action m π (K.test b) := by
  obtain ⟨f,hf⟩ := t.property
  obtain ⟨b,hb⟩ := K.represents f
  exact ⟨b, fun π => (hf π).trans (hb π).symm⟩

theorem dimension_pos (π : L.Unitary.{0}) (h : π.val.integratedLinear m.dg K.kernel ≠ 0) :
    0 < Module.finrank ℂ (K.compression.space π) := by
  have := K.finite π
  change 0 < Module.finrank ℂ (π.val.integratedLinear m.dg K.kernel).range
  apply Module.finrank_pos_iff.mpr
  apply Submodule.nontrivial_iff_ne_bot.mpr
  intro he
  exact h (ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.range_eq_bot.mp he) x)

theorem interpolate (s : Finset L.Unitary.{0})
    (T : ∀ π, Module.End ℂ (K.compression.space π)) :
    ∃ f : K.compression.tests, ∀ π ∈ s, K.compression.restrict π f = T π :=
  letI := m.lc
  letI := K.invariant
  build_interpolate m.dg (fun π : L.Unitary.{0} => π.val) K.kernel (action m) K.finite K.realizes
    Subtype.val_injective s T

theorem full (π : L.Unitary.{0}) : Function.Surjective (K.compression.restrict π) := by
  intro T
  obtain ⟨f,hf⟩ := K.interpolate {π} (Pi.single π T)
  exact ⟨f,(hf π (Finset.mem_singleton_self π)).trans (Pi.single_eq_same _ _)⟩

theorem distinct {π σ : L.Unitary.{0}} (hπ : 0 < Module.finrank ℂ (K.compression.space π))
    (he : LinearMap.ker (K.compression.restrict π) = LinearMap.ker (K.compression.restrict σ)) :
    π = σ := by
  by_contra hn
  obtain ⟨f,hf⟩ := K.interpolate {π,σ} (Pi.single π (1 : Module.End ℂ (K.compression.space π)))
  have ha : K.compression.restrict π f = 1 :=
    (hf π (by simp)).trans (Pi.single_eq_same _ _)
  have hb : K.compression.restrict σ f = 0 :=
    (hf σ (by simp)).trans (Pi.single_eq_of_ne (Ne.symm hn) _)
  have hz : f ∈ LinearMap.ker (K.compression.restrict π) := by rw [he, LinearMap.mem_ker, hb]
  have : Nontrivial (K.compression.space π) := Module.nontrivial_of_finrank_pos hπ
  exact one_ne_zero (ha.symm.trans (LinearMap.mem_ker.mp hz))

end LevelKernel
end Langlands.Stabilization.Ordinary.Spectral
