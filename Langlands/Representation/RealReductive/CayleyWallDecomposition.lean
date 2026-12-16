import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.CayleyDecompositionLift
import Langlands.Representation.RealReductive.CayleyOnePairRealization
import Langlands.Representation.RealReductive.ConnectedCompactCartanReflection
import Langlands.Representation.RealReductive.ReductiveRealizationFineLimit

/-! # The transformed decomposition for a single wall inside a connected zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
open RealReductiveGroup
variable (P S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)

/-- A compact Cartan of the reductive realization of the zero Levi gives
cuspidality in the ambient Lie algebra. -/
theorem isCuspidal_of_hasCompactCartan (ht : P.zeroLevi.HasCompactCartan) : P.IsCuspidal := by
  obtain ⟨t, h, hk⟩ := ht
  let : t.IsCartanSubalgebra := h
  let e := P.zeroLeviLieAlgebraEquiv.symm
  refine ⟨t.map e.toLieHom, LieSubalgebra.isCartanSubalgebra_map e t, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact R.mem_realKAlgebra.mpr (P.zeroLevi.mem_realKAlgebra.mp (hk hx))

/-- The zero Levi of the inner pair is the original zero Levi, via the
underlying elements of the ambient group. -/
def zeroLeviParabolicCoefficientEquiv :
    (P.zeroLeviParabolic S hle).zeroLeviSubgroup ≃ₜ* S.zeroLeviSubgroup where
  toMulEquiv := (P.refinementZeroLeviEquiv (P.zeroLeviParabolic S hle)).trans
    (MulEquiv.subgroupCongr (zeroLeviSubgroup_eq_of_splitPart_eq
      (P.refinement_zeroLeviParabolic_splitPart S hle)))
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

set_option maxHeartbeats 800000 in
theorem zeroLeviParabolicCoefficient_discreteSeries
    (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    (P.zeroLeviParabolic S hle).zeroLevi.IsIrreducibleDiscreteSeries
      (P.zeroLeviParabolicCoefficient S hle σ) := by
  have hD : S.zeroLevi.dagger = (P.zeroLeviParabolic S hle).zeroLevi.dagger := by
    rw [zeroLevi_dagger, zeroLevi_dagger, zeroLevi_dagger]
  exact S.zeroLevi.isIrreducibleDiscreteSeries_toUnitsEquiv (P.zeroLeviParabolic S hle).zeroLevi
    (P.zeroLeviParabolicCoefficientEquiv S hle).symm (fun _ => rfl) hD hd

section Wall
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
variable (Q : ParabolicPair R) (δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup)

/-- A wall series at a Harish-Chandra parameter singular just on the inverse
Cayley root pair. The wall prescription includes the residual sign. -/
def HasOnePairWallSeries : Prop :=
  ∃ (_ : MeasurableSpace G) (_ : BorelSpace G)
    (h : LieSubalgebra ℝ R.lieAlgebra) (α : h →ₗ[ℝ] ℂ) (C : R.RealCartanRootTriple h α)
    (hh : R.IsThetaStableCartan h) (_ : R.IsRealCartanRoot h α)
    (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1))
    (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    (lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)
    (_ : Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ))
    (μ : Measure Q.zeroLevi.zeroGroup) (_ : μ.IsHaarMeasure),
    R.IsHarishChandraParameter (C.inverseCayleyCartan hh.1) lam ∧
    R.rootPairing _ lam (C.inverseCayleyRoot hh.1) = 0 ∧
    R.IsSingularOnlyAt lam (C.inverseCayleyRoot hh.1) ∧
    C.IsWallLeviSeries hh ht Q hQ μ (strictParameterRoots ht lam) (C.inverseCayleyRoot hh.1) lam δ

set_option maxHeartbeats 2000000 in
/-- The wall hypothesis produces a compact Cartan and two unitary fine limits
in an arbitrary common Hilbert space universe. -/
theorem HasOnePairWallSeries.exists_fine_limits [ConnectedSpace G]
    (hw : Q.HasOnePairWallSeries δ) (hR : R.IsConnectedRealPoints)
    (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    R.HasCompactCartan ∧ ∃ τ : Bool → HilbertRepresentation.{v,w} G,
      (Q.normalizedInduction δ 0).IsOrthogonalSumOf τ ∧
      ∀ a, R.IsFineLimit (τ a) ∧ (τ a).IsUnitary := by
  obtain ⟨m,b,h,α,C,hh,hα,ht,hQ,lam,f,μ,hμ,hl,hz,hp,hs⟩ := hw
  have hc := Q.isCuspidal_of_hasCompactCartan
    ⟨_, Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hQ⟩
  obtain ⟨τ,hsum,hτ⟩ := C.exists_orthogonal_limits_of_wallLeviSeries.{u,v,w,i}
    hh hα ht Q hQ hR hl hz hp hs ⟨hc, .inl hd⟩ hd
  have hr : R.IsRegularOnCompactRoots lam := by
    intro γ hγ he
    have hn := C.not_isCompactRoot_inverseCayleyRoot hh
    rcases hp γ hγ.1 he with rfl | rfl
    · exact hn hγ
    · exact hn ((R.isCompactRoot_neg_iff ht _).mp hγ)
  refine ⟨⟨_,ht⟩, τ, hsum, fun a => ?_⟩
  obtain ⟨hu,hl',hn⟩ := hτ a
  exact ⟨hr.isFineLimit hl' (hl'.isIrreducible_of_nondegenerate hn), hu⟩

end Wall

set_option maxHeartbeats 1600000 in
/-- A single wall inside a connected zero Levi supplies two transformed terms
when the ambient commutant has dimension at most two. -/
theorem hasCayleyDecomposition_of_onePairWall [ConnectedSpace P.zeroLeviSubgroup]
    (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
    (hR : R.IsConnectedRealPoints) (hP : P.zeroLevi.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries σ) (hu : σ.IsUnitary) (hν : ∀ H, (ν H).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    (hz : P.zeroLeviParabolicInnerParameter S hle ν = 0)
    (hw : (P.zeroLeviParabolic S hle).HasOnePairWallSeries
      (P.zeroLeviParabolicCoefficient S hle σ))
    (hcount : Module.finrank ℂ (S.normalizedInduction σ ν).commutant ≤ 2) :
    S.HasCayleyDecomposition σ ν := by
  have hδ := P.zeroLeviParabolicCoefficient_discreteSeries S hle σ hd
  obtain ⟨ht,τ,hsum,hτ⟩ := HasOnePairWallSeries.exists_fine_limits.{u,v,w,w} _ _ hw hP hδ
  refine P.hasCayleyDecomposition_of_zeroLeviParabolic S hle σ ν hR
    (P.isCuspidal_of_hasCompactCartan ht) hd.1 hu hν hclosed τ ?_ (fun a => .inr (hτ a)) ?_
  · rw [hz]
    exact hsum
  · simpa using hcount

end ParabolicPair
end Langlands.RealReductive
