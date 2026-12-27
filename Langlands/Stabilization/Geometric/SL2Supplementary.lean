import Langlands.Stabilization.Geometric.SL2TorusTrace
import Langlands.Stabilization.Geometric.QuasiSplitWeighted
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.SpecialLinearBaseChange
import Langlands.Endoscopy.Weighted.OrbitalGerm

/-! # The supplementary definition and the invariant epsilon map for split SL₂ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Ordinary.TestRestrictions
open scoped Classical

universe u v w r l m n

namespace Langlands.Stabilization.Geometric

/-- Local geometric distributions on the Levi, in both bases, and the
invariant weighted distribution on the ambient test space. -/
structure LocalWeightedBases (H Γ : Type*) [AddCommGroup H] [Module ℂ H] where
  levi : Tests.{l,m}
  geom : Submodule ℂ (Dist levi)
  ordinary : Module.Basis Γ ℂ geom
  ΔE : Type n
  extended : Module.Basis ΔE ℂ geom
  I : Γ → H →ₗ[ℂ] ℂ

namespace LocalWeightedBases

variable {H Γ : Type*} [AddCommGroup H] [Module ℂ H] (B : LocalWeightedBases H Γ)

/-- Formula (6.1) on all extended local indices. -/
def transferred (δ : B.ΔE) : H →ₗ[ℂ] ℂ := B.ordinary.constr ℂ B.I (B.extended δ)

/-- Invert the supplementary values on the full extended basis. -/
def supplementary (γ : Γ) : H →ₗ[ℂ] ℂ := B.extended.constr ℂ B.transferred (B.ordinary γ)

theorem supplementary_eq : B.supplementary = B.I := by
  have he : B.extended.constr ℂ B.transferred = B.ordinary.constr ℂ B.I :=
    B.extended.ext fun δ => B.extended.constr_basis ℂ B.transferred δ
  funext γ
  rw [supplementary, he, Module.Basis.constr_basis]

/-- The difference in (3.1) restricted to a local test subspace. -/
def epsilon (J : Submodule ℂ H) : J →ₗ[ℂ] (Γ → ℂ) :=
  LinearMap.pi fun γ => (B.supplementary γ - B.I γ).domRestrict J

theorem epsilon_eq_zero (J : Submodule ℂ H) : B.epsilon J = 0 := by
  ext f γ
  change B.supplementary γ f - B.I γ f = 0
  rw [B.supplementary_eq, sub_self]

end LocalWeightedBases

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} {P : ParabolicTerms.{u,v,w,r} TV}

namespace SL2ParabolicData

private theorem split_quasi (k : Type u) [Field k] :
    IsQuasiSplit (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of k)) := by
  have := SpecialLinear.isAffineHom_groupScheme (Fin 2) (CommRingCat.of k)
  obtain ⟨a, _⟩ := specialLinearSimplyConnectedPinning k 1
  exact a.isQuasiSplit

variable (K : SL2ParabolicData P)

include K in
theorem ambient_quasiSplit : G.toMultipleGroup.IsQuasiSplit :=
  ⟨(P.term K.M).embedding.index K.m, IsQuasiSplit.of_iso K.ambient (split_quasi F)⟩

include K in
theorem local_quasiSplit (v : Place F) : (G.localGroup v).toMultipleGroup.IsQuasiSplit := by
  let i := (P.term K.M).embedding.index K.m
  let b := algebraBaseMap F (AtPlace F v)
  refine ⟨(G.localization v).index i, IsQuasiSplit.of_iso
    (((G.localization v).component i).iso.symm ≪≫ (GroupScheme.baseChange b).mapIso K.ambient ≪≫
      SpecialLinear.baseChangeModelIso (Fin 2) b) (split_quasi _)⟩

theorem supplementary_par (f : TV.space) :
    (P.withSupplementary K.ambient_quasiSplit).endoscopicPar f = P.invariantPar f := by
  apply P.supplementary_par
  intro L
  rw [K.unique L]
  exact K.coefficients

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H TV.space} (D : ProductEvaluation p X)
    (C J : ∀ i, Submodule ℂ (H i))
    {Γ : V → Type*} (loc : (P.term K.M).basis.Γ → ∀ v, Γ v)
    (b : ∀ v, H v →ₗ[ℂ] (Γ v → ℂ))
    (W : ∀ v : P.places K.M K.m, LocalWeightedBases (H v) (Γ v))

/-- At each distinguished place the quasi-split supplementary convention
gives the endoscopic term used in the weighted difference. -/
def supplementaryData : EpsilonData (P.places K.M K.m) J (P.term K.M).basis.Γ where
  Γ := Γ
  loc := loc
  a v := (W v).epsilon (J v)
  b := b

theorem supplementary_epsilon :
    D.epsilon (P.places K.M K.m) J (K.supplementaryData J loc b W).a b = 0 := by
  symm
  apply D.epsilon_unique
  intro f hf γ
  symm
  refine Finset.sum_eq_zero fun v _ => ?_
  change (W v).epsilon (J v) ⟨f v, hf v⟩ (γ v) * _ = 0
  rw [LocalWeightedBases.epsilon_eq_zero, LinearMap.zero_apply]
  exact zero_mul _

theorem supplementary_localized (f : TV.space) (hf : f ∈ globalZero p Set.univ J) :
    (K.supplementaryData J loc b W).localized D f = 0 := by
  funext x
  exact congrFun (DFunLike.congr_fun (K.supplementary_epsilon D J loc b W) ⟨f, hf⟩) (loc x)

/-- Direct quasi-split evaluation of (3.13), including singular indices.
Both sides vanish by the supplementary definition. -/
theorem supplementary_application
    (Y : TraceExpansion (P.term K.M).toCase ↥(P.places K.M K.m))
    (f : TV.space) (hf : f ∈ twoPlaceZero p C Set.univ J) :
    (∀ v : Place F, (G.localGroup v).toMultipleGroup.IsQuasiSplit) ∧
    P.places K.M K.m = Finset.univ.filter (fun v : V => v.val.isRight) ∧
    P.weylRatio K.M = 1 / 2 ∧
    (K.supplementaryData J loc b W).localized D f = 0 ∧
    (P.withSupplementary K.ambient_quasiSplit).endoscopicPar f - P.invariantPar f =
      (1 / 2 : ℂ) * Y.hatInvariant ((K.supplementaryData J loc b W).localized D f) := by
  have hz := K.supplementary_localized D J loc b W f hf.2
  refine ⟨K.local_quasiSplit, K.places sl2GeometricFactor, K.weylRatio sl2GeometricFactor, hz, ?_⟩
  rw [K.supplementary_par, hz, map_zero, mul_zero, sub_self]

/-- For already supplied parabolic terms, it suffices to check the
supplementary equations on the extended basis of the diagonal Levi. -/
theorem supplementary_trace
    (he : ∀ δ, (P.term K.M).basis.weightedTransfer _ (P.term K.M).endoscopicWeighted δ =
      (P.term K.M).supplementary K.ambient_quasiSplit δ)
    (Y : TraceExpansion (P.term K.M).toCase ↥(P.places K.M K.m))
    (f : TV.space) (hf : f ∈ twoPlaceZero p C Set.univ J) :
    P.endoscopicPar f - P.invariantPar f =
      (1 / 2 : ℂ) * Y.hatInvariant ((K.supplementaryData J loc b W).localized D f) := by
  have heq : P.withSupplementary K.ambient_quasiSplit = P := by
    have hterms : (fun m => (P.term m).withSupplementary K.ambient_quasiSplit) = P.term := by
      funext m
      rw [K.unique m]
      exact ((P.term K.M).withSupplementary_eq_iff _).mpr (funext he)
    unfold ParabolicTerms.withSupplementary
    rw [hterms]
  have h := (K.supplementary_application D C J loc b W Y f hf).2.2.2.2
  rwa [heq] at h

end SL2ParabolicData
end Langlands.Stabilization.Geometric
