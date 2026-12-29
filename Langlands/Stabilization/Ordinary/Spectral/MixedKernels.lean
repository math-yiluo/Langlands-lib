import Langlands.Stabilization.Ordinary.Spectral.ArchKernels
import Langlands.Stabilization.Ordinary.Spectral.SchwartzKernels
import Langlands.Stabilization.Ordinary.Spectral.AdjointPairs
import Langlands.GroupScheme.AffinePointTotallyDisconnected

/-! # Mixed local tests on the inducing height subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 160000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open Langlands.RealReductive Langlands.HarmonicAnalysis Langlands.Hecke
open scoped Classical CompactlySupported CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open CentralDatum.Level CentralFibre

/-- The translated algebra is on the middle factors, and the finite left
types are on their involutions. -/
structure Factors (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] where
  Test : Type
  H : Subgroup X
  compact : IsCompact (H : Set X)
  kernel : Test → C_c(X, ℂ)
  algebra : KernelAlgebra kernel
  translated : KernelAlgebra.Translated kernel
  finite : ∀ i, IsFiniteVector (left H) (UnitaryOrbit.involution (kernel i) : X → ℂ)

namespace Factors

variable {F : Type} [Field F] [NumberField F] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom]

private def finiteFactors {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (U : OpenSubgroup X) (hu : IsCompact (U : Set X)) : Factors X where
  Test := SchwartzBruhat X
  H := U.toSubgroup
  compact := hu
  kernel := schwartz
  algebra := schwartz_algebra
  translated := schwartz_translated
  finite f := by
    let g := TestFunction.inversion f
    let h : SchwartzBruhat X := ⟨fun x => star (g x), g.locallyConstant.comp star,
      g.hasCompactSupport.comp_left (star_zero ℂ)⟩
    exact schwartz_finite U.toSubgroup hu h

/-- The two kinds of place groups use the same finite type convention. -/
def atPlace {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]
    (R : ∀ w, RealReductiveGroup (E w) (PlaceGroupPoints F B (.inl w)))
    (U : ∀ v : FinitePlace F, {H : OpenSubgroup (PlaceGroupPoints F B (.inr v)) //
      IsCompact (H : Set (PlaceGroupPoints F B (.inr v)))}) :
    (v : Place F) → Factors (PlaceGroupPoints F B v)
  | .inl w => ⟨rightSpace (R w), (R w).maximalCompact, (R w).isMaximalCompact.1,
      arch (R w), arch_algebra (R w), arch_translated (R w), arch_finite (R w)⟩
  | .inr v =>
    letI := placeGroupPoints_totallyDisconnectedSpace F B v
    finiteFactors (U v).val (U v).property

variable {A : CentralDatum F B} {L : A.Level} (m : L.Measures)
    (P : ∀ v : L.V, Factors (PlaceGroupPoints F B v.val))

abbrev Index := ∀ v, (P v).Test

def subgroup : Subgroup L.Domain where
  carrier := {x | ∀ v, x.val v ∈ (P v).H}
  one_mem' := fun v => (P v).H.one_mem
  mul_mem' h h' v := (P v).H.mul_mem (h v) (h' v)
  inv_mem' h v := (P v).H.inv_mem (h v)

open private closed from Langlands.Stabilization.Ordinary.Spectral.PureLevelKernel

include m in
theorem subgroup_compact : IsCompact (subgroup P : Set L.Domain) := by
  have := m.lc
  have hc := (closed (localDomain L.V A.Z)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi fun v => (P v).compact)
  simp only [Set.preimage_ofPred_eq, Set.pi, Set.mem_univ, forall_true_left] at hc
  exact hc

def outer (j : Index P) (v : L.V) : C_c(PlaceGroupPoints F B v.val, ℂ) :=
  UnitaryOrbit.involution ((P v).kernel (j v))

/-- The remaining measure, representation and lifting hypotheses for a fixed level. -/
structure Realization : Prop where
  invariant : m.dg.IsInvInvariant
  admissible : ∀ π : L.Unitary.{0}, IsAdmissibleGKModule
    (linearRepresentation ((UnitaryOrbit.action π.val.model).comp (subgroup P).subtype))
  lift : ∀ (j : Index P) (b : C_c(L.Domain, ℂ)), ∃ g : A.D.normOne, A.project g =
    extend L.V A.Z L.K A.ζ (CentralLift.project m.dz L.character (outerProduct m (pure m (outer P j)) b))

variable {m P} (R : Realization m P)

def Realization.level (j : Index P) : LevelKernel m :=
  let data : LocalTypes m (outer P j) :=
    { K := subgroup P
      H := fun v => (P v).H
      contained := fun k => k.property
      finite := fun v => (P v).finite (j v)
      admissible := R.admissible
      lift := R.lift j }
  data.level R.invariant

theorem Realization.middle_apply (j : Index P) (x : L.Domain) :
    LevelKernel.middle R.level j x = ∏ v, (P v).kernel (j v) (x.val v) := by
  change star (∏ v, star ((P v).kernel (j v) ((x.val v)⁻¹)⁻¹)) = _
  simp only [inv_inv, star_prod, star_star]

theorem Realization.middle :
    KernelAlgebra (LevelKernel.middle R.level) ∧
      KernelAlgebra.Translated (LevelKernel.middle R.level) := by
  have h : KernelAlgebra.Products (fun v => (P v).kernel) (localDomain L.V A.Z).subtype
      (LevelKernel.middle R.level) := R.middle_apply
  exact ⟨KernelAlgebra.algebra_products h (fun v => (P v).algebra)
    (fun v => (P v).translated) Subtype.val_injective,
    KernelAlgebra.translated_products h (fun v => (P v).translated)⟩

theorem Realization.interpolate (tr : ∀ π : L.Unitary.{0}, Traceable m π)
    (s : Finset L.Unitary.{0}) (a : L.Unitary.{0} → ℂ) :
    ∃ f ∈ LevelKernel.adjointPairs R.level, ∀ π ∈ s, ordinaryTrace m π (tr π) f = a π :=
  LevelKernel.interpolate_adjoint R.level R.middle.1 R.middle.2 tr s a

end Factors
end Langlands.Stabilization.Ordinary.Spectral.KernelRank

#check Langlands.Stabilization.Ordinary.Spectral.KernelRank.Factors.Realization.interpolate
