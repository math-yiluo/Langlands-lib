import Langlands.Endoscopy.GeometricTransfer.Localization
import Langlands.Endoscopy.SimultaneousTransfer.ClassCutoff
import Mathlib.LinearAlgebra.DFinsupp

/-! # Transposing simultaneous transfer with prescribed support -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Weighted.OrbitalGerm Langlands.GroupScheme
open scoped SimultaneousTransfer.PointInstances

universe u v w w' z t

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Pulling back a test condition corresponds to pushing forward its full annihilator. -/
theorem annihilator_comap (L : V →ₗ[ℂ] W) (D : Submodule ℂ W) :
    (D.comap L).dualAnnihilator = D.dualAnnihilator.map L.dualMap := by
  rw [← D.range_dualMap_mkQ_eq, ← LinearMap.range_comp, LinearMap.dualMap_comp_dualMap,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_comp, Submodule.ker_mkQ]

end

namespace ClopenTests
variable {A B : Tests.{u,v}} {X : Type w} {Y : Type w'} {T : Type z} [TopologicalSpace T]
    (P : ClopenTests A X T) (Q : ClopenTests B Y T)

/-- Compatibility with multiplication by indicators in the common parameter. -/
def Respects (L : A.Q →ₗ[ℂ] B.Q) : Prop :=
  ∀ {U : Set T} (h : IsClopen U) x, L (P.project h x) = Q.project h (L x)

theorem project_zero_of_subset {U V : Set T} {hu : IsClopen U} (hv : IsClopen V)
    (hvu : V ⊆ U) {x : A.Q} (h : P.project hu x = 0) : P.project hv x = 0 := by
  classical
  apply (orbitalQuotient A).2
  intro i
  rw [P.eval_project, map_zero]
  split
  · next hi =>
    have he := P.eval_project hu x i
    rwa [ite_eq_left (hvu hi), h, map_zero, eq_comm] at he
  · rfl

variable [ZeroDimensionalSpace T] {S : Set T}

/-- Test transfer or restriction descends to the local quotient. -/
theorem away_le_comap (hS : S.Finite) {L : A.Q →ₗ[ℂ] B.Q} (hL : P.Respects Q L) :
    P.away S ≤ (Q.away S).comap L := by
  intro x hx
  obtain ⟨U, hu, hs, hz⟩ := (P.mem_away_iff hS x).mp hx
  exact (Q.mem_away_iff hS (L x)).mpr ⟨U, hu, hs, by rw [← hL hu x, hz, map_zero]⟩

variable [T2Space T]

/-- The supported transpose in fixed Haar coordinates. -/
def transpose (hS : S.Finite) (L : A.Q →ₗ[ℂ] B.Q) (hL : P.Respects Q L) :
    Q.supported S →ₗ[ℂ] P.supported S :=
  L.dualMap.restrict (p := Q.supported S) (q := P.supported S) (by
    intro δ hδ
    rw [Q.supported_eq_annihilator hS, Submodule.mem_dualAnnihilator] at hδ
    rw [P.supported_eq_annihilator hS, Submodule.mem_dualAnnihilator]
    exact fun x hx => hδ _ (P.away_le_comap Q hS hL hx))

theorem transpose_apply (hS : S.Finite) (L : A.Q →ₗ[ℂ] B.Q) (hL : P.Respects Q L)
    (δ : Q.supported S) (x : A.Q) :
    (P.transpose Q hS L hL δ).val x = δ.val (L x) := rfl

section Family
variable {ι : Type t} {D : ι → Tests.{u,v}} {Z : ι → Type w'}
    (R : ∀ i, ClopenTests (D i) (Z i) T) (L : ∀ i, A.Q →ₗ[ℂ] (D i).Q)
    (hL : ∀ i, P.Respects (R i) (L i))

include hL in
omit [T2Space T] in
theorem away_eq_iInf [Finite ι] (hS : S.Finite)
    (inj : Function.Injective (LinearMap.pi L)) :
    P.away S = ⨅ i, ((R i).away S).comap (L i) := by
  refine le_antisymm (le_iInf fun i => P.away_le_comap (R i) hS (hL i)) ?_
  intro x hx
  have hx' : ∀ i, L i x ∈ (R i).away S := (Submodule.mem_iInf _).mp hx
  choose U hu hs hz using fun i => ((R i).mem_away_iff hS (L i x)).mp (hx' i)
  have hv := isClopen_iInter_of_finite hu
  refine (P.mem_away_iff hS x).mpr ⟨_, hv, subset_iInter hs, inj ?_⟩
  rw [map_zero]
  funext i
  change L i (P.project hv x) = 0
  rw [hL i hv]
  exact (R i).project_zero_of_subset hv (iInter_subset U i) (hz i)

include hL in
theorem supported_eq_iSup [Finite ι] (hS : S.Finite)
    (inj : Function.Injective (LinearMap.pi L)) :
    P.supported S = ⨆ i, ((R i).supported S).map (L i).dualMap := by
  rw [P.supported_eq_annihilator hS, P.away_eq_iInf R L hL hS inj,
    Subspace.dualAnnihilator_iInf_eq]
  exact iSup_congr fun i => by rw [annihilator_comap, (R i).supported_eq_annihilator hS]

variable [Fintype ι]

/-- The sum of supported transposes. The index type may be empty. -/
def sumTranspose (hS : S.Finite) :
    (∀ i, (R i).supported S) →ₗ[ℂ] P.supported S :=
  ∑ i, (P.transpose (R i) hS (L i) (hL i)).comp (LinearMap.proj i)

theorem sumTranspose_apply (hS : S.Finite) (δ : ∀ i, (R i).supported S) :
    (P.sumTranspose R L hL hS δ).val = ∑ i, (L i).dualMap (δ i).val := by
  rw [sumTranspose, LinearMap.sum_apply, Submodule.coe_sum]
  rfl

theorem sumTranspose_surjective (hS : S.Finite) (inj : Function.Injective (LinearMap.pi L)) :
    Function.Surjective (P.sumTranspose R L hL hS) := by
  intro δ
  let V (i : ι) := ((R i).supported S).map (L i).dualMap
  have hδ : δ.val ∈ ⨆ i ∈ (Finset.univ : Finset ι), V i := by
    simpa only [Finset.mem_univ, iSup_true, V, ← P.supported_eq_iSup R L hL hS inj] using
      (show δ.val ∈ P.supported S from δ.property)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum V _).mp hδ
  choose η hη he using fun i => (Submodule.mem_map.mp (show (μ i).val ∈ V i from (μ i).property))
  refine ⟨fun i => ⟨η i, hη i⟩, Subtype.ext ?_⟩
  rw [P.sumTranspose_apply]
  exact (Finset.sum_congr rfl (fun i _ => he i)).trans hμ

end Family
end ClopenTests

end Langlands.Endoscopy.GeometricTransfer

namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart

open GeometricTransfer Langlands.GroupScheme
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Z : LocalFamily.{u,w} F}
    {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)

/-- Cut the source on the chart, without restricting to the cuspidal locus. -/
def sourceCuts : ClopenTests Z.X.tests (rationalPoints Z.X.G) T :=
  sourceTests Z.X.d ⟨C.source, C.continuous, C.invariant⟩

/-- The corresponding cut on the auxiliary space is pulled back along the central quotient. -/
def stableCuts (e : Z.Ell) : ClopenTests (Z.upper e).tests (rationalPoints (Z.upper e).J) T :=
  stableTests (Z.upper e).s ⟨C.target e, C.continuousTarget e, C.stable e⟩

variable [CharZero F] (laws : DescentLaws.{u})
    {L : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic}

theorem transfer_respects (hL : (Z.diagram laws).Transfers (Z.rows laws) L) (e : Z.Ell) :
    C.sourceCuts.Respects (C.stableCuts e) ((LinearMap.proj e).comp L) := by
  classical
  intro V hv x
  obtain ⟨f, rfl⟩ := Z.X.tests.kernel.mkQ_surjective x
  apply (Z.determination laws e).eq_of_eval_eq
  intro p
  change (Z.upper e).tests.eval p.val
      (((LinearMap.proj e).comp L) (C.sourceCuts.project hv (Z.X.tests.classOf f))) =
    (Z.upper e).tests.eval p.val
      ((C.stableCuts e).project hv (((LinearMap.proj e).comp L) (Z.X.tests.classOf f)))
  erw [ClopenTests.project_classOf, (C.stableCuts e).eval_project hv _ p.val]
  erw [hL e _ p, hL e _ p]
  exact C.row_pull laws hv ⟨e, p⟩ f

variable [T2Space T] [ZeroDimensionalSpace T] {S : Set T}

/-- Sum the supported transfers for all elliptic data in the given Haar frames. -/
def transferSum [Fintype Z.Ell] (hS : S.Finite)
    (hL : (Z.diagram laws).Transfers (Z.rows laws) L) :
    (∀ e, (C.stableCuts e).supported S) →ₗ[ℂ] C.sourceCuts.supported S :=
  C.sourceCuts.sumTranspose C.stableCuts (fun e => (LinearMap.proj e).comp L)
    (C.transfer_respects laws hL) hS

theorem transferSum_surjective [Fintype Z.Ell] (hS : S.Finite)
    (hL : (Z.diagram laws).Transfers (Z.rows laws) L) (inj : Function.Injective L) :
    Function.Surjective (C.transferSum laws hS hL) :=
  C.sourceCuts.sumTranspose_surjective C.stableCuts (fun e => (LinearMap.proj e).comp L)
    (C.transfer_respects laws hL) hS inj

/-- Given simultaneous transfer, decompose a distribution supported on the given fibers
as a sum of transposes of distributions supported on the corresponding target fibers. -/
theorem exists_supported_transfers [Fintype Z.Ell] (hS : S.Finite)
    (h : NonarchimedeanStatement (Z.diagram laws) (Z.rows laws))
    (δ : C.sourceCuts.supported S) :
    ∃ L : Z.X.tests.Q →ₗ[ℂ] (Z.diagram laws).Elliptic,
      (Z.diagram laws).Transfers (Z.rows laws) L ∧
      ∃ η : ∀ e, (C.stableCuts e).supported S,
        δ.val = ∑ e : Z.Ell, ((LinearMap.proj e).comp L).dualMap (η e).val := by
  obtain ⟨L, hL, _, inj, _⟩ := h
  obtain ⟨η, rfl⟩ := C.transferSum_surjective laws hS hL inj δ
  exact ⟨L, hL, η, C.sourceCuts.sumTranspose_apply C.stableCuts _
    (C.transfer_respects laws hL) hS η⟩

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
