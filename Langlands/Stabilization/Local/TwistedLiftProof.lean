import Langlands.Stabilization.Local.TwistedLift
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.Weighted.EndoscopicInductionProof

/-! # Cutting geometric Levi transfers to finitely many parameters -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Classical Filter
attribute [local instance] twistedPointTotallyDisconnected

universe z
variable {T : Type z} [TopologicalSpace T]

private theorem separate_labels [ZeroDimensionalSpace T] [T2Space T]
    {S R : Set T} (hs : S.Finite) (hr : R.Finite) :
    ∃ U : Set T, IsClopen U ∧ S ⊆ U ∧ R ∩ U ⊆ S := by
  have h : IsOpen (R \ S)ᶜ := hr.sdiff.isClosed.isOpen_compl
  choose V hv hx hV using fun x : S =>
    exists_isClopen_mem_of_isOpen h (show x.val ∈ (R \ S)ᶜ from fun h => h.2 x.property)
  let := hs.to_subtype
  refine ⟨⋃ x, V x, isClopen_iUnion_of_finite hv, fun x h => Set.mem_iUnion.mpr
    ⟨⟨x, h⟩, hx ⟨x, h⟩⟩, ?_⟩
  rintro x ⟨hrx, hu⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hu
  exact by_contra fun hn => hV y hy ⟨hrx, hn⟩

section
variable {A : Tests.{0,0}} {X Y G : Type} [Group G] (B : TwistedSpace G Y)
  (P : ClopenTests A X T) {U : Set T} (hu : IsClopen U)

private theorem project_preserves (π : X → Y) {δ : Dist A} (hδ : δ ∈ geom B P.fn π) :
    (P.project hu).dualMap δ ∈ geom B P.fn π := by
  obtain ⟨O, ho, hd⟩ := hδ
  refine ⟨O, ho, fun f hf => ?_⟩
  change δ (P.project hu (A.classOf f)) = 0
  rw [P.project_classOf]
  apply hd
  intro x hx
  rw [P.cut_fn]
  simp [Set.indicator, hf x hx]

private theorem project_support {S R : Set T} (h : R ∩ U ⊆ S)
    {δ : Dist A} (hδ : δ ∈ P.supported R) :
    (P.project hu).dualMap δ ∈ P.supported S := by
  intro f hf
  change δ (P.project hu (A.classOf f)) = 0
  rw [P.project_classOf]
  apply hδ
  intro x hx
  rw [P.cut_fn]
  by_cases hh : x ∈ P.point ⁻¹' U
  · exact (Set.indicator_of_mem hh _).trans (hf x (h ⟨hx, hh⟩))
  · exact Set.indicator_of_notMem hh _

private theorem project_fixed {S : Set T} (h : S ⊆ U)
    {δ : Dist A} (hδ : δ ∈ P.supported S) : (P.project hu).dualMap δ = δ := by
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  change δ (P.project hu (A.classOf f)) = δ (A.classOf f)
  rw [P.project_classOf, ← sub_eq_zero, ← map_sub, ← map_sub]
  apply hδ
  intro x hx
  rw [map_sub, Pi.sub_apply, P.cut_fn, Set.indicator_of_mem (show x ∈ P.point ⁻¹' U from h hx),
    sub_self]

end

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} (E : LeviTransfers L) (P : OrbitParameter M.α T)
  (Q : LeviParameters E P)

private theorem transfer_formula (d : E.inputs) :
    E.transfer d = ∑ i, (E.levi i).entry.transfer.dualMap (d i).val := by
  exact weightedFamilySum_apply (fun i => (E.levi i).entry)
    (fun i => stableGeom (E.levi i).Y) (G := M.tests)
    (fun i => (E.levi i).entry.transfer.dualMap) d

private theorem lift [ZeroDimensionalSpace T] [T2Space T]
    (S : Set T) (hs : S.Finite) (δ : Dist M.tests) (hδ : δ ∈ sourceGeom M)
    (hS : δ ∈ (sourceTests M.d P).supported S) :
    ∃ d : E.inputs, E.transfer d = δ ∧
      ∀ i, StableSupport (E.levi i).Y (d i) ((Q.target i).value ⁻¹' S) := by
  have him : LinearMap.range E.transfer = sourceGeom M := E.image
  obtain ⟨d, hd⟩ := him.ge hδ
  let R := fun i => stableTests (E.levi i).Y.s (Q.target i)
  choose V hv hV using fun i => geom_has_finite_support
    (rationalTwist (E.levi i).Y.θ) (E.levi i).Y.E.project (R i) (Q.target i).value
      (fun _ => rfl) (Q.invariant i) (d i).property
  obtain ⟨U, hu, hsu, hus⟩ := separate_labels hs (Set.finite_iUnion hv)
  let e : E.inputs := fun i => ⟨((R i).project hu).dualMap (d i).val,
    project_preserves (rationalTwist (E.levi i).Y.θ) (R i) hu (E.levi i).Y.E.project
      (d i).property⟩
  refine ⟨e, ?_, fun i => project_support (R i) hu
    (fun _ hx => hus ⟨Set.mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩) (hV i)⟩
  calc
    E.transfer e = ((sourceTests M.d P).project hu).dualMap (E.transfer d) := by
      rw [transfer_formula, transfer_formula, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply LinearMap.ext
      intro f
      exact congrArg (d i).val (Q.respects i hu f).symm
    _ = δ := by rw [hd, project_fixed _ hu hsu hS]

theorem twistedLift : TwistedLiftStatement.{z} := by
  intro F _ _ _ _ _ X M L E T _ _ _ P Q
  refine ⟨lift E P Q, fun p => ?_⟩
  obtain ⟨le, reg⟩ := (sourceStabilityLaws M X).1 L
  apply lift E P Q _ (Set.finite_singleton _) _ (le (reg p))
  rw [ClopenTests.supported_eq_sum _ (Set.finite_singleton _), iSup_singleton]
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hf
  exact hw (show p.val ∈ (sourceTests M.d P).index ⁻¹' W from
    (show P.value p.val.val ∈ W from mem_of_mem_nhds hW))

end Langlands.Stabilization.Local.Twisted
