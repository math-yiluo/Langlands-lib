import Langlands.Stabilization.Local.TwistedBounds
import Langlands.Stabilization.Local.CompactWeightedProof
import Langlands.Stabilization.Local.EndoscopicLinkProof
import Langlands.Stabilization.Local.WeightedDifferenceProof
import Langlands.Stabilization.Local.CompactClassProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof

/-! # Bounding both compact terms by compact sets of labels -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected
open Classical

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {T : Type} [TopologicalSpace T]
  {C : ComparisonInputs t L}
  {N : Type} [PartialOrder N] [OrderBot N] [OrderTop N] [Fintype N]
  {G : N → SourceSpace F} {S : LinkData C (fun g => chart (G g))}
  {P : OrbitParameter M.α T}

private theorem individual_zero {e : LocalWeightedDatum M (WeilAt F)}
    (A : AmbientTransfers X e) (R : A.Rows) (d : stableGeom e.Y) (f : X.tests.Q)
    (h : ∀ j, R j d ((A.E.entry j).transfer f) = 0) :
    A.individual R d.val f = 0 := by
  have he (j : A.E.K) : (R j).exists_extend.choose d.val = R j d :=
    LinearMap.congr_fun (R j).exists_extend.choose_spec d
  unfold AmbientTransfers.individual endoscopicWeighted
  erw [LinearMap.sum_apply, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  apply smul_eq_zero_of_right
  exact (DFunLike.congr_fun (he j) ((A.E.entry j).transfer f)).trans (h j)

private theorem compact_individual (H : BoundData.{v} S P) (f : X.tests.Q) (i : C.E.Idx) :
    ∃ K : Set T, IsCompact K ∧ ∀ W : Set T, Disjoint W K →
      ∀ d : stableGeom (C.E.levi i).Y,
        StableSupport (C.E.levi i).Y d ((H.labels.target i).value ⁻¹' W) →
        S.individual i d.val f = 0 := by
  let A := C.E.ambient i
  let Q := H.labels.target i
  choose Ω hΩ h using fun j => H.stable i j ((A.E.entry j).transfer f)
  refine ⟨Q.value '' (⋃ j, Ω j), (isCompact_iUnion hΩ).image Q.continuous, ?_⟩
  intro W hw d hd
  rw [H.individual i _ d.property]
  apply individual_zero
  intro j
  apply h j d _ hd
  apply Set.disjoint_left.mpr
  rintro y hy ⟨g, x, hx, rfl⟩
  exact Set.disjoint_left.mp hw hy
    ⟨x, Set.mem_iUnion.mpr ⟨j, hx⟩, (H.labels.invariant i (MulOpposite.unop g) x).symm⟩

private theorem compact_transfer (H : BoundData.{v} S P) (f : X.tests.Q) :
    ∃ K : Set T, IsCompact K ∧ ∀ W : Set T, Disjoint W K →
      ∀ d : C.E.inputs, (∀ i, StableSupport (C.E.levi i).Y (d i)
        ((H.labels.target i).value ⁻¹' W)) → S.cIE (C.E.transfer d) f = 0 := by
  choose K hk he using compact_individual H f
  refine ⟨⋃ i, K i, isCompact_iUnion hk, fun W hw d hd => ?_⟩
  exact (S.computes d f).trans (Finset.sum_eq_zero fun i _ =>
    he i W (hw.mono_right (Set.subset_iUnion K i)) (d i) (hd i))

theorem twistedBounds : TwistedBoundsStatement.{v} := by
  intro arth lift links F _ _ _ _ _ X M t L C N _ _ _ _ G S T _ _ _ P H
  have ho (g : N) (f : (chart (G g)).orb.compact.Q) :
      ∃ K : Set T, IsCompact K ∧ ∀ p : L.L.regular, P.value p.val.val ∉ K → S.cI p g f = 0 := by
    let label : L.L.regular → Set T := fun p => {P.value p.val.val}
    have h : ∀ k, SupportedOnCompact Unit label (fun p u => S.J p k u) := by
      intro k u
      let B := H.ambient k
      let := B.top
      obtain ⟨K, hk, he⟩ := (arth B.data).2.2.2 P B.param B.map B.compact B.factor u
      refine ⟨K, hk, fun p hp => ?_⟩
      refine (H.weighted p k u).trans (he ⟨p.val, B.regular p.property⟩ ?_)
      intro hm
      exact Set.disjoint_left.mp hp (show P.value p.val.val ∈ label p from rfl)
        ⟨1, _, hm, (one_smul Unit _).symm⟩
    obtain ⟨K, hk, he⟩ := CompactSystem.support S.sys Unit label S.J S.cI S.recursion h g f
    refine ⟨K, hk, fun p hp => he p (Set.disjoint_singleton_left.mpr ?_)⟩
    rintro ⟨u, y, hy, hpy⟩
    cases u
    rw [show P.value p.val.val = y from hpy.trans (one_smul Unit y)] at hp
    exact hp hy
  have hl := lift C.E P H.labels
  have he := compact_transfer H
  have both (f : X.tests.Q) : ∃ K : Set T, IsCompact K ∧
      ∀ p : L.L.regular, P.value p.val.val ∉ K →
        S.cI p ⊤ (S.top f) = 0 ∧ S.cIE (M.tests.eval p.val) f = 0 := by
    obtain ⟨K, hk, ok⟩ := ho ⊤ (S.top f)
    obtain ⟨U, hu, eu⟩ := he f
    refine ⟨K ∪ U, hk.union hu, fun p hp => ⟨ok p (fun h => hp (Or.inl h)), ?_⟩⟩
    obtain ⟨d, hd, hs⟩ := hl.2 p
    rw [← hd]
    exact eu _ (Set.disjoint_singleton_left.mpr (fun h => hp (Or.inr h))) d hs
  refine ⟨ho, ?_, both, ?_⟩
  · intro f
    obtain ⟨K, hk, hf⟩ := he f
    refine ⟨K, hk, ?_⟩
    intro W hw h δ hδ hs
    obtain ⟨d, rfl, hd⟩ := hl.1 W hw δ hδ hs
    exact hf W h d hd
  · intro Y Z _ _ A B b hc hb f _
    obtain ⟨K, hk, hf⟩ := both f
    refine ⟨b ⁻¹' K, hc K hk, ?_⟩
    intro i hi hn
    let p : L.L.regular := ⟨i, hi⟩
    have h : P.value p.val.val ∉ K := by
      rw [← hb p]
      exact hn
    obtain ⟨h₁, h₂⟩ := hf p h
    change regularRow C f p = _
    rw [links sourceStabilityLaws CompactSystem.link LinkExpansion.endoscopicLink
      LinkPair.weightedDifference OrbitalChart.compactClass S p f, h₁, h₂, sub_zero, zero_add]

end Langlands.Stabilization.Local.Twisted
