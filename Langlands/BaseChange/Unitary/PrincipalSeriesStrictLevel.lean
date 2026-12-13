import Langlands.BaseChange.Unitary.PrincipalSeriesOpenCell
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixInversions
import Langlands.BaseChange.Unitary.SimilitudeRootDataLevels
import Langlands.Representation.Jacquet.StableImageCompletion

/-! # Contraction and open cells from a strict Iwahori filtration -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries Langlands.Group.RelativeWeyl

namespace PrincipalSeries.BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- A level inside the given compact open subgroup admitting both Iwahori contraction
and a strict filtration for the same torus element. -/
def HasStrictLevel (B : BorelData G) : Prop :=
  ∃ (I : OpenSubgroup G) (t : G), I ≤ B.level.openSubgroup ∧
    Jacquet.IsIwahoriContraction I B.borel.U B.borel.M B.opposite t ∧
    Nonempty (Jacquet.StrictIwahoriFiltration I.toSubgroup B.borel.U B.borel.M B.opposite t
      (MulEquiv.refl G))

theorem HasStrictLevel.contractsRadical [IsTopologicalGroup G] (h : B.HasStrictLevel) :
    B.ContractsRadical := by
  obtain ⟨I,t,_,ht,⟨F⟩⟩ := h
  intro C hC hU J
  obtain ⟨b,hb⟩ := ht.exists_uniform_exhaust B.borel.normalizes C hC hU
  obtain ⟨j,hj⟩ := F.cofinal J J.mem_nhds_one
  refine ⟨⟨t ^ (j+b), pow_mem ht.mem_levi _⟩, fun x hx => hj ?_⟩
  have hn (r : ℕ) : t ^ r * x * (t ^ r)⁻¹ ∈ B.borel.U :=
    (Subgroup.mem_normalizer_iff.mp (pow_mem (B.borel.normalizes ht.mem_levi) r) x).mp (hU hx)
  change t ^ (j+b) * x * (t ^ (j+b))⁻¹ ∈ F.level j
  clear hj
  induction j with
  | zero => rw [F.level_zero, zero_add]; exact hb _ hx
  | succ j ih =>
    rw [show t ^ (j+1+b) * x * (t ^ (j+1+b))⁻¹ = t * (t ^ (j+b) * x * (t ^ (j+b))⁻¹) * t⁻¹ by
      rw [show j+1+b = (j+b)+1 by omega, pow_succ']; group]
    exact F.upper j _ ⟨ih,hn _⟩

theorem HasStrictLevel.hasCellNeighborhood (h : B.HasStrictLevel)
    (x : normalizer B.borel.M) (hx : ∀ l ∈ B.opposite, x.val⁻¹ * l * x.val ∈ B.borel.P) :
    B.HasCellNeighborhood x := by
  obtain ⟨I,t,hI,ht,_⟩ := h
  refine ⟨I, fun k hk => ?_⟩
  obtain ⟨l,hl,m,hm,u,hu,rfl⟩ := ht.factor _ hk
  refine ⟨_, mul_mem (hx _ hl.2) (B.borel.M_le_P (B.leviConj x ⟨m,hm.2⟩).property),
    u,hu.2,hI hu.1,?_⟩
  rw [leviConj_apply]
  change x.val⁻¹ * (l * m * u) = x.val⁻¹ * l * x.val * (x.val⁻¹ * m * x.val) * (x.val⁻¹ * u)
  group

end PrincipalSeries.BorelData

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

theorem hasStrictLevel (h2 : IsUnit (2 : S)) {T : TorusCoordinates C.principalSeriesBorel}
    {R : RootData T} (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none) :
    C.principalSeriesBorel.HasStrictLevel := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    obtain ⟨a,ha⟩ := (C.fullMatrixChart h2).exists_regularPositive (R := R) (P := none) hR
    let t := T.atUniformizer a
    have ht : IsRegularTorusPoint R t := by
      unfold IsRegularTorusPoint t TorusCoordinates.atUniformizer
      rw [T.valuation_uniformizer]
      exact ha
    have hr := IsRegularFor.mono C (E := fun _ _ _ => True) (fun w i j _ => C.blockEntries_none w i j)
      (C.isRegularFor_of_hasMatrixRootData hR (fun _ hk => hk) ht)
    have he := C.isElementaryTraceLevel_self t.property hr
    refine ⟨_, _, he.le, he.contraction, ?_⟩
    have F := C.strictIwahoriFiltration (ι := MonoidHom.id C.G) (E := fun _ _ _ => True)
      Topology.IsClosedEmbedding.id (fun _ _ _ _ _ hE => absurd trivial hE) (fun _ _ _ _ => trivial)
      (fun _ l d u _ _ _ _ => ⟨⟨l,rfl⟩,⟨d,rfl⟩,⟨u,rfl⟩⟩) (t := t.val) t.property hr
    exact ⟨F⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem hasStrictLevel_standardLevi (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    {T : TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)} {R : RootData T}
    (hR : C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P)) :
    (C.standardLeviPrincipalSeriesBorel P).HasStrictLevel := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    obtain ⟨a,ha⟩ := (C.leviMatrixChart h2 P).exists_regularPositive (R := R) (P := some P) hR
    let t := T.atUniformizer a
    have ht : IsRegularTorusPoint R t := by
      unfold IsRegularTorusPoint t TorusCoordinates.atUniformizer
      rw [T.valuation_uniformizer]
      exact ha
    have hr := IsRegularFor.mono C (E := C.leviEntries P)
      (fun w i j h => (C.blockEntries_some P w i j).mpr h)
      (C.isRegularFor_of_hasMatrixRootData hR (fun _ hk => hk) ht)
    have he := C.isElementaryTraceLevel_standardLevi P (C.standardLeviPrincipalSeriesBorel P).level
      rfl (t := t.val) t.property hr
    refine ⟨_, _, he.le, he.contraction, ?_⟩
    exact ⟨C.strictIwahoriFiltration (C.isClosedEmbedding_standardLevi_subtype P)
      (C.isEntrySupported_standardLevi P) (C.leviEntries_symm P)
      (C.isFactorClosed_standardLevi P) (t := t.val) t.property hr⟩

end SimilitudeModel
end Langlands.BaseChange.Unitary
