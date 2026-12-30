import Langlands.Topology.CompactOpen.NeighborhoodBasis
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.Basic

/-! # Invariant clopens on an open part of a group action -/

noncomputable section
open Filter Topology MulAction TopologicalSpace

namespace Langlands.HarmonicAnalysis.Distribution

universe u v

/-- An invariant open part on which a continuous family of Boolean coordinates
separates the orbits. -/
def OrbitSeparationStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    (X : Type v) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    (∀ x : X, IsLocallyClosed (orbit G x)) →
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ Nonempty V ∧
      ∃ (ι : Type v) (q : V → ι → Bool), Continuous q ∧
        (∀ g : G, ∀ x : V, q (g • x) = q x) ∧
        ∀ x y : V, q x = q y → y ∈ orbit G x

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {X : Type v} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

omit [NonarchimedeanGroup G] in
private theorem closed_returns (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    IsClosed {x : X | ∃ k : K, k.val • x = g • x} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C := {p : X × K | p.2.val • p.1 = g • p.1}
  have hc : IsClosed C := isClosed_eq
    ((continuous_subtype_val.comp continuous_snd).smul continuous_fst)
    (continuous_const.smul continuous_fst)
  convert isClosedMap_fst_of_compactSpace C hc using 1
  ext x
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(x,k), hk, rfl⟩
  · rintro ⟨⟨y,k⟩, hk, rfl⟩
    exact ⟨k, hk⟩

variable [SigmaCompactSpace G]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]

private theorem exists_returns [Nonempty X] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (horb : ∀ x : X, IsLocallyClosed (orbit G x)) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧
      ∀ x ∈ W, ∀ g : G, g • x ∈ W → ∃ k : K, k.val • x = g • x := by
  obtain ⟨B, hB, hcB, hb⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  let : Countable B := hcB.to_subtype
  let C (b : B) : Set X := b.val ∩ ⋂ g : G,
    ((fun x : X => g • x) ⁻¹' b.val)ᶜ ∪ {x | ∃ k : K, k.val • x = g • x}
  have hC (b : B) : IsClosed (C b) := by
    have hcl : IsClopen b.val := hB b.property
    exact hcl.isClosed.inter (isClosed_iInter fun g =>
      (hcl.isOpen.preimage (continuous_const.smul continuous_id)).isClosed_compl.union
        (closed_returns K hK g))
  have hcover : ⋃ b : B, C b = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    let : LocallyCompactSpace (orbit G x) := (horb x).locallyCompactSpace
    let : ContinuousSMul G (orbit G x) :=
      IsInducing.subtypeVal.continuousSMul continuous_id rfl
    let x' : orbit G x := ⟨x, mem_orbit_self x⟩
    obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp
      (isOpenMap_smul_of_sigmaCompact (G := G) x' _ K.isOpen)
    have hxU : x' ∈ Subtype.val ⁻¹' U := by
      rw [heq]
      exact ⟨1, K.one_mem, one_smul _ _⟩
    obtain ⟨b, hbB, hxb, hbU⟩ := hb.mem_nhds_iff.mp (hU.mem_nhds (show x ∈ U from hxU))
    refine Set.mem_iUnion.mpr ⟨⟨b,hbB⟩, hxb, Set.mem_iInter.mpr fun g => ?_⟩
    by_cases hg : g • x ∈ b
    · have hmem : g • x' ∈ Subtype.val ⁻¹' U := hbU hg
      rw [heq] at hmem
      obtain ⟨k, hk, he⟩ := hmem
      exact Or.inr ⟨⟨k,hk⟩, congrArg Subtype.val he⟩
    · exact Or.inl hg
  obtain ⟨b, hne⟩ := nonempty_interior_of_iUnion_of_closed hC hcover
  refine ⟨_, isOpen_interior, hne, fun x hx g hg => ?_⟩
  exact (Set.mem_iInter.mp (interior_subset hx).2 g).resolve_left
    (fun hn => hn (interior_subset hg).1)

/-- A region with compact returns yields enough clopens on its saturation. -/
theorem orbitSeparation : OrbitSeparationStatement.{u,v} := by
  intro G _ _ _ _ _ X _ _ _ _ _ _ _ _ horb
  obtain ⟨K, hK, -⟩ := Langlands.compactOpenSubgroupBasis G _ Filter.univ_mem
  obtain ⟨W, hW, ⟨w, hw⟩, hret⟩ := exists_returns K hK horb
  let sat (A : Set X) := {x : X | (orbit G x ∩ A).Nonempty}
  have hsat (A : Set X) (x : X) (g : G) : g • x ∈ sat A ↔ x ∈ sat A := by
    change (orbit G (g • x) ∩ A).Nonempty ↔ _
    rw [orbit_smul]
    rfl
  have hop (A : Set X) (ha : IsOpen A) : IsOpen (sat A) := by
    have heq : sat A = ⋃ g : G, (fun x : X => g • x) ⁻¹' A := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨y, ⟨g,rfl⟩, hy⟩
        exact ⟨g,hy⟩
      · rintro ⟨g,hg⟩
        exact ⟨_, ⟨g,rfl⟩, hg⟩
    rw [heq]
    exact isOpen_iUnion fun g => ha.preimage (continuous_const.smul continuous_id)
  let V : SubMulAction G X := ⟨sat W, fun g x hx => (hsat W x g).mpr hx⟩
  let ι := {A : Set X // IsOpen A ∧ IsCompact A ∧ A ⊆ W}
  let D (a : ι) : Set V := Subtype.val ⁻¹' sat a.val
  have hcl (a : ι) : IsClopen (D a) := by
    refine ⟨isOpen_compl_iff.mp ?_, (hop _ a.property.1).preimage continuous_subtype_val⟩
    let C := (fun p : G × X => p.1⁻¹ • p.2) '' ((K : Set G) ×ˢ a.val)
    have hC : IsClosed C := ((hK.prod a.property.2.1).image
      (continuous_fst.inv.smul continuous_snd)).isClosed
    have heq : (D a)ᶜ = Subtype.val ⁻¹' sat (W \ C) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, ⟨g, rfl⟩, hy⟩ := x.property
        refine ⟨_, ⟨g, rfl⟩, hy, ?_⟩
        rintro ⟨⟨k,z⟩, ⟨-,hz⟩, he⟩
        apply hx
        exact (hsat a.val x.val g).mp ⟨z, ⟨k, by
          change k⁻¹ • z = g • x.val at he
          rw [← he]
          exact smul_inv_smul k z⟩, hz⟩
      · rintro ⟨y, ⟨g,rfl⟩, hy, hn⟩ hx
        obtain ⟨z, ⟨t,rfl⟩, hz⟩ := (hsat a.val x.val g).mpr hx
        obtain ⟨k,hk⟩ := hret _ hy t (a.property.2.2 hz)
        apply hn
        exact ⟨(k.val, _), ⟨k.property, hz⟩, by
          change k.val⁻¹ • (t • (g • x.val)) = _
          rw [← hk, inv_smul_smul]⟩
    rw [heq]
    exact (hop _ (hW.sdiff hC)).preimage continuous_subtype_val
  let q (x : V) (a : ι) := (D a).boolIndicator x
  refine ⟨V, hop W hW, ⟨⟨w,w,mem_orbit_self w,hw⟩⟩, ι, q,
    continuous_pi fun a => (continuous_boolIndicator_iff_isClopen _).mpr (hcl a), ?_, ?_⟩
  · intro g x
    funext a
    have he : g • x ∈ D a ↔ x ∈ D a := hsat a.val x.val g
    by_cases hx : x ∈ D a
    · exact ((D a).mem_iff_boolIndicator _ |>.mp (he.mpr hx)).trans
        (((D a).mem_iff_boolIndicator _).mp hx).symm
    · exact ((D a).notMem_iff_boolIndicator _ |>.mp (mt he.mp hx)).trans
        (((D a).notMem_iff_boolIndicator _).mp hx).symm
  · intro x y hxy
    apply SubMulAction.mem_orbit_subMul_iff.mpr
    by_contra hn
    obtain ⟨z, hz, hzW⟩ := x.property
    obtain ⟨t, ht, htW⟩ := y.property
    let C := (fun g : G => g • t) '' (K : Set G)
    have hC : IsClosed C := (hK.image (continuous_id.smul continuous_const)).isClosed
    have hnz : z ∉ C := by
      rintro ⟨k, -, rfl⟩
      apply hn
      rw [← orbit_eq_iff.mpr hz, orbit_smul, orbit_eq_iff.mpr ht]
      exact mem_orbit_self _
    obtain ⟨A, hAc, hA, hzA, hsub⟩ := exists_compact_clopen
      ((hW.sdiff hC).mem_nhds (show z ∈ W \ C from ⟨hzW,hnz⟩))
    let a : ι := ⟨A, hA.isOpen, hAc, hsub.trans Set.sdiff_subset⟩
    have hxa : x ∈ D a := ⟨z,hz,hzA⟩
    have hya : y ∈ D a := (Set.mem_iff_boolIndicator _ _).mpr
      ((congrFun hxy a).symm.trans ((Set.mem_iff_boolIndicator _ _).mp hxa))
    have htA : t ∈ sat A := by
      change (orbit G t ∩ A).Nonempty
      rw [orbit_eq_iff.mpr ht]
      exact hya
    obtain ⟨u, ⟨g,rfl⟩, hu⟩ := htA
    obtain ⟨k,hk⟩ := hret t htW g (hsub hu).1
    exact (hsub hu).2 ⟨_, k.property,hk⟩

end Langlands.HarmonicAnalysis.Distribution
