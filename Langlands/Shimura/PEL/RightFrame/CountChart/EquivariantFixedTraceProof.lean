import Langlands.Shimura.PEL.RightFrame.CountChart.EquivariantFixedTraceStatement
import Langlands.Covering.KazhdanPatterson.KPFixedLevelInduction
import Langlands.LinearAlgebra.PositiveTraceForms
import Langlands.Representation.Smooth.FixedVectors.OrderProof
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Transfer of trace identities to equivariant endomorphisms -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open LevelHecke KazhdanPatterson SmoothRep

universe w

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Trace additivity for a raw Hecke operator composed with endomorphisms of
an exact sequence. Only the middle representation needs explicit admissibility. -/
theorem trace_heckeOperator_comp_fixedVectorsMap_add (J : CompactOpenLevel G) (g : G)
    {A B C : SmoothRep.{0,0,0} ℂ G} (hB : B.IsAdmissible)
    (i : A.representation.IntertwiningMap B.representation)
    (p : B.representation.IntertwiningMap C.representation)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (he : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap)
    (u : A.representation.IntertwiningMap A.representation)
    (v : B.representation.IntertwiningMap B.representation)
    (z : C.representation.IntertwiningMap C.representation)
    (hui : ∀ x, v (i x) = i (u x)) (hpz : ∀ x, p (v x) = z (p x)) :
    LinearMap.trace ℂ _ ((heckeOperator B.representation J J g).comp (fixedVectorsMap v J.subgroup)) =
      LinearMap.trace ℂ _ ((heckeOperator A.representation J J g).comp (fixedVectorsMap u J.subgroup)) +
      LinearMap.trace ℂ _ ((heckeOperator C.representation J J g).comp (fixedVectorsMap z J.subgroup)) := by
  let f := fixedVectorsMap i J.subgroup
  let q := fixedVectorsMap p J.subgroup
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have hq : Function.Surjective q := Compact.fixedVectorSurjectivity G B C _ _ B.isSmooth
    C.isSmooth J.openSubgroup J.isCompact p hp
  have hfg : LinearMap.range f = LinearMap.ker q := by
    ext x
    exact (fixedVectorMap_exact i p hi he J.subgroup x).symm
  let := hB.2 J.openSubgroup
  let := Module.Finite.of_injective f hf
  let := Module.Finite.of_surjective q hq
  apply PositiveTraceForms.trace_eq_add_of_exact f q hf hq hfg
  · have hu : (fixedVectorsMap v J.subgroup).comp f = f.comp (fixedVectorsMap u J.subgroup) :=
      LinearMap.ext fun x => Subtype.ext (hui x.val)
    rw [LinearMap.comp_assoc, hu, ← LinearMap.comp_assoc, ← fixedVectorsMap_heckeOperator,
      LinearMap.comp_assoc]
  · have hz : q.comp (fixedVectorsMap v J.subgroup) = (fixedVectorsMap z J.subgroup).comp q :=
      LinearMap.ext fun x => Subtype.ext (hpz x.val)
    rw [← LinearMap.comp_assoc, fixedVectorsMap_heckeOperator, LinearMap.comp_assoc, hz,
      LinearMap.comp_assoc]

variable (I K : CompactOpenLevel G)

private theorem compactOpen_cofinal (I : CompactOpenLevel G) (H : OpenSubgroup G) :
    ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ H :=
  ⟨I.openSubgroup ⊓ H, I.isCompact.inter_right H.isClosed, inf_le_right⟩

private def Transfers (V : SmoothRep.{0,0,0} ℂ G)
    (u : V.representation.IntertwiningMap V.representation) : Prop :=
  ∃ S : Set (IrreducibleAdmissibleRep.{0,0,0} (k := ℂ) (G := G)), S.Finite ∧
  ∀ {ι : Type} (t : ι → G) (a : ι →₀ ℂ),
    (∀ π ∈ S, (Module.finrank ℂ (fixedVectors π.obj.representation K.subgroup) : ℂ) =
      ∑ d ∈ a.support, a d * LinearMap.trace ℂ _ (heckeOperator π.obj.representation I I (t d))) →
    LinearMap.trace ℂ _ (fixedVectorsMap u K.subgroup) =
      ∑ d ∈ a.support, a d * LinearMap.trace ℂ _
        ((heckeOperator V.representation I I (t d)).comp (fixedVectorsMap u I.subgroup))

private theorem transfers_extension (V : SmoothRep.{0,0,0} ℂ G) (hV : V.IsAdmissible)
    (N : Subrepresentation V.representation)
    (u : V.representation.IntertwiningMap V.representation)
    (v : (V.subrepresentation N).representation.IntertwiningMap (V.subrepresentation N).representation)
    (z : (V.quotient N).representation.IntertwiningMap (V.quotient N).representation)
    (hi : ∀ x, u (hom (V.subtype N) x) = hom (V.subtype N) (v x))
    (hq : ∀ x, hom (V.mkQ N) (u x) = z (hom (V.mkQ N) x))
    (hv : Transfers I K _ v) (hz : Transfers I K _ z) : Transfers I K V u := by
  have he : LinearMap.range (hom (V.subtype N)).toLinearMap =
      LinearMap.ker (hom (V.mkQ N)).toLinearMap := by
    change LinearMap.range N.toSubmodule.subtype = LinearMap.ker N.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  have hadd := fun (J : CompactOpenLevel G) (g : G) =>
    trace_heckeOperator_comp_fixedVectorsMap_add J g hV (hom (V.subtype N)) (hom (V.mkQ N))
      (V.subtype_injective N) (V.mkQ_surjective N) he v u z hi hq
  have hK := hadd K 1
  simp only [heckeOperator_self, LinearMap.id_comp] at hK
  obtain ⟨S, hS, hs⟩ := hv
  obtain ⟨T, hT, ht⟩ := hz
  refine ⟨S ∪ T, hS.union hT, ?_⟩
  intro ι t a ha
  rw [hK, hs t a (fun π hπ => ha π (Or.inl hπ)), ht t a (fun π hπ => ha π (Or.inr hπ)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by rw [hadd I (t d), mul_add]

variable (hIK : I.subgroup ≤ K.subgroup)

include hIK in
private theorem transfers_zero (V : SmoothRep.{0,0,0} ℂ G) (hV : V.IsAdmissible)
    (h0 : kpLevelDimension I.openSubgroup V = 0)
    (u : V.representation.IntertwiningMap V.representation) : Transfers I K V u := by
  let := hV.2 I.openSubgroup
  have : Subsingleton (fixedVectors V.representation I.subgroup) := Module.finrank_zero_iff.mp h0
  have : Subsingleton (fixedVectors V.representation K.subgroup) :=
    Function.Injective.subsingleton (Submodule.inclusion_injective
      (fixedVectors_antitone V.representation hIK))
  refine ⟨∅, Set.finite_empty, ?_⟩
  intro ι t a _
  rw [Subsingleton.elim (fixedVectorsMap u K.subgroup) 0, map_zero]
  symm
  apply Finset.sum_eq_zero
  intro d _
  rw [Subsingleton.elim (fixedVectorsMap u I.subgroup) 0, LinearMap.comp_zero, map_zero, mul_zero]

include hIK in
private theorem transfers_scalar (V : SmoothRep.{0,0,0} ℂ G) (hV : V.IsAdmissible) (c : ℂ) :
    Transfers I K V (c • Representation.IntertwiningMap.id V.representation) := by
  refine kpFixedLevelInduction I.openSubgroup I.isCompact (compactOpen_cofinal I) V
    (fun A => Transfers I K A (c • Representation.IntertwiningMap.id A.representation))
    (fun A hA h0 => transfers_zero I K hIK A hA h0 _) ?_ ?_ hV
  · intro A hA hIr
    let π : IrreducibleAdmissibleRep.{0,0,0} (k := ℂ) (G := G) := ⟨A, hIr, hA⟩
    refine ⟨{π}, Set.finite_singleton π, ?_⟩
    intro ι t a ha
    have h := ha π (Set.mem_singleton π)
    have hmap (J : CompactOpenLevel G) :
        fixedVectorsMap (c • Representation.IntertwiningMap.id A.representation) J.subgroup =
          c • LinearMap.id := rfl
    let := hA.2 K.openSubgroup
    rw [hmap, hmap, map_smul, smul_eq_mul,
      LinearMap.trace_id, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul, mul_left_comm]
  · intro A hA N hN hQ
    exact transfers_extension I K A hA N _
      (c • Representation.IntertwiningMap.id (A.subrepresentation N).representation)
      (c • Representation.IntertwiningMap.id (A.quotient N).representation) (fun _ => rfl)
      (fun x => map_smul (hom (A.mkQ N)) c x) hN hQ

/-- A nonzero fixed space detects a full eigensubrepresentation. The quotient
carries the descended endomorphism and has smaller fixed dimension. -/
private theorem exists_scalar_subrepresentation (V : SmoothRep.{0,0,0} ℂ G) (hV : V.IsAdmissible)
    (u : V.representation.IntertwiningMap V.representation)
    (hn : kpLevelDimension I.openSubgroup V ≠ 0) :
    ∃ (N : Subrepresentation V.representation) (c : ℂ)
      (z : (V.quotient N).representation.IntertwiningMap (V.quotient N).representation),
      (∀ x ∈ N.toSubmodule, u x = c • x) ∧
      (∀ x, hom (V.mkQ N) (u x) = z (hom (V.mkQ N) x)) ∧
      kpLevelDimension I.openSubgroup (V.quotient N) < kpLevelDimension I.openSubgroup V := by
  let := hV.2 I.openSubgroup
  have : Nontrivial (fixedVectors V.representation I.subgroup) :=
    Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (fixedVectorsMap u I.subgroup)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  let N := (u - c • Representation.IntertwiningMap.id V.representation).ker
  have hN (v : V) : v ∈ N.toSubmodule ↔ u v = c • v := by
    change u v - c • v = 0 ↔ _
    exact sub_eq_zero
  have hstable : N.toSubmodule ≤ N.toSubmodule.comap u.toLinearMap := by
    intro v hv
    change u v ∈ N.toSubmodule
    rw [(hN v).mp hv]
    exact N.toSubmodule.smul_mem c hv
  let z : (V.quotient N).representation.IntertwiningMap (V.quotient N).representation :=
    { toLinearMap := N.toSubmodule.mapQ N.toSubmodule u.toLinearMap hstable
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro v
        obtain ⟨v, rfl⟩ := V.mkQ_surjective N v
        exact congrArg N.toSubmodule.mkQ (u.isIntertwining _ _ g v) }
  refine ⟨N, c, z, fun v => (hN v).mp, fun _ => rfl, ?_⟩
  have hxN : x.val ∈ N.toSubmodule := (hN x.val).mpr (congrArg Subtype.val hx.apply_eq_smul)
  let y : V.subrepresentation N := ⟨x.val, hxN⟩
  have hy : y ∈ fixedVectors (V.subrepresentation N).representation I.subgroup :=
    fun k => Subtype.ext (x.property k)
  have hpos : 0 < kpLevelDimension I.openSubgroup (V.subrepresentation N) := by
    let := (kpLevel_admissible (compactOpen_cofinal I) V hV N).1.2 I.openSubgroup
    have hy0 : y ≠ 0 := fun h => hx.2 (Subtype.ext (congrArg (hom (V.subtype N)) h))
    have : Nontrivial (fixedVectors (V.subrepresentation N).representation I.subgroup) :=
      ⟨⟨⟨y, hy⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  rw [kpLevelDimension_add I.openSubgroup I.isCompact V hV N]
  exact Nat.lt_add_of_pos_left hpos

include hIK in
/-- A finite set of irreducible competitors for one equivariant endomorphism,
uniform in all labels and coefficients of the trace relation. -/
theorem exists_equivariantFixedTrace (V : SmoothRep.{0,0,0} ℂ G) (hV : V.IsAdmissible)
    (u : V.representation.IntertwiningMap V.representation) :
    ∃ S : Set (IrreducibleAdmissibleRep.{0,0,0} (k := ℂ) (G := G)), S.Finite ∧
    ∀ {ι : Type} (t : ι → G) (a : ι →₀ ℂ),
      (∀ π ∈ S, (Module.finrank ℂ (fixedVectors π.obj.representation K.subgroup) : ℂ) =
        ∑ d ∈ a.support, a d * LinearMap.trace ℂ _ (heckeOperator π.obj.representation I I (t d))) →
      LinearMap.trace ℂ _ (fixedVectorsMap u K.subgroup) =
        ∑ d ∈ a.support, a d * LinearMap.trace ℂ _
          ((heckeOperator V.representation I I (t d)).comp (fixedVectorsMap u I.subgroup)) := by
  change Transfers I K V u
  induction hn : kpLevelDimension I.openSubgroup V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h0 : kpLevelDimension I.openSubgroup V = 0
    · exact transfers_zero I K hIK V hV h0 u
    obtain ⟨N, c, z, heig, hz, hlt⟩ := exists_scalar_subrepresentation I V hV u h0
    obtain ⟨hN, hQ⟩ := kpLevel_admissible (compactOpen_cofinal I) V hV N
    rw [hn] at hlt
    exact transfers_extension I K V hV N u
      (c • Representation.IntertwiningMap.id (V.subrepresentation N).representation) z
      (fun x => heig x.val x.property) hz (transfers_scalar I K hIK _ hN c)
      (ih _ hlt _ hQ z rfl)

/-- One set of irreducible competitors works for the entire finite family. -/
theorem equivariantFixedTrace : EquivariantFixedTraceStatement.{w} := by
  intro G _ _ _ I K hIK J s V hV u
  choose S hS h using fun j => exists_equivariantFixedTrace I K hIK (V j) (hV j) (u j)
  refine ⟨⋃ j ∈ (s : Set J), S j, s.finite_toSet.biUnion fun j _ => hS j, ?_⟩
  intro ι t a ha j hj
  exact h j t a fun π hπ => ha π (Set.mem_biUnion hj hπ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
