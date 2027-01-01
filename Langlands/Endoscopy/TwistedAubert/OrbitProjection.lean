import Langlands.Endoscopy.TwistedAubert.OrbitRegrouping
import Langlands.Representation.Smooth.Transfer.SubquotientProof

/-! # Orbit matching after pointwise projection -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.OrbitRegrouping
open Induction Geometric
set_option backward.isDefEq.respectTransparency.types false
universe u v a b
variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {P Q : Subgroup G} {w : G}
    {V : Type a} [AddCommGroup V] [Module ℂ V]
    {W : Type b} [AddCommGroup W] [Module ℂ W]

/-- A smooth section whose values belong to the image of an intertwiner lifts
as a smooth section of its source. -/
theorem lift_range [LocallyCompactSpace G] [T2Space G] (hp : IsClosed (P : Set G))
    {σ : Representation ℂ P V} {τ : Representation ℂ P W}
    (hσ : IsSmooth σ) (π : σ.IntertwiningMap τ) (f : SmoothFunctions P τ)
    (hf : ∀ g, ∃ v, π v = eval P τ f g) :
    ∃ F : SmoothFunctions P σ, ∀ g, π (eval P σ F g) = eval P τ f g := by
  let q : σ.IntertwiningMap π.range.toRepresentation :=
    { toLinearMap := π.toLinearMap.rangeRestrict
      isIntertwining' := by
        intro p
        ext v
        exact Representation.IntertwiningMap.isIntertwining σ τ π p v }
  have hq : Function.Surjective q := LinearMap.surjective_rangeRestrict _
  obtain ⟨K,hK⟩ := f.property
  let f' : SmoothFunctions P π.range.toRepresentation := smoothFunctionOf P _
    (fun g => ⟨eval P τ f g,hf g⟩) (fun p g => Subtype.ext (eval_covariant P τ f p g)) K
    (fun k g => Subtype.ext (congrArg (fun F : EquivariantFunctions P τ => F.val g) (hK k)))
  obtain ⟨F,hF⟩ := smoothInductionSurjectivity G
    (fun U => compactOpenSubgroupBasis G U (U.isOpen.mem_nhds U.one_mem)) P hp _ _
    σ _ hσ (isSmooth_of_surjective q hq hσ) q hq f'
  exact ⟨F,fun g => congrArg (fun z => (eval P π.range.toRepresentation z g).val) hF⟩

variable (X : Induction.SmoothRep.{0,u,v} ℂ P) {τ : Representation ℂ P V}
    {ν : Representation ℂ Q W}

/-- Each value of the outer section admits a representative supported in `U`. -/
def Values (π : SmoothFunctions P X.obj.ρ →ₗ[ℂ] W)
    (U : Set (Induction.LeftQuotient P)) (f : SmoothFunctions Q ν) : Prop :=
  ∀ g, ∃ y : SmoothFunctions P X.obj.ρ,
    (∀ x, eval P X.obj.ρ y x ≠ 0 → quotientMap P x ∈ U) ∧ π y = eval Q ν f g

/-- Project the underlying vectors of the upper support subrepresentation. -/
def project (t : OpenOrbitSupportPair P Q w)
    (π : SmoothFunctions P X.obj.ρ →ₗ[ℂ] W)
    (hπ : ∀ (q : Q) y, ν q (π y) = π (smoothInduced P X.obj.ρ q.val y)) :
    (upper t X).IntertwiningMap ν where
  toLinearMap := π.comp ((rawSmoothSupportSubfunctor P Q t.upper t.upper_invariant).obj
    X.obj).toSubmodule.subtype
  isIntertwining' q := LinearMap.ext fun y => (hπ q y.val).symm

variable [LocallyCompactSpace G] [CompactSpace (Induction.LeftQuotient P)]
    [SigmaCompactSpace G] [T2Space G]
    (hp : IsClosed (P : Set G)) (hq : IsClosed (Q : Set G))
    (s : OpenOrbitSupportPair P P w) (t : OpenOrbitSupportPair P Q w)
    (π : SmoothFunctions P X.obj.ρ →ₗ[ℂ] V)
    (hπ : ∀ (p : P) y, τ p (π y) = π (smoothInduced P X.obj.ρ p.val y))

include hp hq hπ in
/-- A section with values in the upper image agrees modulo the lower image
with a transition from the larger subgroup, under pointwise compatibility of
the two projections. -/
theorem reduce (hle : P ≤ Q) (hs : ∀ r : orbitStabilizer P Q w, (r.val : G) ∈ P)
    (ht : t.upper ⊆ s.upper)
    (π' : SmoothFunctions P X.obj.ρ →ₗ[ℂ] W)
    (hπ' : ∀ (q : Q) y, ν q (π' y) = π' (smoothInduced P X.obj.ρ q.val y))
    (M : SmoothFunctions Q ν → SmoothFunctions P τ)
    (hM : ∀ F g y, π' y = eval Q ν F g → π y = eval P τ (M F) g)
    (f : SmoothFunctions P τ) (hf : Values X π s.upper f) :
    ∃ F : SmoothFunctions Q ν, Values X π' t.upper F ∧ Values X π s.lower (f - M F) := by
  obtain ⟨a,ha⟩ := lift_range hp (upper_smooth s X) (project X s π hπ) f (by
    intro g
    obtain ⟨y,hy,he⟩ := hf g
    exact ⟨⟨y,hy⟩,he⟩)
  obtain ⟨b,hb⟩ := match_orbit hle hs hp hq s t X a
  let F := smoothInducedMap Q (project X t π' hπ') b
  refine ⟨F,fun g => ⟨(eval Q (upper t X) b g).val,(eval Q (upper t X) b g).property,rfl⟩,?_⟩
  intro g
  let x := eval P (upper s X) a g
  let y := eval Q (upper t X) b g
  have hy : y.val ∈ (rawSmoothSupportSubfunctor P P s.upper s.upper_invariant).obj X.obj :=
    fun z hz => ht (y.property z hz)
  refine ⟨@Sub.sub (SmoothFunctions P X.obj.ρ) _ x.val y.val, ?_, ?_⟩
  · apply (s.restriction_zero_iff_lower X.obj.ρ _
      (((rawSmoothSupportSubfunctor P P s.upper s.upper_invariant).obj X.obj).toSubmodule.sub_mem
        x.property hy)).mp
    intro p
    exact sub_eq_zero.mpr (hb g p).symm
  · exact (map_sub π x.val y.val).trans (congrArg₂ (· - ·)
      (show π x.val = eval P τ f g from ha g) (hM F g y.val rfl))

/-- A support pair for an orbit which is itself open. -/
def openPair (ho : IsOpen (cosetOrbit P P w)) : OpenOrbitSupportPair P P w where
  lower := ∅
  upper := cosetOrbit P P w
  lower_invariant _ _ := False.elim
  upper_invariant := cosetOrbit_right_invariant P P w
  lower_open := isOpen_empty
  upper_open := ho
  lower_subset_upper := Set.empty_subset _
  difference := Set.sdiff_empty

include hp hπ in
/-- At an open orbit one can subtract a section supported on that orbit alone. -/
theorem split_open (ho : IsOpen (cosetOrbit P P w)) (f : SmoothFunctions P τ)
    (hf : Values X π s.upper f) :
    ∃ F : SmoothFunctions P τ, Values X π (cosetOrbit P P w) F ∧ Values X π s.lower (f - F) :=
  reduce X hp hp s (openPair ho) π hπ le_rfl (fun r => r.val.property)
    s.orbit_subset_upper π hπ id (fun _ _ _ h => h) f hf

end Langlands.Endoscopy.TwistedAubert.OrbitRegrouping
