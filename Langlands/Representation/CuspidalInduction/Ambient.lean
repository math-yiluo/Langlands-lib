import Langlands.Representation.CuspidalInduction.FactorSpaces
/-! Ordered images of radical factors on the full representation space agree
with parahoric restriction on the representation of the compact subgroup. -/
noncomputable section
namespace CuspidalInduction.Factors
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type v} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    (smooth : IsSmooth π) (K : Subgroup G) [CompactSpace K]

def restricted (smooth : IsSmooth π) : SmoothRep.{uk,u,v} κ K :=
  SmoothRep.of (π.comp K.subtype) (isSmooth_comp K.subtype continuous_subtype_val smooth)

variable [T2Space G] [TotallyDisconnectedSpace G] (units : InvertibleProOrder κ K)

def compact (smooth : IsSmooth π) : OrbitGroup π :=
  OrbitGroup.ofCompact smooth K (isCompact_iff_compactSpace.mpr inferInstance) units

def radical (smooth : IsSmooth π) (U : Subgroup K) : OrbitGroup π :=
  (compact K units smooth).part (U.map K.subtype) (Subgroup.map_subtype_le U)

theorem mean {Z : Type (max u uk)} [AddCommGroup Z] [Module κ Z]
    {σ : Representation κ G Z} (sm : IsSmooth σ) (U : Subgroup K) (x : Z) :
    (radical K units sm U).avg x = avg units (restricted K sm) U x := by
  let A := radical K units sm U
  let N := restricted K sm
  have h : avg units N U (A.avg x) = A.avg x := by
    apply avg_id
    intro u hu
    exact A.left (g := u.val) (Subgroup.mem_map_of_mem K.subtype hu) _
  have k : avg units N U (A.avg x) = avg units N U x := by
    apply A.test
    rintro _ ⟨u,hu,rfl⟩
    exact avg_apply units N U hu _
  exact h.symm.trans k

def inSubgroup (smooth : IsSmooth π) (U Q : Subgroup K) : Factors π where
  K := K
  U := radical K units smooth U
  Q := radical K units smooth Q
  left := Subgroup.map_subtype_le U
  right := Subgroup.map_subtype_le Q

theorem range_eq {Z : Type (max u uk)} [AddCommGroup Z] [Module κ Z]
    {σ : Representation κ G Z} (sm : IsSmooth σ) (U Q : Subgroup K) :
    (inSubgroup K units sm U Q).image = LinearMap.range
      ((avg units (restricted K sm) U).comp (avg units (restricted K sm) Q)) := by
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro x
  change (radical K units sm U).avg ((radical K units sm Q).avg x) =
    avg units (restricted K sm) U (avg units (restricted K sm) Q x)
  rw [mean,mean]

omit [IsTopologicalGroup G] [CompactSpace K] [T2Space G] [TotallyDisconnectedSpace G] in
theorem hull_eq (W : Submodule κ V) :
    hull π K W = hull (restricted K smooth).representation ⊤ W := by
  apply le_antisymm
  · refine hull.minimal _ _ _ (hull.contains _ _ _) ?_
    intro g hg x hx
    exact hull.stable (π.comp K.subtype) ⊤ W (⟨g,hg⟩ : K) (Subgroup.mem_top _) _ hx
  · refine hull.minimal _ _ _ (hull.contains _ _ _) ?_
    intro g _ x hx
    exact hull.stable π K W g.val g.property _ hx

section
variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] (hL : InvertibleProOrder κ L)
    {ι : L →* K} (D : Parahoric.Pair ι)

include hL in
theorem space_eq {W : Type (max u uk)} [AddCommGroup W] [Module κ W] {ρ : Representation κ G W}
    (s : IsSmooth ρ) (p : D.IsProduct) :
    (inSubgroup K units s D.U D.V).space = Components.purePart D units (restricted K s) := by
  rw [Components.formula D units hL p, space, range_eq]
  exact hull_eq s K _
end

end CuspidalInduction.Factors
