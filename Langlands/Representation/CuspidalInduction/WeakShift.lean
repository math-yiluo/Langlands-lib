import Langlands.Representation.CuspidalInduction.DepthGeometry

/-! Positive-depth minimality and (12.1). For proper parabolics the
geometric input is a displacement with ordered root factors, used at
arbitrarily small distance. For the full group no displacement is needed. -/
noncomputable section
namespace CuspidalInduction.DepthGeometry
open Langlands Filter Topology
open scoped NNReal
variable {κ G T V : Type*} [Field κ] [Group G] [TopologicalSpace G]
    [MulAction G T] [TopologicalSpace T] [AddCommGroup V] [Module κ V]
    (D : DepthGeometry G T) {r : ℝ≥0} {x : T} {P : Subgroup G}

theorem weak_as_strict (x : T) (hr : 0 < r) : ∃ s < r, D.K x s = D.J x r := by
  obtain ⟨s,sr,eq⟩ := D.left x r hr
  refine ⟨s,sr,le_antisymm ?_ (fun g h => (D.strict x s g).mpr ⟨r,sr,h⟩)⟩
  intro g h
  obtain ⟨t,st,mem⟩ := (D.strict x s g).mp h
  rcases le_total r t with rt|tr
  · exact D.weak x rt mem
  rwa [eq _ st tr] at mem

theorem weak_small (x : T) (hr : 0 < r) : ∀ᶠ y in 𝓝 x, D.J y r ≤ D.J x r := by
  obtain ⟨s,sr,eq⟩ := D.weak_as_strict x hr
  obtain ⟨t,st,tr⟩ := exists_between sr
  filter_upwards [D.across x s t st] with y h
  rw [← eq]
  exact fun g hg => h.1 ((D.strict y t g).mpr ⟨r,tr,hg⟩)

def Shift (x : T) (r : ℝ≥0) (P : Subgroup G) : Prop :=
  ∃ y, ∀ g ∈ D.J y r, ∃ a ∈ D.J x r ⊓ P, ∃ b ∈ D.K x r, a*b = g

theorem shift_top (x : T) (r : ℝ≥0) : D.Shift x r ⊤ :=
  ⟨x,fun g hg => ⟨g,⟨hg,Subgroup.mem_top _⟩,1,Subgroup.one_mem _,mul_one _⟩⟩

theorem shift_of_direction {ι : Type*} {l : Filter ι} [NeBot l] {ray : ι → T}
    (hr : 0 < r) (lim : Tendsto ray l (𝓝 x)) {U M Q : Subgroup G}
    (pos : U ≤ P) (mid : M ≤ P)
    (back : ∀ᶠ t in l, Q ⊓ D.J (ray t) r ≤ D.K x r)
    (ordered : ∀ᶠ t in l, ∀ g ∈ D.J (ray t) r,
      ∃ a ∈ U ⊓ D.J (ray t) r, ∃ b ∈ M ⊓ D.J (ray t) r,
        ∃ c ∈ Q ⊓ D.J (ray t) r, a*b*c = g) : D.Shift x r P := by
  obtain ⟨t,sub,rev,prod⟩ := ((lim.eventually (D.weak_small x hr)).and (back.and ordered)).exists
  refine ⟨ray t,fun g hg => ?_⟩
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := prod g hg
  exact ⟨a*b,⟨Subgroup.mul_mem _ (sub ha.2) (sub hb.2),P.mul_mem (pos ha.1) (mid hb.1)⟩,
    c,rev hc,e⟩

variable {π : Representation κ G V} {W : Submodule κ V}

theorem no_weak (y : T) (hr : 0 < r) (dr : r ≤ depth π D.K)
    {v : V} (fixed : v ∈ fixedVectors π (D.J y r)) : v = 0 := by
  obtain ⟨s,sr,eq⟩ := D.weak_as_strict y hr
  by_contra nz
  have occ : s ∈ depths π D.K := ⟨y,v,nz,by rw [eq]; exact fixed⟩
  exact (not_le_of_gt sr) (dr.trans (csInf_le (OrderBot.bddBelow _) occ))

theorem vanishing (hr : 0 < r) (dr : r ≤ depth π D.K) (dir : D.Shift x r P)
    (sub : W ≤ fixedVectors π (D.K x r)) :
    W ⊓ fixedVectors π (D.J x r ⊓ P) = ⊥ := by
  obtain ⟨y,prod⟩ := dir
  apply eq_bot_iff.mpr
  intro v hv
  apply (Submodule.mem_bot κ).mpr
  apply D.no_weak y hr dr
  intro g
  obtain ⟨a,ha,b,hb,e⟩ := prod g.val g.property
  have ea : π a v = v := hv.2 ⟨a,ha⟩
  have eb : π b v = v := sub hv.1 ⟨b,hb⟩
  change π g.val v = v
  rw [← e,map_mul,Module.End.mul_apply,eb,ea]

variable [IsTopologicalGroup G] {O : Set (T × Submodule κ V)}
    (real : Realizes π D.K O) (hit : (x,W) ∈ O)
include real hit

theorem orbit_strict : W ≤ fixedVectors π (D.K x (depth π D.K)) := by
  obtain ⟨_,y,_,U,_,sub,_,_,_,_,rfl⟩ := real
  obtain ⟨g,ep,eW⟩ := hit
  change g • y = x at ep
  change U.toSubmodule.map (π g) = W at eW
  rw [← ep,← eW]
  rintro _ ⟨z,hz,rfl⟩
  exact (D.conj g _ _).fixed (sub hz)

theorem equation_12_1 (hr : 0 < depth π D.K) (dir : D.Shift x (depth π D.K) P) :
    W ⊓ fixedVectors π (D.J x (depth π D.K) ⊓ P) = ⊥ :=
  D.vanishing hr le_rfl dir (D.orbit_strict real hit)

theorem character_detects (hr : 0 < depth π D.K) (dir : D.Shift x (depth π D.K) P)
    (χ : D.J x (depth π D.K) →* κˣ) {v : V} (hv : v ∈ W) (nz : v ≠ 0)
    (eigen : ∀ g, π g.val v = (χ g : κ) • v) :
    ∃ g, g.val ∈ P ∧ χ g ≠ 1 := by
  by_contra! triv
  apply nz
  apply (Submodule.mem_bot κ).mp
  rw [← D.equation_12_1 real hit hr dir]
  refine ⟨hv,fun g => ?_⟩
  let a : D.J x (depth π D.K) := ⟨g.val,g.property.1⟩
  change π a.val v = v
  rw [eigen,triv a g.property.2,Units.val_one,one_smul]

end CuspidalInduction.DepthGeometry
