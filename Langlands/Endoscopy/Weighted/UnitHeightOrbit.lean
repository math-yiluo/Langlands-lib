import Langlands.Endoscopy.Weighted.UnitLeviValues
import Langlands.Endoscopy.Weighted.ProjectedChambersProof

/-! # Constructing a unit deformation from the initial heights -/

noncomputable section
open Classical Module Filter Topology MeasureTheory
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
namespace Langlands.Endoscopy.Weighted.LeviRootRow
open GMFamily GMFamily.RootRestriction BasisRestriction ChamberWeight Unramified
open scoped RealInnerProductSpace

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t m w v y z
variable {ι : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {H L : ι} {T : LeviRootRow A H}
  {Ω I : Type} [Fintype Ω] [Fintype I] {S : Finset (I → ℤ)} {x : Ω → E} {χ : Ω → I → ℤ}

/-- Choose one root of the upper Levi for each direction at the starting
center, including possible zero directions. -/
structure RootList (T : LeviRootRow A H) (L : ι) (S : Finset (I → ℤ)) (x : Ω → E) (χ : Ω → I → ℤ) where
  α : Ω → E
  mem : ∀ i, α i ∈ T.R
  projects : ∀ i, x i = (restrictedRoot (A.flat L) (α i) : E)
  vector : (I → ℝ) →ₗ[ℝ] E
  coords : ∀ i, vector (fun k => (χ i k : ℝ)) = x i
  allowed : ∀ i, x i ≠ 0 → χ i ∈ S

omit [Fintype Ω] [Fintype I] in
theorem RootList.permitted (r : T.RootList L S x χ) (U : Submodule ℝ E)
    (s : Index U (finrank ℝ U) (directions (A.flat L) r.α)) :
    Permitted S (χ ∘ enumerate s) := by
  let f := (Fintype.equivFinOfCardEq (α := ↥s.val) (by simpa using s.prop.1)).symm
  have hi : LinearIndependent ℝ (fun i => x (enumerate s i)) := by
    simp only [r.projects]
    exact s.prop.2.2.comp f f.injective
  refine ⟨fun i => r.allowed _ (hi.ne_zero i), LinearIndependent.of_comp r.vector ?_⟩
  simpa only [Function.comp_def, r.coords] using hi

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} {B : TwistedSpace G X} {Z : Subgroup G} {dg : Measure G} {U : TwistedUnit B}
  {M : OrbitMeasure dg Z}

/-- Initial chamber heights and the unweighted data on a moving orbit. -/
structure HeightOrbit (T : LeviRootRow A H) (L : ι) (F : Type t) [Field F] (I : Type)
    (U : TwistedUnit B) (M : OrbitMeasure dg Z) where
  hle : L ≤ H
  mass : dg (U.K : Set G) = 1
  p : Torus F I → X
  hp : ∀ a, Z ≤ B.centralizer (p a)
  ω : G →* ℂˣ
  hω : ∀ z : Z, ω z = 1
  unramified : ∀ k ∈ U.K, ω k = 1
  V : Type t
  [add : AddCommGroup V]
  [moduleF : Module F V]
  [dim : FiniteDimensional F V]
  σ : Torus F I → V ≃ₗ[F] V
  height : G → Finset E → A.flat L
  positive : ∀ g, IsPositiveOrthogonalSet T.R (A.flat L) (-height g)
  translate : ∀ z : Z, ∀ g, ∃ d, ∀ Q ∈ parabolics T.R (A.flat L),
    height (z.val * g) Q = d + height g Q

attribute [instance] HeightOrbit.add HeightOrbit.moduleF HeightOrbit.dim

namespace HeightOrbit
variable (O : T.HeightOrbit L F I U M) (r : T.RootList L S x χ) (c : Ω → ℝ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
include O in
theorem start : IsLeviSpace T.R (A.flat L) :=
  ((mem_leviSpaces_iff T.root T.levi _).mp (T.mem.mpr O.hle)).2

variable (R : leviSpaces T.R (A.flat L))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
private theorem exists_projection (g : G) :
    ∃ Y : Finset E → R.val, IsPositiveOrthogonalSet T.R R.val (-Y) ∧
      HeightsUnder T.R T.R R.val (A.flat L) Y (O.height g) := by
  obtain ⟨hle, hv⟩ := (mem_leviSpaces_iff T.root O.start _).mp R.prop
  obtain ⟨Y, hp, hu, -⟩ := projectedChambers E T.R T.R R.val (A.flat L) T.root hv T.root O.start
    hle (fun α hα _ => ⟨α, hα, 1, (one_smul ℝ _).symm⟩) (O.height g) (O.positive g)
  exact ⟨Y, hp, hu⟩

def projected (g : G) : Finset E → R.val := (O.exists_projection R g).choose

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
theorem projects (g : G) : IsPositiveOrthogonalSet T.R R.val (-(O.projected R g)) ∧
    HeightsUnder T.R T.R R.val (A.flat L) (O.projected R g) (O.height g) :=
  (O.exists_projection R g).choose_spec

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
theorem invariant (z : Z) (g : G) :
    twistedWeight T.R R.val (O.projected R (z.val * g)) = twistedWeight T.R R.val (O.projected R g) :=
  projectedInvariance E _ _ T.root O.start R _ _ _ _ (O.positive g) (O.positive _)
    (O.projects R g).1 (O.projects R _).1 (O.projects R g).2 (O.projects R _).2 (O.translate z g)

def modifiedWeight (a : Torus F I) (g : G) : ℂ :=
  twistedWeight T.R (A.flat L) (modified (A.flat L) (O.height g) r.α (parameters χ c a))

/-- The modified heights need no positivity assumption. Expand the weight
on both sides into projected weights with the same signed coefficients. -/
theorem modified_invariant (a : Torus F I) (z : Z) (g : G) :
    O.modifiedWeight r c a (z.val * g) = O.modifiedWeight r c a g := by
  have eqn (g : G) := signedLevi E T.R (A.flat L) T.root O.start (O.height g) (O.positive g)
    (fun R => O.projected R g) (fun R => O.projects R g) Ω I r.α r.mem χ c S
    (fun _ => r.permitted _) F a
  unfold modifiedWeight
  rw [eqn, eqn g]
  exact Finset.sum_congr rfl fun R _ => congrArg (_ * ·) (O.invariant R z g)

def orbit : MovingOrbit F I B Z where
  p := O.p
  hp := O.hp
  ω := O.ω
  hω := O.hω
  f := U.test B
  v := O.modifiedWeight r c
  hv := O.modified_invariant r c
  δ a := twistedDiscriminantFactor F (O.σ a)

/-- All terms have the same point, test, character and discriminant. -/
def deformation : UnitDeformation.{t,w,v} S (O.orbit r c) U M where
  mass := O.mass
  test := rfl
  unramified := O.unramified
  V := O.V
  σ := O.σ
  scalar := Eventually.of_forall fun _ => rfl
  E := E
  Φ := T.R
  a := A.flat L
  roots := T.root
  levi := O.start
  Ω := Ω
  α := r.α
  mem := r.mem
  χ := χ
  c := c
  allowed _ := r.permitted _
  H := O.height
  T := O.projected
  positive := O.positive
  projects g R := O.projects R g
  invariant := O.invariant
  weight := Eventually.of_forall fun _ _ _ => rfl

variable (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j)

/-- Use the same root space for the deformation and for the interval. -/
def embedding : (O.deformation r c).LeviEmbedding T L where
  φ := LinearIsometry.id
  roots := by
    change restrictRoots (LinearIsometry.id : E →ₗᵢ[ℝ] E) T.R = T.R
    have hr (z : E) : res (LinearIsometry.id : E →ₗᵢ[ℝ] E) z = z :=
      res_apply_self (φ := LinearIsometry.id) z
    ext z
    rw [mem_restrictRoots]
    constructor
    · rintro ⟨-, a, ha, he⟩
      rw [hr] at he
      exact he ▸ ha
    · exact fun hz => ⟨fun e => T.root.1 (e ▸ hz), z, hz, hr z⟩
  start := by
    change A.flat L = mapSub (φ := (LinearIsometry.id : E →ₗᵢ[ℝ] E)) (A.flat L)
    ext z
    exact (mem_mapSub_iff (φ := LinearIsometry.id) (V := A.flat L) (x := z)).symm
  hle := O.hle
  joins := joins

def rootMap : (O.embedding r c joins).RootMap x χ c where
  q := id
  projects i := by
    change x i = (restrictedRoot (A.flat L) (res (LinearIsometry.id : E →ₗᵢ[ℝ] E) (r.α i)) : E)
    have hr : res (LinearIsometry.id : E →ₗᵢ[ℝ] E) (r.α i) = r.α i :=
      res_apply_self (φ := LinearIsometry.id) (r.α i)
    rw [hr]
    exact r.projects i
  chars _ _ := rfl
  factors j _ := by
    change c j = ∑ i with id i = j, c i
    rw [Finset.sum_filter]
    simp

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace X] [T2Space X] [dg.IsHaarMeasure]

theorem movingValues {J : ↥(segment L H) → Torus F I → ℂ} {u : ℂ}
    (charts : (O.deformation r c).HasCharts.{t,m,w,v,y,z})
    (hu : u = limUnder (𝓝[positions F S] 1) ((O.orbit r c).integral M.ν))
    (hj : ∀ R, GenericEq S (J R) ((O.deformation r c).value ((O.embedding r c joins).equiv R))) :
    T.MovingValues.{t,m,w,v,y,z,w} L S x χ c J u :=
  ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, X, inferInstance, inferInstance, B, U, Z, dg,
    inferInstance, M, O.orbit r c, O.deformation r c, O.embedding r c joins,
    ⟨O.rootMap r c joins⟩, charts, hu, hj⟩

end HeightOrbit
end Langlands.Endoscopy.Weighted.LeviRootRow
