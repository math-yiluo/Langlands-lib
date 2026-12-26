import Langlands.Endoscopy.Weighted.ConstantTermRows
import Langlands.Endoscopy.Weighted.FixedInducedFamily
import Langlands.Endoscopy.Weighted.OrbitValuesProof
import Langlands.Endoscopy.Weighted.UnitExtension

/-! # Orbital expansions and local slices for induction in stages -/

noncomputable section
open Filter Topology Classical Module Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted
open Nonstandard GMFamily LogGerm OrbitalGerm Unramified
universe u v w s t x y l o

/-- A finite expansion with all summands in the chosen family on the given fiber. -/
theorem OrbitalGerm.OrbitalSpace.expansion {A : Tests.{u,v}}
    {Y : Type s} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {p : A.Index → Y} (O : OrbitalSpace A p)
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) {c : Y} {U : Set (Dist A)} (hv : O.HasValues c U)
    {γ : Dist A} (hg : γ ∈ geometricAt A (classFilter p c)) :
    ∃ (n : ℕ) (η : Fin n → Dist A) (d : Fin n → ℂ),
      (∀ i, η i ∈ U) ∧ γ = ∑ i, d i • η i := by
  have hm := O.geometricAt_le_span (valueCoverage A Y p O hu c U hv) hg
  obtain ⟨f, T, hT, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hm
  let j := (Fintype.equivFin T).symm
  refine ⟨_, fun i => (j i).val, fun i => f (j i).val, fun i => hT (j i).property, ?_⟩
  exact he.symm.trans ((T.sum_attach (fun v => f v • v)).symm.trans
    (j.sum_comp (fun v : T => f v.val • v.val)).symm)

/-- A family of translations acting on a compact test chart and on class labels. -/
structure OrbitalTranslation.Motion {A : Tests.{u,v}} {C : Type o} [TopologicalSpace C]
    {T : Type*} [TopologicalSpace T] (p : A.Index → C) (a : T → OrbitalTranslation A)
    {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] (Z : TwistedSpace G X) where
  top : Z.IsTopological
  z : T → G
  cont : Continuous z
  chart : OrbitalTranslation.Chart A X
  tests : ∀ f, IsLocallyConstant (chart.fn f) ∧ HasCompactSupport (chart.fn f)
  pull : ∀ b f, chart.fn ((a b).test f) = chart.fn f ∘ Z.left (z b)
  label : T → C → C
  continuous : Continuous fun u : T × C => label u.1 u.2
  move : ∀ b i, p ((a b).index i) = label b (p i)

namespace InvariantCut
open Characters
variable {Γ : Type*} [Group Γ] {D : BasedDatum.{0,x,y}} {σ : Γ →* D.datum.Aut}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗ[ℝ] RealCocharacters D)
  {M : Set D.I} {h : InvariantCut σ M} [FiniteDimensional ℝ V]
  {I : Type} [Fintype I] (b : Basis I ℤ (lattice e σ M))
  (hr : IsRootSet (relativeRoots e σ Set.univ)) {A : Tests.{u,v}}
  (P : (h.rootCoordinates e b hr).Row A)
  {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (a : Torus F I → OrbitalTranslation A)
  {C : Type o} [TopologicalSpace C] [TopologicalSpace A.Index] (p : A.Index → C)
  {Y : h.Interval → Type s} [∀ R, TopologicalSpace (Y R)]
  (q : ∀ R, (P.target R).Index → Y R)

/-- The constant terms for a fixed row and their identification with its
induction maps in the specified test spaces. -/
structure InductionRows where
  term : ∀ R, ConstantTermRows p (q R)
  agree : ∀ R, P.induce R = (term R).induce

namespace InductionRows
variable {e b hr P p q} (N : InductionRows e b hr P p q)
  {K : Type} [Fintype K] (L : h.Interval) (c : Basis K ℤ (lattice e σ L.roots))
  [TopologicalSpace (P.target L).Index]

/-- Regular comparisons for the two ways to form the constant terms. -/
structure Stages where
  term : ∀ R, L ≤ R → ConstantTermRows (q L) (q R)
  translate : Torus F K → OrbitalTranslation (P.target L)
  stages : ∀ R (hR : L ≤ R) f i, i ∈ (N.term R).rows.regular →
    A.orbital i ((N.term L).constant ((term R hR).constant f)) =
      A.orbital i ((N.term R).constant f)
  move : ∀ b' f i, i ∈ (N.term L).rows.regular →
    A.orbital i ((a (torusMap (matrix e L b c) b')).test ((N.term L).constant f)) =
      A.orbital i ((N.term L).constant ((translate b').test f))

variable {a L c N} (S : N.Stages a L c)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include S in
theorem exists_center [T2Space (Y L)] [LocallyCompactSpace (Y L)]
    [TotallyDisconnectedSpace (Y L)] (O : OrbitalSpace (P.target L) (q L))
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (x : C) (U : Set (Dist (P.target L)))
    (hv : O.HasValues ((N.term L).classes x) U)
    {γ : Dist A} (hg : γ ∈ geometricAt A (classFilter p x)) :
    ∃ J : CenterInduction e b hr P (fun i => (a i).onDist) γ L c,
      (∀ i, J.η i ∈ U) ∧ (∀ k, J.translate k = (S.translate k).onDist) ∧
      ∀ R (hR : L ≤ R), J.up R = (S.term R hR).induce := by
  have hc : P.induce L γ ∈ geometricAt (P.target L) (classFilter (q L) ((N.term L).classes x)) := by
    rw [N.agree]
    exact (N.term L).localize x hg
  obtain ⟨n, η, d, hη, he⟩ := O.expansion hu hv hc
  let J : CenterInduction e b hr P (fun i => (a i).onDist) γ L c := {
    translate := fun k => (S.translate k).onDist
    commute := by
      intro k
      rw [N.agree]
      exact (N.term L).commute _ _ (N.term L).regular (S.move k) γ
    induce := fun R hR => (S.term R hR).induce
    transitive := by
      intro R hR
      rw [N.agree, N.agree]
      exact (N.term L).transitive _ _ (N.term R).regular (S.stages R hR)
    n := n
    η := η
    scalar := d
    decompose := he }
  refine ⟨J, hη, fun _ => rfl, fun R hR => ?_⟩
  rw [CenterInduction.up, dite_eq_left hR]

omit [TopologicalSpace A.Index] in
/-- Expand once on the source fiber so the same coefficients work on both sides. -/
theorem pair [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
    (O : OrbitalSpace A p) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    {R B H : h.Interval} {x : C}
    (hv : O.HasValues x {δ | (P.induce R δ, P.induce B δ) ∈
      orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)})
    {δ : Dist A} (hδ : δ ∈ geometricAt A (classFilter p x)) :
    (P.induce R δ, P.induce B δ) ∈
      Submodule.span ℂ (orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)) := by
  obtain ⟨n, η, d, hη, he⟩ := O.expansion hu hv hδ
  change ((P.induce R).prod (P.induce B)) δ ∈ _
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hη i))

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] {Z : TwistedSpace G X} (W : OrbitalTranslation.Motion p a Z)

omit [TopologicalSpace A.Index] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- It suffices to have orbital values on the moving source class. -/
theorem pair_shift [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
    (O : OrbitalSpace A p) (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    {R B H : h.Interval} {x : C} {γ : Dist A}
    (hg : γ ∈ geometricAt A (classFilter p x)) (i : Torus F I)
    (hv : O.HasValues (W.label i x) {δ | (P.induce R δ, P.induce B δ) ∈
      orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)}) :
    (P.induce R ((a i).onDist γ), P.induce B ((a i).onDist γ)) ∈
      Submodule.span ℂ (orbitRows (h.fixedSpaces e) B H R (P.J R H) (P.J B)) :=
  pair O hu hv ((a i).onDist_local
    (W.continuous.comp (continuous_const.prodMk continuous_id)) (W.move i) x hg)

/-- Slice the induced family at the specified translate, using the point
integrals on a neighborhood of its induced class. -/
theorem sliced {R H : h.Interval} [T2Space (Y R)] [LocallyCompactSpace (Y R)]
    [TotallyDisconnectedSpace (Y R)] {O : OrbitalSpace (P.target R) (q R)}
    (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1) (D : LeviSlices.{u,v,s,w} (P.J R H) O)
    {x : C} {γ : Dist A} (hg : γ ∈ geometricAt A (classFilter p x)) (i : Torus F I)
    (hD : D.UnitData.{u,v,t,w,l,s} F ((N.term R).classes (W.label i x))) :
    SlicedFamily.{u,v,t,s,w} (P.J R H) (fun b => P.induce R ((a b).onDist γ)) i := by
  rw [N.agree]
  apply (N.term R).sliced W.top W.z W.cont a W.chart W.tests W.pull W.label W.continuous
    W.move x hg D F i
  obtain ⟨h1, h2, h3, h4, h5, h6, Δ, hΔc, hΔ0, hev⟩ := hD
  refine ⟨h1, h2, h3, h4, h5, h6, Δ, hΔc, hΔ0, ?_⟩
  filter_upwards [hev] with y hy
  exact ⟨hy.1, (orbitValues.{u,v,s,t,l,w}.2.2.2 _ _ _ O hu).2 F _ D Δ y hy.2⟩

end InductionRows
end InvariantCut
end Langlands.Endoscopy.Weighted
