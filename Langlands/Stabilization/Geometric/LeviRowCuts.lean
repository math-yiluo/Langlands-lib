import Langlands.Stabilization.Geometric.LeviFullEpsilon

/-! # Height cuts for finite combinations of local Levi orbital integrals -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open scoped Classical CategoryTheory.MonObj

universe u w t

namespace Langlands.Stabilization.Geometric

section

variable (A : Tests.{u,w}) {I : Type t} (d : I → A.Index →₀ ℂ)
    (P : A.Index → Prop)

/-- A cut keeps or removes each row as a whole. -/
def RowCut : Prop :=
  ∀ i k, k ∈ (d i).support → ∀ l, l ∈ (d i).support → P k → P l

/-- Only rows supported inside the cut can have nonzero values. -/
def InsideRows (x : (readOrbits A (actRows d)).Q) : Prop :=
  ∀ i, (readOrbits A (actRows d)).eval i x ≠ 0 → ∀ k ∈ (d i).support, P k

private theorem eval_readClasses (x : A.Q) (i : I) :
    (readOrbits A (actRows d)).eval i (readClasses A (actRows d) x) =
      ∑ k ∈ (d i).support, d i k * A.eval k x := by
  refine (congrFun (readClasses_values A (actRows d) x) i).trans ?_
  simp only [actRows, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rfl

theorem insideRows_iff (h : RowCut A d P)
    (cut : ∀ x : A.Q, ∃ y : A.Q, ∀ k, A.eval k y = if P k then A.eval k x else 0)
    (x : (readOrbits A (actRows d)).Q) :
    InsideRows A d P x ↔
      ∃ y : A.Q, (∀ k, ¬ P k → A.eval k y = 0) ∧ readClasses A (actRows d) y = x := by
  constructor
  · obtain ⟨u, rfl⟩ := readClasses_surjective A (actRows d) x
    intro hx
    obtain ⟨y, hy⟩ := cut u
    refine ⟨y, fun k hk => (hy k).trans (ite_eq_right hk), regularValues_injective _ ?_⟩
    funext i
    change (readOrbits A (actRows d)).eval i _ = (readOrbits A (actRows d)).eval i _
    by_cases hi : ∀ k ∈ (d i).support, P k
    · rw [eval_readClasses, eval_readClasses]
      exact Finset.sum_congr rfl fun k hk => by rw [hy, ite_eq_left (hi k hk)]
    have hn : ∀ k ∈ (d i).support, ¬ P k := fun k hk hp => hi (h i k hk · · hp)
    rw [not_ne_iff.mp (mt (hx i) hi), eval_readClasses]
    exact Finset.sum_eq_zero fun k hk => by rw [hy, ite_eq_right (hn k hk), mul_zero]
  · rintro ⟨y, hy, rfl⟩ i hi k hk
    by_contra hn
    apply hi
    rw [eval_readClasses]
    exact Finset.sum_eq_zero fun l hl => by rw [hy l (mt (h i l hl k hk) hn), mul_zero]

end

namespace LocalLeviTests
attribute [local instance] Component.pointTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} (hζ : ζ.IsUnitary) (v : FinitePlace F)

private local instance : ValuativeRel (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
  (CompletionPadic.topologicalData v).localField

attribute [local instance] RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected

variable {I : (M.localGroup (.inr v)).Index → Type w}
    (O : ∀ j, OrbitalChart (((M.localGroup (.inr v)).component j).padicChart) (I j))
    (frame : HaarFrame.{u})

abbrev Heights (M : GlobalKGroup F) (v : FinitePlace F) (j : (M.localGroup (.inr v)).Index) :=
  RealCharacterDual (AtPlace F (.inr v)) ((M.localGroup (.inr v)).component j).G

/-- The componentwise cut takes the saturation under the actual local centre. -/
def inHeights (S : ∀ j, Set (Heights M v j)) (a : (tests v hζ O frame).Index) : Prop :=
  (O a.1).ht a.2 ∈ centralSaturation ((M.localGroup (.inr v)).component a.1).padicChart
    (centralImage W (.inr v) a.1) id (S a.1)

theorem cut_heights (S : ∀ j, Set (Heights M v j)) (x : (tests v hζ O frame).Q) :
    ∃ y : (tests v hζ O frame).Q, ∀ k,
      (tests v hζ O frame).eval k y =
        if inHeights hζ v O frame S k then (tests v hζ O frame).eval k x else 0 := by
  obtain ⟨f, rfl⟩ : ∃ f, (tests v hζ O frame).classOf f = x := Submodule.mkQ_surjective _ x
  let g : (tests v hζ O frame).Test := fun j => saturatedCut _ _ _ (S j) (f j)
  refine ⟨(tests v hζ O frame).classOf g, ?_⟩
  rintro ⟨j, k⟩
  have he := central_orbital_saturatedCut (O j) (f j) (S j) k
  split
  next h =>
    rw [Set.indicator_of_mem h, Pi.one_apply, one_mul] at he
    exact he
  next h =>
    rw [Set.indicator_of_notMem h, zero_mul] at he
    exact he

variable {Y : Type t} (d : Y → (tests v hζ O frame).Index →₀ ℂ)

def respectsHeights : Prop :=
  ∀ S, RowCut (tests v hζ O frame) d (inHeights hζ v O frame S)

theorem respectsHeights_of_translate
    (same : ∀ i a, a ∈ (d i).support → ∀ b, b ∈ (d i).support →
      ∃ (j : (M.localGroup (.inr v)).Index) (k l : I j) (z : centralImage W (.inr v) j),
        a = ⟨j,k⟩ ∧ b = ⟨j,l⟩ ∧ (O j).ht l =
          (O j).ht k + ((M.localGroup (.inr v)).component j).padicChart.linear
            (Additive.ofMul z.val)) :
    respectsHeights hζ v O frame d := by
  intro S i a ha b hb
  obtain ⟨j,k,l,z,rfl,rfl,h⟩ := same i a ha b hb
  change (O j).ht k ∈ centralSaturation _ _ id (S j) →
    (O j).ht l ∈ centralSaturation _ _ id (S j)
  rw [h, add_mem_centralSaturation_iff]
  exact id

variable (h : respectsHeights hζ v O frame d)
    (x : (readOrbits (tests v hζ O frame) (actRows d)).Q)

include h in
theorem finite_rows_iff :
    (∃ u, FiniteHeights hζ v O frame u ∧
      readClasses (tests v hζ O frame) (actRows d) u = x) ↔
    ∃ S : ∀ j, Set (Heights M v j), (∀ j, (S j).Finite) ∧
      InsideRows (tests v hζ O frame) d (inHeights hζ v O frame S) x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    choose S hS he using hu
    refine ⟨S, hS, (insideRows_iff _ _ _ (h S) (cut_heights hζ v O frame S) _).mpr ?_⟩
    exact ⟨u, fun ⟨j,k⟩ => he j k, rfl⟩
  · rintro ⟨S, hS, hx⟩
    obtain ⟨u, he, rfl⟩ :=
      (insideRows_iff _ _ _ (h S) (cut_heights hζ v O frame S) x).mp hx
    exact ⟨u, fun j => ⟨S j, hS j, fun k => he ⟨j,k⟩⟩, rfl⟩

variable (m : GlobalLeviEmbedding M G)

include h in
theorem projected_rows_iff :
    (∃ u, Projected v hζ m O frame u ∧
      readClasses (tests v hζ O frame) (actRows d) u = x) ↔
    ∃ S : ∀ j, Set (Heights G v ((m.localLevi (.inr v)).index j)), (∀ j, IsCompact (S j)) ∧
      InsideRows (tests v hζ O frame) d (inHeights hζ v O frame
        (fun j => ambientHeight ((m.localLevi (.inr v)).map j) ⁻¹' S j)) x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    choose S hS he using hu
    let U := fun j => ambientHeight ((m.localLevi (.inr v)).map j) ⁻¹' S j
    refine ⟨S, hS, (insideRows_iff _ _ _ (h U) (cut_heights hζ v O frame U) _).mpr ?_⟩
    refine ⟨u, ?_, rfl⟩
    rintro ⟨j,k⟩ hn
    exact he j k fun z hz => hn ⟨z,hz⟩
  · rintro ⟨S, hS, hx⟩
    let U := fun j => ambientHeight ((m.localLevi (.inr v)).map j) ⁻¹' S j
    obtain ⟨u, he, rfl⟩ :=
      (insideRows_iff _ _ _ (h U) (cut_heights hζ v O frame U) x).mp hx
    refine ⟨u, fun j => ⟨S j, hS j, fun k hn => he ⟨j,k⟩ ?_⟩, rfl⟩
    rintro ⟨z,hz⟩
    exact hn z hz

end LocalLeviTests
end Langlands.Stabilization.Geometric
