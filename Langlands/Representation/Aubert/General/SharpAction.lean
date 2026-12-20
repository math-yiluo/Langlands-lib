import Langlands.Representation.Aubert.General.FiniteLengthAction
import Langlands.Representation.Aubert.General.TerminalLinear
import Langlands.Representation.Aubert.General.SharpFiniteLength
import Langlands.Representation.Aubert.General.StandardExactness
import Langlands.Representation.Aubert.General.AlternatingOperator
import Mathlib.Algebra.Exact.Basic

/-! # Exactness of the sharp action on a fixed support -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe uI uG uV

namespace Langlands.Aubert.General

private theorem shortExact_mapQ {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C) (p : Submodule ℂ A) (q : Submodule ℂ B)
    (r : Submodule ℂ C) (hf : p ≤ q.comap f) (hg : q ≤ r.comap g)
    (hs : Function.Surjective g) (he : LinearMap.range f = LinearMap.ker g)
    (hi : q.comap f ≤ p) (hl : r ≤ q.map g) :
    Function.Injective (p.mapQ q f hf) ∧ Function.Surjective (q.mapQ r g hg) ∧
      LinearMap.range (p.mapQ q f hf) = LinearMap.ker (q.mapQ r g hg) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, le_antisymm hi hf]
    exact le_antisymm (Submodule.map_le_iff_le_comap.mpr (by simp)) bot_le
  · rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_eq_top.mpr hs,
      Submodule.map_top, LinearMap.range_eq_top.mpr r.mkQ_surjective]
  · exact (LinearMap.exact_iff.mp (((LinearMap.exact_iff.mpr he.symm).exact_mapQ_iff hf hg).mpr
      (inf_le_right.trans hl))).symm

namespace Complex

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Antitone P) (hU : Monotone U)
variable {A B C : SmoothRep.{0, uG, max uG uV} ℂ G}

/-- Each degree is a finite product of normalized induction after Jacquet restriction. -/
theorem degreeFunctor_preservesShortExact
    (hfl : ∀ s, ParabolicFiniteLength.{uG, max uG uV} (h s) (hclosed s)) (k : ℕ) :
    SmoothRep.PreservesFiniteLengthShortExact
      (degreeFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU k) := by
  intro A B C f g hA hB hC hfg
  have ht (s : Finset ι) : SmoothRep.IsShortExact
      (A := termObject P M U h hclosed A s) (B := termObject P M U h hclosed B s)
      (C := termObject P M U h hclosed C s)
      (termMap P M U h hclosed f s) (termMap P M U h hclosed g s) :=
    SmoothRep.PreservesFiniteLengthShortExact.comp
      (hfl s).2.2.1 (hfl s).2.2.2 (hfl s).2.1 f g hA hB hC hfg
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · intro x y e
    funext s
    exact (ht s.1).1 (congrFun e s)
  · intro z
    exact ⟨fun s => ((ht s.1).2.1 (z s)).choose,
      funext fun s => ((ht s.1).2.1 (z s)).choose_spec⟩
  · rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext s
    exact LinearMap.mem_ker.mp ((ht s.1).2.2.le ⟨x s, rfl⟩)
  · intro y hy
    have hy' : degreeMap P M U h hclosed hδ hP hU g k y = 0 := hy
    have hm (s : {s : Finset ι // s.card = k}) :
        ∃ x, termMap P M U h hclosed f s.1 x = y s :=
      (ht s.1).2.2.ge (LinearMap.mem_ker.mpr (congrFun hy' s))
    exact ⟨fun s => (hm s).choose, funext fun s => (hm s).choose_spec⟩

local notation "D" => differential P M U h hclosed hδ hP hU
local notation "F" => degreeMap P M U h hclosed hδ hP hU
local notation "bd" => boundary P M U h hclosed hδ hP hU

theorem degreeMap_differential_apply (f : A ⟶ B) (k : ℕ) (x : Degree P M U h hclosed A k) :
    F f (k+1) (D A k x) = D B k (F f k x) :=
  LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
    (degreeMap_differential P M U h hclosed hδ hP hU f k)) x

/-- Surjectivity degree by degree lifts every incoming boundary. -/
theorem boundary_le_map (g : B ⟶ C) (hg : ∀ k, Function.Surjective (F g k)) (k : ℕ) :
    bd C k ≤ (bd B k).map (F g k).toLinearMap := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := hg k z
    exact ⟨D B k y, ⟨y, rfl⟩, degreeMap_differential_apply P M U h hclosed hδ hP hU g k y⟩

theorem differential_of_boundary (B : SmoothRep.{0, uG, max uG uV} ℂ G) (k : ℕ)
    {y : Degree P M U h hclosed B k} (hy : y ∈ bd B k) : D B k y = 0 := by
  cases k with
  | zero => rw [show y = 0 from hy, map_zero]
  | succ k =>
    obtain ⟨w, rfl⟩ := hy
    exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap
      (differential_square P M U h hclosed hδ hP hU B k)) w

/-- A vector mapping to a boundary is a boundary, provided the last complex
is exact in the preceding degrees. -/
theorem comap_boundary_le (f : A ⟶ B) (g : B ⟶ C)
    (hs : ∀ k, SmoothRep.IsShortExact (A := degreeObject P M U h hclosed A k)
      (B := degreeObject P M U h hclosed B k) (C := degreeObject P M U h hclosed C k)
      (F f k) (F g k)) (k : ℕ)
    (he : ∀ j, j < k → LinearMap.ker (D C j).toLinearMap = bd C j) :
    (bd B k).comap (F f k).toLinearMap ≤ bd A k := by
  cases k with
  | zero =>
    intro x hx
    exact (hs 0).1 ((show F f 0 x = 0 from hx).trans (map_zero _).symm)
  | succ k =>
    intro x hx
    obtain ⟨y, hy⟩ := hx
    have hgy : F g k y ∈ bd C k := by
      rw [← he k (Nat.lt_succ_self k)]
      apply LinearMap.mem_ker.mpr
      change D C k (F g k y) = 0
      rw [← degreeMap_differential_apply]
      change D B k y = F f (k+1) x at hy
      rw [hy]
      exact LinearMap.mem_ker.mp ((hs (k+1)).2.2.le ⟨x, rfl⟩)
    obtain ⟨b, hb, eb⟩ := boundary_le_map P M U h hclosed hδ hP hU g
      (fun j => (hs j).2.1) k hgy
    have hsub : y - b ∈ LinearMap.ker (F g k).toLinearMap := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, sub_eq_zero]
      exact eb.symm
    obtain ⟨a, ha⟩ := (hs k).2.2.ge hsub
    refine ⟨a, (hs (k+1)).1 ?_⟩
    change F f (k+1) (D A k a) = F f (k+1) x
    change F f k a = y - b at ha
    rw [degreeMap_differential_apply, ha, map_sub,
      differential_of_boundary P M U h hclosed hδ hP hU B k hb, sub_zero]
    exact hy

/-- Exactness on terminal quotients only uses earlier exactness of the complex
of the rightmost object of the short exact sequence. -/
theorem terminalMap_isShortExact
    (hfl : ∀ s, ParabolicFiniteLength.{uG, max uG uV} (h s) (hclosed s))
    (f : A ⟶ B) (g : B ⟶ C) (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (hC : C.HasFiniteLength) (hfg : SmoothRep.IsShortExact (SmoothRep.hom f) (SmoothRep.hom g))
    (k : ℕ) (he : ∀ j, j < k → LinearMap.ker (D C j).toLinearMap = bd C j) :
    SmoothRep.IsShortExact
      (SmoothRep.hom ((terminalFunctor P M U h hclosed hδ hP hU k).map f))
      (SmoothRep.hom ((terminalFunctor P M U h hclosed hδ hP hU k).map g)) := by
  have hs := fun j => degreeFunctor_preservesShortExact P M U h hclosed hδ hP hU hfl j
    f g hA hB hC hfg
  exact shortExact_mapQ (F f k).toLinearMap (F g k).toLinearMap (bd A k) (bd B k) (bd C k)
    (boundary_map_le P M U h hclosed hδ hP hU f k)
    (boundary_map_le P M U h hclosed hδ hP hU g k) (hs k).2.1 (hs k).2.2
    (comap_boundary_le P M U h hclosed hδ hP hU f g hs k he)
    (boundary_le_map P M U h hclosed hδ hP hU g (fun j => (hs j).2.1) k)

end Complex

namespace StandardComplex

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hclosed : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hclosed s))
variable (hP : Monotone P) (hU : Antitone U)
variable (hfl : ∀ s, ParabolicFiniteLength.{uG, max uG uV} (h s) (hclosed s))

include hfl in
theorem sharpFunctor_preservesFiniteLength (I : Finset ι) :
    SmoothRep.PreservesFiniteLength (sharpFunctor.{uI,uG,uV} P M U h hclosed hδ hP hU I) := by
  intro A hA
  exact sharpObject_hasFiniteLength_of_terms P M U h hclosed hδ hP hU A
    (fun s => (hfl s).1 _ ((hfl s).2.2.1 A hA)) I

/-- The finite-length action in the degree belonging to `I`. -/
def sharpAction (I : Finset ι) :=
  SmoothRep.finiteLengthAction (sharpFunctor P M U h hclosed hδ hP hU I)
    (sharpFunctor_preservesFiniteLength P M U h hclosed hδ hP hU hfl I)

instance sharpAction_additive (I : Finset ι) :
    (sharpAction P M U h hclosed hδ hP hU hfl I).Additive := by
  unfold sharpAction sharpFunctor Complex.sharpFunctor
  infer_instance

instance sharpAction_linear (I : Finset ι) :
    (sharpAction P M U h hclosed hδ hP hU hfl I).Linear ℂ := by
  unfold sharpAction sharpFunctor Complex.sharpFunctor
  infer_instance

include hfl in
theorem sharpFunctor_map_isShortExact (I : Finset ι)
    {A B C : SmoothRep.{0, uG, max uG uV} ℂ G}
    (f : A ⟶ B) (g : B ⟶ C) (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (hC : C.HasFiniteLength) (hfg : SmoothRep.IsShortExact (SmoothRep.hom f) (SmoothRep.hom g))
    (he : IsExactBeforeTerminal P M U h hclosed hδ hP hU C I) :
    SmoothRep.IsShortExact
      (SmoothRep.hom ((sharpFunctor P M U h hclosed hδ hP hU I).map f))
      (SmoothRep.hom ((sharpFunctor P M U h hclosed hδ hP hU I).map g)) :=
  Complex.terminalMap_isShortExact (removedFamily P) (removedFamily M) (removedFamily U)
    (fun s => h (Finset.univ \ s)) (fun s => hclosed (Finset.univ \ s))
    (fun s => hδ (Finset.univ \ s)) (removedFamily_antitone hP) (removedFamily_monotone hU)
    (fun s => hfl (Finset.univ \ s)) f g hA hB hC hfg (Complex.terminalDegree I) he

end StandardComplex
end Langlands.Aubert.General
