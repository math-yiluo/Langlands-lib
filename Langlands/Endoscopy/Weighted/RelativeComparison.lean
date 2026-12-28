import Langlands.Endoscopy.Weighted.RelativeClass
import Langlands.GroupScheme.Dynamic.Functoriality

/-! # Equisingularity under geometric matching and folded root comparisons -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Endoscopy.Weighted.RelativeBlock

universe t u s
variable {K : Type t} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] {M : SubgroupFunctor H} {y : H ≅ H}

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

/-- A vector returning to its own line with multiplier `r` and a coordinate
which sees its first term but kills the Levi and the other terms. -/
structure TransverseCycle (M : SubgroupFunctor H) (y : H ≅ H) (r : K) where
  n : ℕ
  pos : 0 < n
  v : Additive (lieKernel H K)
  coord : Additive (lieKernel H K) →ₗ[K] K
  nonzero : coord v ≠ 0
  levi : ∀ X ∈ tangentSubmodule M, coord X = 0
  others : ∀ i : ℕ, i < n → i ≠ 0 → coord ((Lie.targetMapLinear y.hom K ^ i) v) = 0
  cycle : (Lie.targetMapLinear y.hom K ^ n) v = r • v

/-- The norm case uses one cycle. For a doubled norm we keep the two
cycles with opposite multipliers. -/
inductive FoldedValue (M : SubgroupFunctor H) (y : H ≅ H) : K → Type t
  | single {r : K} (a : TransverseCycle M y r) : FoldedValue M y r
  | double {r : K} (a : TransverseCycle M y r) (b : TransverseCycle M y (-r)) :
      FoldedValue M y (r ^ 2)

variable [CharZero K] [LocallyOfFiniteType H.X.hom]

theorem TransverseCycle.ne_one {r : K} (a : TransverseCycle M y r) (h : Equisingular M y) :
    r ≠ 1 := by
  rintro rfl
  let f := Lie.targetMapLinear y.hom K
  let v : ℕ → Additive (lieKernel H K) := fun i => (f ^ i) a.v
  have hv (i : ℕ) : f (v i) = v (i+1) := by
    rw [show v (i+1) = (f ^ (i+1)) a.v from rfl, pow_succ']
    rfl
  have hs : f (∑ i ∈ Finset.range a.n, v i) = ∑ i ∈ Finset.range a.n, v i := by
    rw [map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [hv]
    rw [Finset.sum_range_sub]
    change (Lie.targetMapLinear y.hom K ^ a.n) a.v - (f ^ 0) a.v = 0
    rw [a.cycle, one_smul, pow_zero, Module.End.one_apply, sub_self]
  have he := a.levi _ (h.fixed_mem hs)
  rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr a.pos)
    (fun i hi hi0 => a.others i (Finset.mem_range.mp hi) hi0)] at he
  exact a.nonzero (by simpa only [v, pow_zero, Module.End.one_apply] using he)

theorem FoldedValue.ne_one {r : K} (a : FoldedValue M y r) (h : Equisingular M y) : r ≠ 1 := by
  cases a with
  | single a => exact a.ne_one h
  | double a b =>
    refine sq_ne_one_iff.mpr ⟨a.ne_one h, fun hr => b.ne_one h ?_⟩
    rw [hr, neg_neg]

variable {F : Type t} [Field F] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {σ : G ≅ G}

local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "Tk" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T
local notation "Gk" => Functor.obj (bc) G

/-- An ordinary geometric intertwiner, or separating eigen-coordinates on
the transverse space of an auxiliary group with the indicated norm values. -/
inductive Comparison (M : SubgroupFunctor H) (y : H ≅ H) (hσ : i ≫ σ.hom = i) where
  | ordinary (j : Gk ⟶ H) (levi : M.comap j ≤ torusCentralizer (T := Tk) ((bc).map i))
      (comm : ((bc).mapIso σ).hom ≫ j = j ≫ y.hom)
  | auxiliary (coordinates : ∀ X : transverse i, X ≠ 0 →
      ∃ (q : transverse i →ₛₗ[algebraMap F K] K) (r : K), q X ≠ 0 ∧
        (∀ Z, q (action hσ Z) = r * q Z) ∧ Nonempty (FoldedValue M y r))

local instance : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance : LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change LocallyOfFiniteType (pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

theorem Comparison.ne_zero {hσ : i ≫ σ.hom = i} (c : Comparison M y hσ)
    (hT : IsSplitTorus T.toGrp) (h : Equisingular M y) : delta hσ ≠ 0 := by
  cases c with
  | ordinary j levi comm =>
    have hf : (bc).map i ≫ ((bc).mapIso σ).hom = (bc).map i := by
      rw [Functor.mapIso_hom, ← Functor.map_comp, hσ]
    have ht := hT.baseChange (algebraBaseMap F K)
    have he : Equisingular (torusCentralizer (T := Tk) ((bc).map i)) ((bc).mapIso σ) := by
      apply equisingular_of_fixed (splitTorusCentralizer_isClosedRepresentable_overRing _ ht)
      intro X hX
      apply levi
      apply h.fixed_mem (X := Lie.targetMapLinear j K X)
      simpa only [Lie.targetMapLinear_comp, LinearMap.comp_apply, hX] using
        congrArg (fun a => Lie.targetMapLinear a K X) comm.symm
    have hd := (equisingular_iff ht hf).mp he
    rw [← delta_extension hT hσ hf] at hd
    exact fun hz => hd (by rw [hz, map_zero])
  | auxiliary coordinates =>
    rw [delta_ne_zero_iff]
    intro X hX
    by_contra hn
    obtain ⟨q, r, hq, he, ⟨hr⟩⟩ := coordinates X hn
    apply hr.ne_one h
    apply mul_right_cancel₀ hq
    rw [← he, hX, one_mul]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] {X : Type u} [TopologicalSpace X] {Y : Type s} [TopologicalSpace Y]
  {j : X → rationalPoints G} {π : X → Y} {θ : G ≅ G}
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  (C : ClassChart θ χ j π)

/-- Match just one specialization over the indicated label. -/
def ClassChart.Matched (M : SubgroupFunctor H) (y : H ≅ H) (c : Y) : Prop :=
  ∃ x, π x = c ∧ Nonempty (Comparison M y (C.fixed (C.ss x)))

theorem ClassChart.Matched.ne_zero {c : Y} (m : C.Matched M y c) (h : Equisingular M y) :
    C.value c ≠ 0 := by
  obtain ⟨x, rfl, ⟨a⟩⟩ := m
  rw [← C.determinant]
  exact a.ne_zero isSplitTorus_gm h

end Langlands.Endoscopy.Weighted.RelativeBlock
