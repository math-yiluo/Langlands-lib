import Langlands.Endoscopy.SimultaneousTransfer.BranchLifting

/-! # Descent of matching equations at a semisimple class -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
open Langlands.GroupScheme HarmonicAnalysis Weighted.OrbitalGerm
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T) (laws : DescentLaws.{u})
  (D : Set (rationalPoints Z.X.G))

/-- Source tests in the descent domain with cuspidal class. -/
def descentTests : Submodule ℂ (SchwartzBruhat (rationalPoints Z.X.G)) :=
  SchwartzBruhat.supportedIn D ⊓ (Z.diagram laws).cuspidal.comap Z.X.tests.classOf

/-- A fixed tuple whose active parameters admit regular interpolation
inside the descent domain, away from proper source orbits. -/
def regularExtension (t : (Z.diagram laws).Elliptic) : Prop :=
  Z.topFixed laws t ∧ ∃ U ⊆ D, IsOpen U ∧
    (∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
      (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ∉ U) ∧
    (∀ a ∈ closure (C.rowSupport laws t), ∀ e, Nonempty (C.BranchCover a e)) ∧
    ∀ a ∈ C.rowSupport laws t, C.labeledIn U a

variable {C laws D}

theorem regularExtension.lift [T2Space T] [ZeroDimensionalSpace T] (compat : Z.Compatible)
    {t : (Z.diagram laws).Elliptic} (ht : C.regularExtension laws D t) :
    ∃ f : descentTests (Z := Z) laws D, ∀ j, Z.rowEquation laws f.val t j := by
  obtain ⟨fixed, U, sub, ho, avoid, br, lab⟩ := ht
  obtain ⟨f, hf, hc, eq⟩ := branchLift_cuspidal laws compat t fixed br lab ho avoid
    isOpen_univ (Set.subset_univ _)
  exact ⟨⟨f, fun x hx => sub (hf hx).1, hc⟩, eq⟩

variable (C laws) (a : C.locus)

/-- Local Fourier data and row identities. The source side is read directly
from matching sums. There is no ambient transfer map in these data. -/
structure BranchDescent where
  domain : Set (rationalPoints Z.X.G)
  Y : Type w
  I : Type w
  [sourceFinite : Fintype Y]
  [targetFinite : Fintype I]
  A : Y → Tests.{u,u}
  B : I → Tests.{u,u}
  classes : RepeatedClasses Y A
  action : ∀ i, GermAction.{u,u,w} (B i)
  down : descentTests (Z := Z) laws domain →ₗ[ℂ] (∀ y, (A y).Q)
  image : LinearMap.range down = classes.compatible
  stable : ∀ i, (Z.diagram laws).Elliptic →ₗ[ℂ] (B i).Q
  transfer : ∀ i y, (A y).Q →ₗ[ℂ] (B i).Q
  coeff : I → Y → ℂˣ
  gamma : I → ℂˣ
  fourier : ∀ i y x, (action i).germ (transfer i y ((classes.gamma y : ℂ) • classes.hat y x)) =
    (gamma i : ℂ) • (action i).germ ((action i).hat (transfer i y x))
  invariant : ∀ t ∈ (Z.diagram laws).cuspidalTarget,
    ∀ i, stable i t ∈ (action i).action.invariants
  realization : ∀ i, GermAction.Realization.{u,u,w,u,u} (action i) F
  seen : I → Set Z.RowIndex
  cover : ∀ᶠ s in 𝓝 a.val, s ∈ C.locus → ∀ j, C.value laws j = s → ∃ i, j ∈ seen i
  index : ∀ i, seen i → (B i).Index
  scale : ∀ i, seen i → ℂˣ
  [topology : ∀ i, TopologicalSpace (B i).Index]
  continuous : ∀ i b, Continuous (fun k => (B i).eval k b)
  dense : ∀ i, DenseRange (index i)
  converges : ∀ i, ∀ S ∈ (action i).near, ∀ᶠ s in 𝓝 a.val, s ∈ C.locus →
    ∀ j : seen i, C.value laws j.val = s → index i j ∈ S
  sourceRow : ∀ i (j : seen i) (f : descentTests (Z := Z) laws domain),
    (Z.diagram laws).regularRow (Z.rows laws) j.val f.val =
      (scale i j : ℂ) * (B i).eval (index i j) (∑ y, (coeff i y : ℂ) • transfer i y (down f y))
  targetRow : ∀ i (j : seen i), ∀ t ∈ (Z.diagram laws).cuspidalTarget,
    (Z.diagram laws).regularEval (Z.rows laws) j.val t =
      (scale i j : ℂ) * (B i).eval (index i j) (stable i t)
  extend : ∀ i, ∀ b ∈ (action i).regularFixed, ∃ t, C.regularExtension laws domain t ∧
    (∀ j : seen i, (Z.diagram laws).regularEval (Z.rows laws) j.val t =
      (scale i j : ℂ) * (B i).eval (index i j) b) ∧
    ∀ k, k ≠ i → ∀ j : seen k, (Z.diagram laws).regularEval (Z.rows laws) j.val t = 0

attribute [instance] BranchDescent.sourceFinite BranchDescent.targetFinite

namespace BranchDescent
variable {C laws a} (L : C.BranchDescent laws a)

abbrev source := descentTests (Z := Z) laws L.domain

/-- The local linear combination of centralizer transfers. -/
def mix (i : L.I) : L.source →ₗ[ℂ] (L.B i).Q :=
  ∑ y, (L.coeff i y : ℂ) • (L.transfer i y).comp ((LinearMap.proj y).comp L.down)

theorem mix_apply (i : L.I) (f : L.source) :
    L.mix i f = ∑ y, (L.coeff i y : ℂ) • L.transfer i y (L.down f y) := by
  rw [mix, LinearMap.sum_apply]
  rfl

theorem recover (i : L.I) (f : L.source) (b : (L.B i).Q)
    (h : ∀ j : L.seen i, (Z.diagram laws).regularRow (Z.rows laws) j.val f.val =
      (L.scale i j : ℂ) * (L.B i).eval (L.index i j) b) : L.mix i f = b := by
  let := L.topology i
  apply (orbitalQuotient (L.B i)).2
  have eq := (L.dense i).equalizer (L.continuous i (L.mix i f)) (L.continuous i b)
  apply congrFun (eq ?_)
  funext j
  change (L.B i).eval (L.index i j) (L.mix i f) = (L.B i).eval (L.index i j) b
  rw [L.mix_apply]
  exact mul_left_cancel₀ (Units.ne_zero _) ((L.sourceRow i j f).symm.trans (h j))

variable [T2Space T] [ZeroDimensionalSpace T] (compat : Z.Compatible)

include compat in
theorem isolate (i : L.I) (b : (L.B i).Q) (hb : b ∈ (L.action i).regularFixed) :
    ∃ x : L.source, L.mix i x = b ∧ ∀ k, k ≠ i → L.mix k x = 0 := by
  obtain ⟨t, ht, onI, offI⟩ := L.extend i b hb
  obtain ⟨f, hf⟩ := ht.lift compat
  refine ⟨f, L.recover i f b (fun j => (hf j.val).trans (onI j)), fun k hk => ?_⟩
  apply L.recover
  intro j
  rw [map_zero, mul_zero]
  exact (hf j.val).trans (offI k hk j)

omit [T2Space T] [ZeroDimensionalSpace T] in
theorem transform (i : L.I) (x : L.source) :
    ∃ f : L.source, ∀ k, (L.action k).germ (L.mix k f) =
      (↑(L.gamma i)⁻¹ : ℂ) • (L.gamma k : ℂ) •
        (L.action k).germ ((L.action k).hat (L.mix k x)) := by
  have mem : L.down x ∈ L.classes.compatible := L.image ▸ LinearMap.mem_range_self L.down x
  have hm := L.classes.compatible.smul_mem (↑(L.gamma i)⁻¹ : ℂ) (L.classes.preserve _ mem)
  rw [← L.image] at hm
  obtain ⟨f, hf⟩ := hm
  refine ⟨f, fun k => ?_⟩
  rw [L.mix_apply, L.mix_apply, hf, map_sum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Pi.smul_apply, map_smul]
  have comp := L.fourier k y (L.down x y)
  rw [map_smul, map_smul] at comp
  rw [comp]
  simp only [smul_smul]
  congr 1
  ring

variable (t : (Z.diagram laws).Elliptic) (ht : t ∈ (Z.diagram laws).cuspidalTarget)

include compat ht in
theorem solve :
    ∃ f : L.source, ∀ i, (L.action i).germ (L.mix i f) = (L.action i).germ (L.stable i t) := by
  classical
  have one (i : L.I) : ∃ f : L.source,
      (L.action i).germ (L.mix i f) = (L.action i).germ (L.stable i t) ∧
      ∀ k, k ≠ i → (L.action k).germ (L.mix k f) = 0 := by
    obtain ⟨b, hb, eq⟩ := (L.realization i).expansion.fixed _ (L.invariant t ht i)
    obtain ⟨x, hx, hzero⟩ := L.isolate compat i b hb
    obtain ⟨f, hf⟩ := L.transform i x
    refine ⟨f, ?_, fun k hk => ?_⟩
    · rw [hf, hx, eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    · rw [hf, hzero k hk, map_zero, map_zero, smul_zero, smul_zero]
  choose f onI offI using one
  refine ⟨∑ i, f i, fun i => ?_⟩
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · exact onI i
  · intro k _ hk
    exact offI k i hk.symm
  · simp

include compat ht in
theorem near :
    ∃ f : L.source, ∀ᶠ s in 𝓝 a.val, s ∈ C.locus →
      ∀ j, C.value laws j = s → Z.rowEquation laws f.val t j := by
  obtain ⟨f, hf⟩ := L.solve compat t ht
  have vanish (i) : {k | (L.B i).eval k (L.mix i f - L.stable i t) = 0} ∈ (L.action i).near := by
    apply ((L.action i).germ_zero _).mp
    rw [map_sub, hf, sub_self]
  refine ⟨f, ?_⟩
  filter_upwards [L.cover, eventually_all.mpr fun i => L.converges i _ (vanish i)] with s hs hv
  intro hl j hj
  obtain ⟨i, hi⟩ := hs hl j hj
  let k : L.seen i := ⟨j, hi⟩
  have he : (L.B i).eval (L.index i k) (L.mix i f - L.stable i t) = 0 := hv i hl k hj
  rw [map_sub, sub_eq_zero] at he
  change (Z.diagram laws).regularRow (Z.rows laws) k.val f.val =
    (Z.diagram laws).regularEval (Z.rows laws) k.val t
  rw [L.sourceRow i k f, L.targetRow i k t ht, ← L.mix_apply, he]

end BranchDescent

/-- Regular interpolation or centralizer descent at each possible limit
of nonzero evaluations of a cuspidal tuple. -/
def BranchPatches : Prop :=
  ∀ t ∈ (Z.diagram laws).cuspidalTarget, ∀ a : C.locus,
    a.val ∈ closure (C.rowSupport laws t) →
    Nonempty (C.BranchDescent laws a) ∨
      ∃ U, IsOpen U ∧ (∀ p (q : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
        (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ∉ U) ∧
        C.labeledIn U a.val ∧ ∀ e, Nonempty (C.BranchCover a.val e)

variable [T2Space T] [ZeroDimensionalSpace T]

theorem BranchPatches.germs {C : Z.ClassChart T} {laws : DescentLaws.{u}}
    (h : C.BranchPatches laws) (compat : Z.Compatible) : C.Germs laws := by
  intro t ht a
  by_cases ha : a.val ∈ closure (C.rowSupport laws t)
  · have found : ∃ f : Z.X.tests.Test, Z.X.tests.classOf f ∈ (Z.diagram laws).cuspidal ∧
        ∀ᶠ s in 𝓝 a.val, s ∈ C.locus → ∀ j, C.value laws j = s → Z.rowEquation laws f t j := by
      rcases h t ht a ha with L | ⟨U, ho, avoid, site, br⟩
      · obtain ⟨f, hf⟩ := L.some.near compat t ht
        exact ⟨f.val, f.property.2, hf⟩
      · have fixed : Z.topFixed laws t := fun e => (ht e (Set.mem_univ _)).2
        obtain ⟨f, hf, near⟩ := site.near laws compat t fixed ho br
        let P : RegularRegion C laws :=
          ⟨U, U, Set.Subset.rfl, ho, avoid, ∅, fun _ h => False.elim h⟩
        exact ⟨f, P.cusp (P.of_regular f hf), near.mono fun _ he _ => he⟩
    obtain ⟨f, hc, sol⟩ := found
    obtain ⟨V, hv, ho, hm⟩ := mem_nhds_iff.mp sol
    exact ⟨V, hm, ho, f, fun p q _ => (Z.cuspidal_iff laws _).mp hc p q,
      fun j hl hj => hv hj hl j rfl⟩
  · refine ⟨(closure (C.rowSupport laws t))ᶜ, ha, isClosed_closure.isOpen_compl, 0,
      fun _ _ _ => map_zero _, fun j _ hj => (map_zero _).trans ?_⟩
    exact (not_ne_iff.mp fun ne => hj (subset_closure ⟨j, rfl, ne⟩)).symm

def ofBranchPatches [LocallyCompactSpace T] (R : RowLaws.{u}) (compat : Z.Compatible)
    (blocks : Z.Blocks) (forward : ∀ e, (C.parameters e).Germs)
    (h : C.BranchPatches R.toDescentLaws) : Z.EllipticData.{u,w,z} R where
  T := T
  chart := C
  forward := forward
  reverse := h.germs compat
  blocks := blocks

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.ClassChart
