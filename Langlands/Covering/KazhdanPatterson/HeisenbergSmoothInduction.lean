import Langlands.Covering.KazhdanPatterson.HeisenbergStoneVonNeumann
import Langlands.Representation.Filtration.CentralCharacterHom
import Langlands.Representation.Induction.Definitions
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Topology.Nonarchimedean.Subgroup
import Langlands.Weil.Representation.Induction

/-!
# Smooth induction from a Lagrangian subgroup of a group of Heisenberg type

Let `N` be a Hausdorff nonarchimedean topological group, `A` a subgroup with `(N, A)` of
Heisenberg type (`IsHeisenbergType A`), `L` a Lagrangian subgroup of `N` and `θ` a continuous
character of `L` injective on `A`. Then:

* `L` is open in `N`: it is its own centralizer, hence closed, and it contains the centre, which
  has finite index;
* every vector of the coinduction `Ind_L^N θ` is smooth (`isSmooth_coind_lagrangian`): the
  function supported on `L` and equal to `θ` there is fixed by the open kernel of `θ`, so the
  smooth vectors form a nonzero subrepresentation of the irreducible Stone–von Neumann
  representation;
* hence the smooth induction of `θ` from `L` is the Stone–von Neumann representation; it is
  irreducible, finite-dimensional, and the centre acts on it through `θ`;
* for every irreducible representation `π` of `N` on which the centre acts through `θ`, the
  intertwiners from `π` to the smooth induction of `θ` form a line
  (`rank_intertwiningMap_smoothInduced`), by the Stone–von Neumann theorem and Schur's lemma.
-/

noncomputable section

open Subgroup Representation
open scoped commutatorElement

namespace Langlands.KazhdanPatterson

universe u uV

section Group

variable {N : Type u} [Group N]

/-- If every commutator lies in a central subgroup `A` killed by `n`, then `n`-th powers are
central: conjugation by `x` multiplies `z` by the central element `⁅x, z⁆`, so conjugation by
`x ^ n` multiplies it by `⁅x, z⁆ ^ n = 1`. -/
theorem pow_mem_center_of_commutator_mem {A : Subgroup N} (hA : A ≤ center N)
    (hc : ∀ x y : N, ⁅x, y⁆ ∈ A) {n : ℕ} (hn : ∀ a ∈ A, a ^ n = 1) (x : N) :
    x ^ n ∈ center N := by
  rw [mem_center_iff]
  intro z
  set c := ⁅x, z⁆ with hcdef
  have hxc : Commute x c := mem_center_iff.mp (hA (hc x z)) x
  have hxz : x * z = c * z * x := by
    rw [hcdef, commutatorElement_def]
    group
  have key : ∀ k : ℕ, x ^ k * z = c ^ k * z * x ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x ^ (k + 1) * z = x * (x ^ k * z) := by rw [pow_succ', mul_assoc]
        _ = x * c ^ k * z * x ^ k := by rw [ih]; simp only [mul_assoc]
        _ = c ^ k * x * z * x ^ k := by rw [(hxc.pow_right k).eq]
        _ = c ^ k * (x * z) * x ^ k := by simp only [mul_assoc]
        _ = c ^ k * (c * z * x) * x ^ k := by rw [hxz]
        _ = c ^ (k + 1) * z * x ^ (k + 1) := by
          rw [pow_succ c k, pow_succ' x k]
          simp only [mul_assoc]
  rw [key n, hn c (hc x z), one_mul]

end Group

section Delta

variable {N : Type u} [Group N] {L : Subgroup N} (θ : L →* ℂˣ)

open scoped Classical in
/-- The function on `N` supported on `L` and equal to `θ` there, as a vector of `Ind_L^N θ`. -/
def lagrangianDelta : coindV L.subtype (characterRepresentation θ) :=
  ⟨fun y => if h : y ∈ L then ((θ ⟨y, h⟩ : ℂˣ) : ℂ) else 0, by
    intro l y
    by_cases hy : y ∈ L
    · have hly : L.subtype l * y ∈ L := L.mul_mem l.2 hy
      simp only [dite_eq_left hly, dite_eq_left hy]
      change ((θ ⟨(l : N) * y, hly⟩ : ℂˣ) : ℂ) = ((θ l : ℂˣ) : ℂ) • ((θ ⟨y, hy⟩ : ℂˣ) : ℂ)
      rw [smul_eq_mul, ← Units.val_mul, ← map_mul]
      rfl
    · have hly : L.subtype l * y ∉ L := fun h => hy (by
        simpa using L.mul_mem (L.inv_mem l.2) h)
      simp only [dite_eq_right hly, dite_eq_right hy, map_zero]⟩

theorem lagrangianDelta_apply_of_mem {y : N} (hy : y ∈ L) :
    (lagrangianDelta θ).1 y = ((θ ⟨y, hy⟩ : ℂˣ) : ℂ) := by
  unfold lagrangianDelta
  exact dite_eq_left hy

theorem lagrangianDelta_apply_of_not_mem {y : N} (hy : y ∉ L) : (lagrangianDelta θ).1 y = 0 := by
  unfold lagrangianDelta
  exact dite_eq_right hy

theorem lagrangianDelta_ne_zero : lagrangianDelta θ ≠ 0 := by
  intro h
  have h1 : (lagrangianDelta θ).1 1 = 0 := by rw [h]; rfl
  rw [lagrangianDelta_apply_of_mem θ L.one_mem] at h1
  exact Units.ne_zero _ h1

end Delta

section Closed

variable {N : Type u} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  {A : Subgroup N} (hN : IsHeisenbergType A) {L : Subgroup N} (hLag : IsLagrangian L)

include hLag in
/-- A Lagrangian subgroup is its own centralizer, hence closed. -/
theorem IsLagrangian.isClosed : IsClosed (L : Set N) := by
  have h : centralizer (L : Set N) = L := hLag
  rw [← h]
  exact Set.isClosed_centralizer (L : Set N)

include hN hLag in
/-- A Lagrangian subgroup is open: it is closed and of finite index. -/
theorem IsHeisenbergType.isOpen_lagrangian : IsOpen (L : Set N) := by
  have : (center N).FiniteIndex := hN.isSpecialPair.finiteIndex
  have : L.FiniteIndex := Subgroup.finiteIndex_of_le hLag.center_le
  exact L.isOpen_of_isClosed_of_finiteIndex hLag.isClosed

end Closed

section Smooth

variable {N : Type u} [Group N] [TopologicalSpace N] [NonarchimedeanGroup N] [T2Space N]
  {A : Subgroup N} (hN : IsHeisenbergType A) {L : Subgroup N} (hLag : IsLagrangian L)
  (θ : L →* ℂˣ)

include hN hLag in
/-- The kernel of a continuous character of a Lagrangian subgroup is open in `N`. -/
theorem IsHeisenbergType.isOpen_map_ker (hθc : Continuous θ) :
    IsOpen ((θ.ker.map L.subtype : Subgroup N) : Set N) := by
  have h₁ : IsOpen (θ.ker : Set L) := isOpen_ker_of_continuous_complex_character θ hθc
  rw [coe_map]
  exact (hN.isOpen_lagrangian hLag).isOpenMap_subtype_val _ h₁

include hN hLag in
/-- The function supported on `L` and equal to `θ` there is fixed by the kernel of `θ`, which is
open, so it is a smooth vector. -/
theorem lagrangianDelta_mem_smoothVectors (hθc : Continuous θ) :
    lagrangianDelta θ ∈ smoothVectors (coind L.subtype (characterRepresentation θ)) := by
  refine ⟨⟨θ.ker.map L.subtype, hN.isOpen_map_ker hLag θ hθc⟩, ?_⟩
  rw [fixedVectors, mem_invariants]
  rintro ⟨k, hk⟩
  obtain ⟨l, hl, rfl⟩ := mem_map.mp hk
  apply Subtype.ext
  funext y
  change (lagrangianDelta θ).1 (y * l) = (lagrangianDelta θ).1 y
  by_cases hy : y ∈ L
  · have hyl : y * (l : N) ∈ L := L.mul_mem hy l.2
    rw [lagrangianDelta_apply_of_mem θ hyl, lagrangianDelta_apply_of_mem θ hy]
    change ((θ (⟨y, hy⟩ * l) : ℂˣ) : ℂ) = _
    rw [map_mul, MonoidHom.mem_ker.mp hl, mul_one]
  · have hyl : y * (l : N) ∉ L := fun h => hy (by simpa using L.mul_mem h (L.inv_mem l.2))
    rw [lagrangianDelta_apply_of_not_mem θ hyl, lagrangianDelta_apply_of_not_mem θ hy]

variable (hθ : Function.Injective (θ.comp (Subgroup.inclusion (hN.le_of_isLagrangian hLag))))

include hθ in
/-- Every vector of `Ind_L^N θ` is smooth: the smooth vectors form a nonzero subrepresentation of
the irreducible Stone–von Neumann representation. -/
theorem isSmooth_coind_lagrangian (hθc : Continuous θ) :
    IsSmooth (coind L.subtype (characterRepresentation θ)) := by
  have hirr := isIrreducible_stoneVonNeumannRepresentation hN hLag θ hθ
  have hne : smoothSubrepresentation (coind L.subtype (characterRepresentation θ)) ≠ ⊥ := by
    intro h
    have hmem : lagrangianDelta θ ∈
        (smoothSubrepresentation (coind L.subtype (characterRepresentation θ))).toSubmodule :=
      lagrangianDelta_mem_smoothVectors hN hLag θ hθc
    rw [h] at hmem
    exact lagrangianDelta_ne_zero θ ((Submodule.mem_bot ℂ).mp hmem)
  have htop := (IsSimpleOrder.eq_bot_or_eq_top
    (smoothSubrepresentation (coind L.subtype (characterRepresentation θ)))).resolve_left hne
  intro v
  have hv : v ∈ (smoothSubrepresentation
      (coind L.subtype (characterRepresentation θ))).toSubmodule := by
    rw [htop]
    exact Submodule.mem_top
  exact hv

/-- The smooth induction of `θ` from `L` is the Stone–von Neumann representation `Ind_L^N θ`. -/
def smoothInducedLagrangianEquiv (hθc : Continuous θ) :
    (Induction.smoothInduced L (characterRepresentation θ)).Equiv
      (stoneVonNeumannRepresentation L θ) :=
  smoothEquiv (isSmooth_coind_lagrangian hN hLag θ hθ hθc)

include hθ in
/-- The smooth induction of `θ` from `L` is irreducible. -/
theorem isIrreducible_smoothInduced_lagrangian (hθc : Continuous θ) :
    (Induction.smoothInduced L (characterRepresentation θ)).IsIrreducible := by
  have hi := isIrreducible_stoneVonNeumannRepresentation hN hLag θ hθ
  let e := (smoothInducedLagrangianEquiv hN hLag θ hθ hθc).symm
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hi ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap)
    e.bijective).mp hi

omit [T2Space N] in
/-- The centre acts on the smooth induction of `θ` from `L` through `θ`. -/
theorem smoothInduced_lagrangian_apply_of_mem_center {z : N} (hz : z ∈ center N)
    (f : Induction.SmoothFunctions L (characterRepresentation θ)) :
    Induction.smoothInduced L (characterRepresentation θ) z f =
      ((θ ⟨z, hLag.center_le hz⟩ : ℂˣ) : ℂ) • f := by
  apply Subtype.ext
  exact stoneVonNeumannRepresentation_apply_of_mem_center θ hz (hLag.center_le hz) f.1

omit [NonarchimedeanGroup N] [T2Space N] in
include hN hLag in
/-- The smooth induction of `θ` from `L` is finite-dimensional. -/
theorem finiteDimensional_smoothInduced_lagrangian :
    FiniteDimensional ℂ (Induction.SmoothFunctions L (characterRepresentation θ)) := by
  have : (center N).FiniteIndex := hN.isSpecialPair.finiteIndex
  have : L.FiniteIndex := Subgroup.finiteIndex_of_le hLag.center_le
  have : FiniteDimensional ℂ (coindV L.subtype (characterRepresentation θ)) :=
    FiniteRepresentation.finite_coindV L (FiniteRepresentation.of (characterRepresentation θ))
  infer_instance

include hθ in
/-- **Stone–von Neumann and Schur**: for every irreducible representation `π` of `N` on which the
centre acts through `θ`, the intertwiners from `π` to the smooth induction of `θ` from `L` form
a line. -/
theorem rank_intertwiningMap_smoothInduced (hθc : Continuous θ) {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ N V) (hπi : π.IsIrreducible)
    (hπ : ∀ (z : N) (hz : z ∈ center N) (v : V), π z v = (θ ⟨z, hLag.center_le hz⟩ : ℂ) • v) :
    Module.rank ℂ (π.IntertwiningMap (Induction.smoothInduced L (characterRepresentation θ))) =
      1 := by
  obtain ⟨e₁⟩ := nonempty_equiv_stoneVonNeumannRepresentation hN hLag θ hθ π hπi hπ
  let e₂ := smoothInducedLagrangianEquiv hN hLag θ hθ hθc
  have := finiteDimensional_smoothInduced_lagrangian hN hLag θ
  have := isIrreducible_smoothInduced_lagrangian hN hLag θ hθ hθc
  have hY := (LinearEquiv.ofBijective (Algebra.linearMap ℂ _)
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := Induction.smoothInduced L (characterRepresentation θ)))).lift_rank_eq
  rw [Module.rank_self, Cardinal.lift_one, Cardinal.lift_uzero] at hY
  have h := (CentralCharacterSplitting.intertwiningMapCongrLeft
    (π := Induction.smoothInduced L (characterRepresentation θ)) (e₁.trans e₂.symm)).lift_rank_eq
  rw [← hY, Cardinal.lift_one, Cardinal.lift_eq_one] at h
  exact h

end Smooth

end Langlands.KazhdanPatterson
