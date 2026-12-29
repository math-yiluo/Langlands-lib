import Langlands.Endoscopy.GeometricTransfer.ChamberCayleySmooth
import Langlands.Representation.RealReductive.EllipticCartanRoots

/-! # Source sectors cut out by the singular positive imaginary roots -/

noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (H →ₗ[ℝ] ℂ)}
  (T : Source R H P) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The positive roots whose characters are one at the base point. -/
def roots : Finset (H →ₗ[ℝ] ℂ) :=
  open Classical in P.filter fun β => (R.cartanRootCharacter H β T.x.val.1 : ℂ) = 1

theorem mem_roots {β : H →ₗ[ℝ] ℂ} : β ∈ T.roots ↔ β ∈ P ∧
    (R.cartanRootCharacter H β T.x.val.1 : ℂ) = 1 := Finset.mem_filter

def root (i : Fin T.roots.card) : H →ₗ[ℝ] ℂ := T.roots.equivFin.symm i

theorem positive (i : Fin T.roots.card) : T.root i ∈ P :=
  (T.mem_roots.mp (T.roots.equivFin.symm i).property).1

theorem singular (i : Fin T.roots.card) :
    (R.cartanRootCharacter H (T.root i) T.x.val.1 : ℂ) = 1 :=
  (T.mem_roots.mp (T.roots.equivFin.symm i).property).2

theorem root_injective : Function.Injective T.root := fun _ _ h =>
  T.roots.equivFin.symm.injective (Subtype.ext h)

theorem exists_index {β : H →ₗ[ℝ] ℂ} (hb : β ∈ P)
    (hx : (R.cartanRootCharacter H β T.x.val.1 : ℂ) = 1) : ∃ i, T.root i = β := by
  refine ⟨T.roots.equivFin ⟨β, T.mem_roots.mpr ⟨hb, hx⟩⟩, ?_⟩
  simp [root]

/-- Source coordinates may discard directions annihilated by every singular
root. The real forms are normalized by their exact pullbacks. -/
structure Coordinates (T : Source R H P) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U
  onto : Function.Surjective M
  imaginary : ∀ i, R.IsImaginaryCartanRoot H (T.root i)
  form : Fin T.roots.card → U →L[ℝ] ℝ
  pull : ∀ i z, form i (M z) = (T.root i (R.cartanZeroToCartan H z)).im

/-- On an elliptic Cartan every root is imaginary. For a quotient by
directions killed by the singular roots the forms descend along a section. -/
theorem coordinates [FiniteDimensional ℝ U] (hH : R.IsEllipticCartan H)
    (M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U) (hm : Function.Surjective M)
    (hk : ∀ β ∈ T.roots, ∀ z, M z = 0 → β (R.cartanZeroToCartan H z) = 0) :
    ∃ C : T.Coordinates U, C.M = M := by
  obtain ⟨s, hs⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hm)
  have he : ∀ y, M (s y) = y := LinearMap.congr_fun hs
  refine ⟨⟨M, hm, fun i => isImaginaryCartanRoot_of_isEllipticCartan hH
    ((T.pos.1 _).mpr (.inl (T.positive i))), fun i =>
      (Complex.imCLM.comp (rootCLM (T.root i))).comp s.toContinuousLinearMap, ?_⟩, rfl⟩
  intro i z
  have h := hk _ (T.roots.equivFin.symm i).property (s (M z) - z) (by rw [map_sub, he, sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact congrArg Complex.im h

variable {T}
namespace Coordinates
variable (C : T.Coordinates U)

theorem ne (i : Fin T.roots.card) : C.form i ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_apply_cartanZeroToCartan_ne_zero T.connected T.cartan (C.imaginary i).1
  intro h
  exact hz (Complex.ext ((C.imaginary i).2 _) ((C.pull i z).symm.trans (by rw [h]; rfl)))

private theorem first {i j : Fin T.roots.card} (hne : i ≠ j) {a b : ℝ}
    (h : a • C.form i + b • C.form j = 0) : a = 0 := by
  by_contra ha
  have hk : ∀ z : R.cartanZeroLieAlgebra H, (T.root j (R.cartanZeroToCartan H z)).im = 0 →
      T.root i (R.cartanZeroToCartan H z) = 0 := by
    intro z hz
    apply Complex.ext ((C.imaginary i).2 _)
    have he := DFunLike.congr_fun h (C.M z)
    change a * C.form i (C.M z) + b * C.form j (C.M z) = 0 at he
    rw [C.pull, C.pull, hz, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left ha
  rcases eq_or_eq_neg_of_forall_im_eq_zero T.connected T.cartan (C.imaginary j)
      (C.imaginary i).1 hk with he | he
  · exact hne (T.root_injective he)
  · exact T.pos.2.1 _ (T.positive j) (he ▸ T.positive i)

/-- The walls indexed by the singular positive roots, with independence
following from reducedness on the Cartan of the zero group. -/
def walls : Walls U where
  I := Fin T.roots.card
  form := C.form
  ne := C.ne
  independent _ _ h _ _ he := ⟨C.first h he, C.first h.symm ((add_comm _ _).trans he)⟩

set_option maxHeartbeats 1000000

/-- Near the origin the arrangement cuts out exactly the regular locus. -/
theorem regular_iff : ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
    T.x * R.rhoCoverExp T.connected T.cartan T.pos z ∈ R.rhoCoverRegularSet H P ↔
      C.M z ∈ C.walls.regular := by
  obtain ⟨ρ, hp, hρ⟩ := exists_ball_chartRoot T.x
  filter_upwards [Metric.ball_mem_nhds _ hp] with z hz
  have e (β) (hb : β ∈ P) := cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot
    T.connected T.cartan T.pos T.x hb z
  constructor
  · intro h i hz
    exact regular_im_ne T.connected T.cartan T.pos (C.imaginary i) (T.singular i) h
      ((C.pull i z).symm.trans hz)
  · intro h β hb he
    rw [e β hb, chartRoot_eq_one_iff hρ hz hb, chartRoot_zero] at he
    obtain ⟨i, rfl⟩ := T.exists_index hb he.1
    exact h i ((C.pull i z).trans (by rw [he.2, Complex.zero_im]))

variable {X : R.cartanZeroLieAlgebra H} {v : U} {i : Fin T.roots.card}

theorem transverse (hx : C.M X = v) (hv : v ∈ C.walls.simple) (hi : C.form i v = 0)
    {β : H →ₗ[ℝ] ℂ} (hb : β ∈ P) (he : (R.cartanRootCharacter H β T.x.val.1 : ℂ) = 1)
    (hn : β ≠ T.root i) : β (R.cartanZeroToCartan H X) ≠ 0 := by
  obtain ⟨j, rfl⟩ := T.exists_index hb he
  have hji : j ≠ i := fun h => hn (congrArg T.root h)
  have h := (hv.2 j i hji).resolve_right (not_not.mpr hi)
  intro hz
  apply h
  change C.form j v = 0
  rw [← hx, C.pull, hz, Complex.zero_im]

/-- At a simple point the absence of a noncompact root for the single
vanishing form suffices for smooth comparison. -/
theorem avoids (hx : C.M X = v) (hv : v ∈ C.walls.simple) (hi : C.form i v = 0)
    (hn : ¬R.IsNoncompactImaginaryCartanRoot H (T.root i)) : T.Avoids X := by
  intro β hb hβ he
  exact C.transverse hx hv hi hb he (fun h => hn (h ▸ hβ))

/-- In the noncompact case the same direction produces the root data
for the construction of a Cayley wall. -/
def rootRay (hx : C.M X = v) (hv : v ∈ C.walls.simple) (hi : C.form i v = 0)
    (hn : R.IsNoncompactImaginaryCartanRoot H (T.root i)) : RootRay R H P where
  connected := T.connected
  cartan := T.cartan
  pos := T.pos
  α := T.root i
  imaginary := hn
  x := T.x
  X := X
  base := T.singular i
  tangent := Complex.ext ((C.imaginary i).2 _) ((C.pull i X).symm.trans (by rw [hx, hi, Complex.zero_im]))
  transverse _ hb he _ hs := C.transverse hx hv hi hb hs he

end Coordinates
end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
