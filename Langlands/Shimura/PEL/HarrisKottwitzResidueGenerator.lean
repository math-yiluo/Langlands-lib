import Langlands.Shimura.PEL.HarrisKottwitzFiniteGenerator

/-! # Descent of a geometric cyclic vector over a finite residue field -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module Matrix
open scoped Matrix

variable {k L R J : Type} [Field k] [Field L] [Algebra k L] [Ring R] [Fintype J]
    [Module R (J → k)] (ρ : R → Matrix J J k)
    (hρ : ∀ (r : R) x, ρ r *ᵥ x = r • x)
    (hc : ∀ (r : R) (c : k), ∃ s : R, ∀ x : J → k, s • x = c • r • x)

/-- The orbit of the given geometric vector spans after extending the matrices. -/
def GeometricCyclic (v : J → L) : Prop :=
  Submodule.span L (Set.range fun r : R => (ρ r).map (algebraMap k L) *ᵥ v) = ⊤

variable {I : Type} [Fintype I] (v : J → L) (hv : GeometricCyclic ρ v)
    (b : I → L) (q : I → L →ₗ[k] k)
    (hq : ∀ (c : L) j t, q j ((∑ i, q i c • b i) * v t) = q j (c * v t))

include hρ hc hv hq in
private theorem orbit_coordinates (x : J → L) :
    ∃ r : I → R, ∀ j, ∑ i, r i • (fun t => q j (b i * v t)) = fun t => q j (x t) := by
  have hx : x ∈ Submodule.span L (Set.range fun r : R =>
      (ρ r).map (algebraMap k L) *ᵥ v) := by rw [show _ = ⊤ from hv]; trivial
  suffices ∀ c : L, ∃ r : I → R, ∀ j,
      ∑ i, r i • (fun t => q j (b i * v t)) = fun t => q j (c * x t) by
    simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r,rfl⟩ := hy
    intro c
    let d := fun i => q i c
    have hrepr (t : J) (j : I) : ∑ i, d i * q j (b i * v t) = q j (c * v t) := by
      rw [← hq]
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, d]
    choose s hs using fun i => hc r (d i)
    refine ⟨s, fun j => ?_⟩
    simp only [hs, ← hρ]
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.map_apply, Finset.mul_sum, map_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, ← hrepr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  | zero =>
    intro c
    exact ⟨0, by intro j; funext t; simp⟩
  | add y z _ _ hy hz =>
    intro c
    obtain ⟨r, hr⟩ := hy c
    obtain ⟨s, hs⟩ := hz c
    refine ⟨r + s, fun j => ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hr, hs, mul_add, map_add]
    rfl
  | smul a y _ hy =>
    intro c
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hy (c * a)

include hρ hc hv in
/-- A cyclic vector over an algebraic extension of a finite field descends
when the matrix action contains the scalar multiples of its elements. -/
theorem exists_residueGenerator [Finite k] [Algebra.IsAlgebraic k L] :
    ∃ x : J → k, ∀ y : J → k, ∃ r : R, ρ r *ᵥ x = y := by
  classical
  let F := IntermediateField.adjoin k (Set.range v)
  let : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  let D := Fin (finrank k F)
  let : Nonempty D := Fin.pos_iff_nonempty.mp (finrank_pos : 0 < finrank k F)
  let e := Module.finBasis k F
  let b : D → L := fun i => algebraMap F L (e i)
  obtain ⟨p,hp⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  have hp' (x : F) : p (algebraMap F L x) = x := DFunLike.congr_fun hp x
  let q : D → L →ₗ[k] k := fun i => (e.coord i).comp (p.restrictScalars k)
  have hb (x : L) : ∑ i, q i x • b i = algebraMap F L (p x) := by
    change ∑ i, e.repr (p x) i • (F.val.toLinearMap (e i)) = F.val.toLinearMap (p x)
    simpa only [map_sum, map_smul] using congrArg F.val.toLinearMap (e.sum_repr (p x))
  have hq (c : L) (j : D) (t : J) : q j ((∑ i, q i c • b i) * v t) = q j (c * v t) := by
    let z : F := ⟨v t, IntermediateField.subset_adjoin k _ (Set.mem_range_self t)⟩
    rw [hb]
    change e.coord j (p (algebraMap F L (p c) * algebraMap F L z)) =
      e.coord j (p (c * algebraMap F L z))
    rw [← map_mul, hp', mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  let a := fun (i j : D) t => q j (b i * v t)
  have ha (x : D → J → k) : ∃ r : D → R, ∀ j, ∑ i, r i • a i j = x j := by
    let z := fun t => ∑ i, x i t • e i
    obtain ⟨r, hr⟩ := orbit_coordinates ρ hρ hc v hv b q hq (fun t => algebraMap F L (z t))
    refine ⟨r, fun j => (hr j).trans ?_⟩
    funext t
    change e.coord j (p (algebraMap F L (z t))) = x j t
    rw [hp']
    simp [z, Module.Basis.coord_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h; simp [h]
    · simp
  let w := finiteGenerator a ha
  exact ⟨w.val, fun y => (w.prop y).imp fun r h => (hρ _ _).trans h⟩

/-- Choose a cyclic vector for a scalar-stable representation from one
whose orbit spans over an algebraic extension. -/
def residueGenerator [Finite k] [Algebra.IsAlgebraic k L] [DecidableEq J]
    (f : R →+* Matrix J J k) (hs : ∀ (r : R) (c : k), ∃ s : R, f s = c • f r)
    (w : J → L) (hw : GeometricCyclic f w) :
    {x : J → k // ∀ y : J → k, ∃ r : R, f r *ᵥ x = y} := by
  let e := (Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom).comp f
  letI : Module R (J → k) := Module.compHom _ e
  have h (r : R) (z : J → k) : f r *ᵥ z = r • z := rfl
  have hc' (r : R) (c : k) : ∃ s : R, ∀ x : J → k, s • x = c • r • x := by
    obtain ⟨s,hs'⟩ := hs r c
    exact ⟨s, fun x => by rw [← h, ← h, hs', Matrix.smul_mulVec]⟩
  exact Classical.indefiniteDescription _ (exists_residueGenerator f h hc' w hw)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
