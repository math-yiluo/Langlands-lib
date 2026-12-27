import Langlands.Stabilization.Geometric.LeviFullOrbit
import Langlands.Stabilization.Geometric.LeviStableProducts

/-! # Finite orbital rows on the full product of Levi groups -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w t r

namespace Langlands.Stabilization.Geometric

section Rows
variable (A : Tests.{u,w}) {I : Type t} (R : (A.Index → ℂ) →ₗ[ℂ] (I → ℂ))

/-- Keep the same tests and measure line and read new rows of the orbital values. -/
abbrev readOrbits : Tests.{u,t} where
  Test := A.Test
  haar := A.haar
  Index := I
  orbital i := (LinearMap.proj i).comp (R.comp (LinearMap.pi A.orbital))

def readClasses : A.Q →ₗ[ℂ] (readOrbits A R).Q :=
  A.kernel.liftQ (readOrbits A R).classOf (by
    intro f hf
    have he : LinearMap.pi A.orbital f = 0 := by
      funext i
      exact (Submodule.mem_iInf _).mp hf i
    rw [Tests.ker_classOf]
    apply (Submodule.mem_iInf _).mpr
    intro i
    change R (LinearMap.pi A.orbital f) i = 0
    rw [he, map_zero, Pi.zero_apply])

@[simp] theorem readClasses_classOf (f : A.Test) :
    readClasses A R (A.classOf f) = (readOrbits A R).classOf f := rfl

theorem readClasses_values (x : A.Q) :
    regularValues (readOrbits A R) (readClasses A R x) = R (regularValues A x) := by
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
  rfl

theorem readClasses_surjective : Function.Surjective (readClasses A R) := by
  intro y
  obtain ⟨f, rfl⟩ := (readOrbits A R).kernel.mkQ_surjective y
  exact ⟨A.classOf f, rfl⟩

variable {V : Type r} [Fintype V] {X : V → Type w} {Y : V → Type t}
    (d : ∀ i, Y i → X i →₀ ℂ)

/-- The coefficients are the products of the local coefficients.
The sum is over the actual finite rectangle of supports. -/
def tensorRows : ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, Y i) → ℂ) :=
  LinearMap.pi fun y => ∑ x ∈ Fintype.piFinset (fun i => (d i (y i)).support),
    (∏ i, d i (y i) (x i)) • LinearMap.proj x

theorem tensorRows_product (z : ∀ i, X i → ℂ) :
    tensorRows d (fun x => ∏ i, z i (x i)) =
      fun y => ∏ i, actRows (d i) (z i) (y i) := by
  funext y
  simp only [tensorRows, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, actRows_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul]
  rw [Finset.prod_univ_sum (fun i => (d i (y i)).support)
    (fun i x => d i (y i) x * z i x)]
  simp only [Finset.prod_mul_distrib]

end Rows

namespace LeviMeasuredPlaces

open GeometricTests
variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V}
    (D : LeviMeasuredPlaces.{u,w} ζ K) {I : V → Type t}
    (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W) (frame : HaarFrame.{u})

abbrev localRows (i : V) := readOrbits (D.places.tests i) (actRows (d i))

abbrev fullRows (frame : HaarFrame.{u}) := readOrbits (D.fullTests frame) (tensorRows d)

def rowClass (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V)
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (c : l.Center Z W) (frame : HaarFrame.{u}) :
    D.places.functions l s →ₗ[ℂ] (D.fullRows d frame).Q :=
  (readClasses (D.fullTests frame) (tensorRows d)).comp (D.fullClass l s hp hV c frame)

def rowValues : D.places.functions l s →ₗ[ℂ] ((∀ i, I i) → ℂ) :=
  LeviEpsilon.regular (D.localRows d) D.places.embed D.places.faithful s
    (D.places.special l s) D.places.ordinary

theorem rowValues_eq (f : D.places.functions l s) :
    D.rowValues d l s f = tensorRows d (D.places.regular l s f) := by
  induction f using LeviEpsilon.functions_induction D.places.tests D.places.embed s
      (D.places.special l s) D.places.ordinary with
  | prod f v g _ _ hf =>
    refine (LeviEpsilon.regular_product (D.localRows d) D.places.embed D.places.faithful
      s (D.places.special l s) D.places.ordinary f g hf).trans ?_
    unfold LeviPlaceTests.regular
    rw [LeviEpsilon.regular_product D.places.tests _ _ _ _ _ f g hf]
    exact (tensorRows_product d (fun i x => (D.places.tests i).orbital x (g i))).symm
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ hf hg => rw [map_add, map_add, map_add, hf, hg]
  | smul _ _ hf => rw [map_smul, map_smul, map_smul, hf]

theorem rowClass_values (f : D.places.functions l s) :
    regularValues (D.fullRows d frame) (D.rowClass d l s hp hV c frame f) =
      D.rowValues d l s f := by
  exact (readClasses_values (D.fullTests frame) (tensorRows d)
    (D.fullClass l s hp hV c frame f)).trans
    ((congrArg (tensorRows d) (D.fullClass_values l s hp hV c frame f)).trans
      (D.rowValues_eq d l s f).symm)

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
