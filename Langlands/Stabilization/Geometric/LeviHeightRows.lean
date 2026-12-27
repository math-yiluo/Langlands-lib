import Langlands.Stabilization.Geometric.LeviHeightRestriction
import Langlands.Stabilization.Geometric.LeviFullRows

/-! Restricting products of finite rows of measured orbital integrals. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w t

namespace Langlands.Stabilization.Geometric.LeviMeasuredPlaces

open GeometricTests

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character} {K : ArchCompact W V}
    (D : LeviMeasuredPlaces.{u,w} ζ K) {I : V → Type t}
    (d : ∀ i, I i → (D.places.tests i).Index →₀ ℂ)

/-- Every nonzero term of the tensor row has its argument in the domain. -/
def RowInDomain (y : ∀ i, I i) : Prop :=
  ∀ q ∈ Fintype.piFinset (fun i => (d i (y i)).support), D.tuple q ∈ W.domain V (D.components q)

abbrev HeightRowIndex := {y // D.RowInDomain d y}

/-- Sum the row on the restricted index set, using the original coefficients. -/
def heightTensorRows : (D.HeightIndex → ℂ) →ₗ[ℂ] (D.HeightRowIndex d → ℂ) :=
  LinearMap.pi fun y =>
    ∑ q ∈ (Fintype.piFinset (fun i => (d i (y.val i)).support)).attach,
      (∏ i, d i (y.val i) (q.val i)) • LinearMap.proj
        (⟨q.val, y.property _ q.property⟩ : D.HeightIndex)

theorem heightTensorRows_apply (y : D.HeightRowIndex d)
    (f : (∀ i, (D.places.tests i).Index) → ℂ) (g : D.HeightIndex → ℂ)
    (h : ∀ a : D.HeightIndex, g a = f a.val) :
    D.heightTensorRows d g y = tensorRows d f y.val := by
  simp only [heightTensorRows, tensorRows, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, h]
  refine (Finset.sum_attach (Fintype.piFinset (fun i => (d i (y.val i)).support))
    (fun q : ∀ i, (D.places.tests i).Index => (∏ i, d i (y.val i) (q i)) • f q)).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext q
  simp only [Fintype.mem_piFinset]

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u})

abbrev heightRows (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (frame : HaarFrame.{u}) :=
  readOrbits (D.heightTests hV frame) (D.heightTensorRows d)

theorem heightRows_orbital (y : D.HeightRowIndex d) (f : D.fullSpace) :
    (D.heightRows d hV frame).orbital y (D.restrictHeight.rangeRestrict f) =
      (D.fullRows d frame).orbital y.val f :=
  D.heightTensorRows_apply d y (fun q => D.fullIntegral q f)
    (fun a => D.heightIntegral hV a (D.restrictHeight.rangeRestrict f))
    (fun a => D.heightIntegral_restrict hV a f)

def restrictRowClasses : (D.fullRows d frame).Q →ₗ[ℂ] (D.heightRows d hV frame).Q :=
  (D.fullRows d frame).kernel.liftQ
    ((D.heightRows d hV frame).classOf.comp D.restrictHeight.rangeRestrict) (by
      intro f hf
      change (show (D.heightRows d hV frame).Test from D.restrictHeight.rangeRestrict f) ∈
        LinearMap.ker (D.heightRows d hV frame).classOf
      rw [Tests.ker_classOf]
      apply (Submodule.mem_iInf _).mpr
      intro y
      exact (D.heightRows_orbital d hV frame y f).trans ((Submodule.mem_iInf _).mp hf y.val))

theorem restrictRowClasses_eval (y : D.HeightRowIndex d) (x : (D.fullRows d frame).Q) :
    (D.heightRows d hV frame).eval y (D.restrictRowClasses d hV frame x) =
      (D.fullRows d frame).eval y.val x := by
  obtain ⟨f,rfl⟩ := (D.fullRows d frame).kernel.mkQ_surjective x
  exact D.heightRows_orbital d hV frame y f

theorem restrictRowClasses_read (x : (D.fullTests frame).Q) :
    D.restrictRowClasses d hV frame (readClasses (D.fullTests frame) (tensorRows d) x) =
      readClasses (D.heightTests hV frame) (D.heightTensorRows d) (D.restrictClasses hV frame x) := by
  obtain ⟨f,rfl⟩ := (D.fullTests frame).kernel.mkQ_surjective x
  rfl

theorem restrictRowClasses_surjective : Function.Surjective (D.restrictRowClasses d hV frame) := by
  intro y
  obtain ⟨x,rfl⟩ := readClasses_surjective (D.heightTests hV frame) (D.heightTensorRows d) y
  obtain ⟨z,rfl⟩ := D.restrictClasses_surjective hV frame x
  exact ⟨_, D.restrictRowClasses_read d hV frame z⟩

end Langlands.Stabilization.Geometric.LeviMeasuredPlaces
