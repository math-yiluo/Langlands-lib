import Langlands.Stabilization.Ordinary.Local.BoundedApproximation
import Langlands.Global.FiniteAdelicGL.LocalFactor

/-! # Approximation for general linear blocks in Arthur III, Lemma 8.2 -/

open Langlands.Global Filter
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace BlockApproximation

variable {E : Type u} [Field E] [NumberField E] (S : Finset (FinitePlace E)) (n : ℕ)

/-- One general linear block at the archimedean places and the finite places in `S`. -/
abbrev LocalBlock :=
  (∀ v : InfinitePlace E, Matrix.GeneralLinearGroup (Fin n) (InfiniteCompletion E v)) ×
    (∀ v : S, FiniteLocalGL E n v.val)

/-- Simultaneous localization of a rational matrix. -/
def diagonal : RationalGL E n →* LocalBlock S n where
  toFun g := (fun v => Matrix.GeneralLinearGroup.map (algebraMap E (InfiniteCompletion E v)) g,
    fun v => Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E v.val)) g)
  map_one' := Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
  map_mul' _ _ := Prod.ext (funext fun _ => map_mul _ _ _) (funext fun _ => map_mul _ _ _)

/-- Both the matrix and its inverse have integral entries off `S ∪ U`. -/
def integralAway (U : Set (FinitePlace E)) : Subgroup (RationalGL E n) where
  carrier := {g | ∀ v ∉ S, v ∉ U → Matrix.GeneralLinearGroup.map
    (algebraMap E (FiniteCompletion E v)) g ∈ FiniteAdelicGL.localIntegral E n v}
  one_mem' v _ _ := by rw [map_one]; exact (FiniteAdelicGL.localIntegral E n v).one_mem
  mul_mem' {a b} ha hb v h k := by
    rw [map_mul]
    exact (FiniteAdelicGL.localIntegral E n v).mul_mem (ha v h k) (hb v h k)
  inv_mem' {a} ha v h k := by
    rw [map_inv]
    exact (FiniteAdelicGL.localIntegral E n v).inv_mem (ha v h k)

end BlockApproximation

open BlockApproximation

/-- Density for one block and vanishing on any open locus of a product of blocks
from vanishing on the indicated integral rational tuples. -/
def BoundedBlockApproximationStatement : Prop :=
  ∀ (E : Type u) [Field E] [NumberField E] (S : Finset (FinitePlace E)),
    (∀ (U : Set (FinitePlace E)), (∀ᶠ v : FinitePlace E in cofinite,
      v.asIdeal.absNorm.Prime → v ∈ U) → ∀ n : ℕ,
      Dense (diagonal S n '' (integralAway S n U : Set (RationalGL E n)))) ∧
    ∀ (F : Type v) [Field F] [NumberField F] [Algebra F E] [IsGalois F E]
      (V : Finset (FinitePlace F)) (I : Type w) [Finite I] (n : I → ℕ)
      (O : Set (∀ i, LocalBlock S (n i))) (e : (∀ i, LocalBlock S (n i)) → ℂ),
      IsOpen O → ContinuousOn e O →
      (∀ g : ∀ i, RationalGL E (n i),
        (∀ i, g i ∈ integralAway S (n i) {v | v.under (𝓞 F) ∉ V ∧
          SplitsCompletelyAt (N := E) (v.under (𝓞 F))}) →
        (fun i => diagonal S (n i) (g i)) ∈ O → e (fun i => diagonal S (n i) (g i)) = 0) →
      ∀ x ∈ O, e x = 0

end Langlands.Stabilization.Ordinary.Local
