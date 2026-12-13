import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.TraceFormula.L2Factorization.TraceTransfer

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.GroupScheme Langlands.HarmonicAnalysis

variable (K : Type) [Field K] [NumberField K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- Restricted product with subgroup indicators off the specified set. -/
def restrictedTest (S : Finset (Place K)) (φ : ∀ i, PlaceGroupPoints K G i → ℂ)
    (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) : AdelicGroupPoints K G → ℂ :=
  {y : AdelicGroupPoints K G | ∀ i ∉ S, atPlace K G i y ∈ U i}.indicator
    (fun y => ∏ i ∈ S, φ i (atPlace K G i y))

theorem restrictedTest_factorization (S : Finset (Place K)) (φ : ∀ i, PlaceGroupPoints K G i → ℂ)
    (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) :
    IsAdelicFactorization K S φ U (restrictedTest K S φ U) := fun _ => rfl

variable [IsAffine G.X.left]

/-- The factor on the full infinite group obtained by multiplying the infinite tests. -/
def infiniteProductTest (φ : ∀ i, PlaceGroupPoints K G i → ℂ) :
    InfiniteAdelicGroupPoints K G → ℂ :=
  fun x => ∏ w, φ (.inl w) (InfiniteAdelicGroupPoints.atPlace K G w x)

/-- The same adelic function in the coordinates used to compute traces on irreducible
summands. The finite functions and subgroups need only agree where they are used. -/
theorem restrictedTest_eq_spectral (S : Finset (FinitePlace K))
    (φ : ∀ i, PlaceGroupPoints K G i → ℂ) (U : ∀ i, Subgroup (PlaceGroupPoints K G i))
    (V : ∀ p : FinitePlace K, OpenSubgroup (PlaceGroupPoints K G (.inr p)))
    (hV : ∀ p ∉ S, (V p).toSubgroup = U (.inr p))
    (f : ∀ p : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K G (.inr p)))
    (hf : ∀ p ∈ S, ⇑(f p) = φ (.inr p)) :
    restrictedTest K (Finset.univ.disjSum S) φ U =
      L2Factorization.restrictedTest K G V (infiniteProductTest K φ) f S := by
  funext x
  have hmem : (∀ i ∉ Finset.univ.disjSum S, atPlace K G i x ∈ U i) ↔
      ∀ p ∉ S, atPlace K G (.inr p) x ∈ V p := by
    constructor
    · intro hx p hp
      change atPlace K G (.inr p) x ∈ (V p).toSubgroup
      rw [hV p hp]
      exact hx _ fun h => hp (Finset.inr_mem_disjSum.mp h)
    · rintro hx (w | p) hi
      · exact (hi (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))).elim
      · have hp : p ∉ S := fun h => hi (Finset.inr_mem_disjSum.mpr h)
        rw [← hV p hp]
        exact hx p hp
  have hinf (w : NumberField.InfinitePlace K) : atPlace K G (.inl w) x =
      InfiniteAdelicGroupPoints.atPlace K G w (infinite K G x) :=
    atInfinitePlace_eq_atPlace_infinite K G w x
  have hprod : (∏ p ∈ S, f p (atPlace K G (.inr p) x)) =
      ∏ p ∈ S, φ (.inr p) (atPlace K G (.inr p) x) :=
    Finset.prod_congr rfl fun p hp => congrFun (hf p hp) _
  simp only [restrictedTest, L2Factorization.restrictedTest, Set.indicator, Set.mem_ofPred_eq,
    hmem, Finset.prod_disjSum, infiniteProductTest, hinf, hprod]

end Langlands.Shimura.HarrisClozel
