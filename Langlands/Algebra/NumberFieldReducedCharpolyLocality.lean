import Langlands.Algebra.LocalReducedCharpolyNeighborhood
import Langlands.Algebra.NumberFieldBrauerSplitting
import Langlands.Algebra.ReducedCharpolyFromSplitFactors

/-! # Realizing separable reduced characteristic polynomials over totally complex fields -/

noncomputable section

open NumberField Polynomial IsDedekindDomain
open scoped TensorProduct NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

namespace Langlands.CentralSimple
open Langlands.Global.AdelicFunctoriality

variable {F : Type u} [Field F] [NumberField F] (A : CSA.{u, u} F) (g : F[X])

/-- Elements of the completed algebra realizing the given global polynomial at a finite place. -/
def localReducedCharpolyFiber (v : Global.FinitePlace F) :=
  {a : Brauer.baseChange (v.adicCompletion F) A //
    reducedCharpoly (v.adicCompletion F) (Brauer.baseChange (v.adicCompletion F) A) a =
      g.map (algebraMap F (v.adicCompletion F))}

variable [IsTotallyComplex F]

/-- Each factor field splits the algebra, since every nonsplit finite completion
acquires a simple root of a reduced characteristic polynomial. -/
theorem isSplit_factor_of_localReducedCharpoly (hs : g.Separable)
    (hl : ∀ v : Global.FinitePlace F, ¬ Brauer.IsSplit (Brauer.baseChange (v.adicCompletion F) A) →
      Nonempty (localReducedCharpolyFiber A g v))
    (p : F[X]) [hp : Fact (Irreducible p)] (hpg : p ∣ g) :
    Brauer.IsSplit (Brauer.baseChange (AdjoinRoot p) A) := by
  let L := AdjoinRoot p
  let : FiniteDimensional F L := (AdjoinRoot.powerBasis hp.out.ne_zero).finite
  let : NumberField L := NumberField.of_module_finite F L
  let : IsTotallyComplex L := isTotallyComplex_of_algebra F L
  have hr : aeval (AdjoinRoot.root p) g = 0 := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hpg
  apply Brauer.numberFieldBrauerSplitting L (Brauer.baseChange L A)
  · intro w
    let v := Langlands.ClassFieldTheory.Global.placeBelow F w
    let : w.asIdeal.LiesOver v.asIdeal := Langlands.ClassFieldTheory.Global.liesOver_placeBelow F w
    let K := v.adicCompletion F
    let M := w.adicCompletion L
    have hsplit : Brauer.IsSplit (Brauer.baseChange M (Brauer.baseChange K A)) := by
      by_cases hv : Brauer.IsSplit (Brauer.baseChange K A)
      · exact hv.baseChange M
      obtain ⟨⟨a, ha⟩⟩ := hl v hv
      refine isSplit_baseChange_of_isRoot (Brauer.baseChange K A) M a ?_
        (algebraMap L M (AdjoinRoot.root p)) ?_
      · rw [ha]
        exact hs.map
      · rw [ha, Polynomial.IsRoot, eval_map, ← aeval_def, aeval_map_algebraMap]
        change aeval (IsScalarTower.toAlgHom F L M (AdjoinRoot.root p)) g = 0
        rw [aeval_algHom_apply, hr, map_zero]
    obtain ⟨n, hn, ⟨e⟩⟩ := hsplit
    exact ⟨n, hn, ⟨(Brauer.baseChangeTowerEquiv L M A).trans
      ((Brauer.baseChangeTowerEquiv K M A).symm.trans e)⟩⟩
  · intro w
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let : IsAlgClosed w.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
      e.toRingHom (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
    exact Brauer.isSplit_of_isAlgClosed _

/-- A monic separable polynomial of the reduced degree is realized globally if
it is realized at the nonsplit finite places. -/
theorem exists_reducedCharpoly_of_local (hm : g.Monic) (hs : g.Separable)
    (hd : g.natDegree = reducedDegree F A)
    (hl : ∀ v : Global.FinitePlace F, ¬ Brauer.IsSplit (Brauer.baseChange (v.adicCompletion F) A) →
      Nonempty (localReducedCharpolyFiber A g v)) :
    ∃ a : A, reducedCharpoly F A a = g := by
  apply exists_reducedCharpoly_eq_of_split_factors A g hm hs hd
  intro p _ hi hpg
  let : Fact (Irreducible p) := ⟨hi⟩
  exact isSplit_factor_of_localReducedCharpoly A g hs hl p hpg

end Langlands.CentralSimple
