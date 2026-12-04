import Langlands.Shimura.Unitary.HarrisClozelPlaceTensorTopology
import Langlands.Shimura.Unitary.HarrisClozelSplitOrbital
import Langlands.Shimura.Unitary.HarrisClozelSplitUnitaryPoints
import Langlands.Shimura.Unitary.HarrisUnitaryPointTopology
import Langlands.Representation.Hecke.TestFunction

/-! # The unitary point topology at a split place -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open CategoryTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.HarrisClozel

open Langlands.HarmonicAnalysis

/-- A product over a two-element index set is the product of its two factors. -/
private def pairEvaluationContinuous {I : Type*} {G : I → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (i j : I) (hij : i ≠ j) (hcover : ∀ k, k = i ∨ k = j) :
    (∀ k, G k) ≃ₜ* G i × G j := by
  classical
  let e := pairEvaluation (G := G) i j hij hcover
  refine
    { toMulEquiv := e
      continuous_toFun := (continuous_apply i).prodMk (continuous_apply j)
      continuous_invFun := ?_ }
  have hs : (fun x : G i × G j => e.symm x) =
      fun x => Pi.mulSingle i x.1 * Pi.mulSingle j x.2 := by
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    change x = (Pi.mulSingle i x.1 i * Pi.mulSingle j x.2 i,
      Pi.mulSingle i x.1 j * Pi.mulSingle j x.2 j)
    simp [hij, hij.symm]
  have hsingle (k : I) : Continuous (Pi.mulSingle k : G k → ∀ l, G l) :=
    continuous_mulSingle k
  change Continuous fun x => e.symm x
  rw [hs]
  exact ((hsingle i).comp continuous_fst).mul ((hsingle j).comp continuous_snd)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) [FiniteDimensional F A]
  (v : Langlands.Global.FinitePlace E)

set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "Gp[" w "]" => PlaceGroupPoints F Gd (.inr w)
set_option hygiene false in
local notation "Ev" => v.adicCompletion E
set_option hygiene false in
local notation "B" => Ev ⊗[E] A
set_option hygiene false in
local notation "W" => FinitePlacesAbove F v
set_option hygiene false in
local notation "σv" => D.involution.baseChange Ev

private local instance : TopologicalSpace B := moduleTopology Ev B
private local instance (w : W) : TopologicalSpace (w.val.adicCompletion F ⊗[F] A) :=
  moduleTopology (w.val.adicCompletion F) _
private local instance (w : W) : IsModuleTopology (w.val.adicCompletion F) (w.val.adicCompletion F ⊗[F] A) :=
  ⟨rfl⟩

/-- The unit coordinates in all completed division factors above `v`, with their topologies. -/
private def divisionFactorPointsContinuous : Bˣ ≃ₜ* (∀ w : W, Gp[w.val]) := by
  let chart (w : W) := FiniteAlgebraUnits.affinePointsContinuousEquiv
    (R := w.val.adicCompletion F) (Module.finBasis F A)
  let e : (∀ w : W, (w.val.adicCompletion F ⊗[F] A)ˣ) ≃ₜ* (∀ w : W, Gp[w.val]) :=
    { toMulEquiv := MulEquiv.piCongrRight fun w => (chart w).toMulEquiv.symm
      continuous_toFun := continuous_pi fun w => (chart w).symm.continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w => (chart w).continuous.comp (continuous_apply w) }
  exact (PlaceTensor.placeUnitsContinuousEquiv (A := A) v).trans e

variable (w : Langlands.Global.FinitePlace F) [hw : w.asIdeal.LiesOver v.asIdeal]
  (hsplit : FiniteUnitary.IsSplitPlace E F v)

set_option hygiene false in
local notation "w'" => conjFinitePlace E w

/-- The two conjugate completed division factors at a split place, with their topologies. -/
private def splitFactorPointsContinuous : Bˣ ≃ₜ* Gp[w] × Gp[w'] :=
  (divisionFactorPointsContinuous (E := E) (F := F) (A := A) v).trans
    (pairEvaluationContinuous (G := fun k : W => Gp[k.1]) ⟨w, hw⟩
      ⟨w', FiniteUnitary.conjPlace_liesOver_of_liesOver v w⟩
      (fun h => (FiniteUnitary.splitPlaceConjugatePair E F v hsplit w hw).1
        (congrArg Subtype.val h))
      (fun k => ((FiniteUnitary.splitPlaceConjugatePair E F v hsplit w hw).2.2 k.1 k.2).imp
        Subtype.ext Subtype.ext))

/-- On the actual unitary scheme points, the split-place projection to the
chosen division group is a topological group isomorphism. -/
def splitUnitaryLocalPointsContinuousEquiv :
    PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v) ≃ₜ* Gp[w] := by
  let e := splitFactorPointsContinuous (E := E) (F := F) (A := A) v w hsplit
  let c := divisionLocalInvolutionContinuous D w
  let u := AlgebraInvolution.SchemeModel.unitaryAffinePointsContinuousEquiv (S := Ev)
    D.totallyRealBasis D.involution
  let q := splitUnitaryLocalPointsEquiv D v w hsplit
  have hp (x : Gp[w]) : e.symm (x, c.symm x) ∈ (σv).unitary := by
    change e.symm (x, c.symm x) = (σv).inverseUnits (e.symm (x, c.symm x))
    apply e.injective
    apply Prod.ext
    · change (e (e.symm (x, c.symm x))).1 =
        (splitFactorPoints (A := A) v w hsplit ((σv).inverseUnits (e.symm (x, c.symm x)))).1
      rw [splitFactorPoints_involution_fst]
      change (e (e.symm (x, c.symm x))).1 = c (e (e.symm (x, c.symm x))).2
      rw [e.apply_symm_apply, c.apply_symm_apply]
    · change (e (e.symm (x, c.symm x))).2 =
        (splitFactorPoints (A := A) v w hsplit ((σv).inverseUnits (e.symm (x, c.symm x)))).2
      rw [splitFactorPoints_involution_snd]
      change (e (e.symm (x, c.symm x))).2 = c.symm (e (e.symm (x, c.symm x))).1
      rw [e.apply_symm_apply]
  let p (x : Gp[w]) : (σv).unitary := ⟨e.symm (x, c.symm x), hp x⟩
  have hq (x : PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v)) :
      q x = (e (u x).val).1 := rfl
  have he (x : Gp[w]) : q.symm x = u.symm (p x) := by
    apply q.injective
    rw [q.apply_symm_apply]
    refine Eq.trans ?_ (hq _).symm
    rw [u.apply_symm_apply]
    change x = (e (e.symm (x, c.symm x))).1
    rw [e.apply_symm_apply]
  exact
    { toMulEquiv := q
      continuous_toFun := continuous_fst.comp (e.continuous.comp
        (continuous_subtype_val.comp u.continuous))
      continuous_invFun := by
        change Continuous fun x => q.symm x
        simp_rw [he]
        exact u.symm.continuous.comp
          ((e.symm.continuous.comp (continuous_id.prodMk c.symm.continuous)).subtype_mk hp) }

@[simp] theorem splitUnitaryLocalPointsContinuousEquiv_apply
    (x : PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v)) :
    splitUnitaryLocalPointsContinuousEquiv D v w hsplit x =
      splitUnitaryLocalPointsEquiv D v w hsplit x := rfl

/-- Carry the convolution test of the chosen division factor to the actual
unitary point group at the split place. -/
def splitUnitaryLocalTest :
    SchwartzBruhat (Gp[w]) ≃ₗ[ℂ]
      SchwartzBruhat (PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v)) :=
  Hecke.TestFunction.pullback (splitUnitaryLocalPointsContinuousEquiv D v w hsplit).toHomeomorph

@[simp] theorem splitUnitaryLocalTest_apply (f : SchwartzBruhat (Gp[w]))
    (x : PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v)) :
    splitUnitaryLocalTest D v w hsplit f x = f (splitUnitaryLocalPointsEquiv D v w hsplit x) := rfl

end Langlands.Shimura.HarrisClozel
