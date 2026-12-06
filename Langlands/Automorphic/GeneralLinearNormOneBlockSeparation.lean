import Langlands.Analysis.FiniteProductL2SliceSeparation
import Langlands.Automorphic.GeneralLinearNormOneRealizedCuspidalDensity

/-! # Separation by products of realized coefficients on norm-one block quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Topology
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints GeneralLinearGroupPoints
  RestrictionSplitCentre PositiveRealTorus

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n : ℕ}
  (d : Fin (n + 1) → ℕ)

local notation "G" i => GroupScheme.GeneralLinear.groupScheme (Fin (d i + 1)) (CommRingCat.of F)
local notation "hG" i => isConnectedReductive_generalLinear F (Fin (d i + 1))
local notation "Y" i => NormOneRationalQuotient F (G i)
local notation "ν" i => normOneRationalQuotientHaarMeasure F (G i)
local notation "νπ" => Measure.pi (fun i => ν i)

private local instance (r : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) _
private local instance (r : ℕ) :
    IsAffineHom (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.isAffineHom_groupScheme (Fin (r + 1)) _
private local instance (r : ℕ) : LocallyOfFiniteType
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin (r + 1))).smooth
  inferInstance

/-- The product of split-centre-trivial realized coefficients tests an `L²` class on
the product of norm-one block quotients when its coordinate slices are cuspidal. -/
def GeneralLinearNormOneBlockSeparationStatement : Prop :=
  ∀ f : Lp ℂ 2 νπ,
    (∀ i, ∀ᵐ y ∂Measure.pi (fun j => ν (i.succAbove j)),
      ∃ w : Lp ℂ 2 (canonicalMeasure F (G i)),
        w ∈ canonicalFullAEL2CuspidalSubmodule F (G i) centralSplitTorusCharacter
          parabolicDynamic (hG i) ∧
        (fun t => f (i.insertNth t y)) =ᵐ[ν i] ⇑(canonicalToNormOneL2 F (d i) w)) →
    (∀ (S : ∀ i, CuspidalOperatorRealization F (d i)),
      (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) →
      ∀ v : ∀ i, (S i).Space,
        ∫ x : (∀ i, Y i), f x * starRingEnd ℂ (∏ i,
          ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
            (adelicHomeomorph F (d i + 1) (x i).out.val)) ∂νπ = 0) →
    f = 0

theorem generalLinearNormOneBlockSeparation :
    GeneralLinearNormOneBlockSeparationStatement F d := by
  classical
  intro f hSlice hTest
  let μ (i : Fin (n + 1)) := ν i
  let C (i : Fin (n + 1)) := normOneRealizedCuspClasses F (d i)
  apply Langlands.finiteProductL2SliceSeparation μ C f
  · intro i
    filter_upwards [hSlice i] with y hy
    obtain ⟨w, hw, hEq⟩ := hy
    exact ⟨⟨canonicalToNormOneL2 F (d i) w,
      generalLinearNormOneRealizedCuspidalDensity F (d i) w hw⟩, hEq⟩
  · intro a ha
    choose S hS v hv using ha
    have hProd : (Langlands.l2SeparatedProduct μ a : (∀ i, Y i) → ℂ) =ᵐ[νπ] fun x =>
        ∏ i, ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
          (adelicHomeomorph F (d i + 1) (x i).out.val) := by
      have hCoord := ae_all_iff.mpr (fun i => (Measure.quasiMeasurePreserving_eval μ i).ae_eq_comp (hv i))
      filter_upwards [Langlands.coeFn_l2SeparatedProduct μ a, hCoord] with x hx hxi
      exact hx.trans (Finset.prod_congr rfl fun i _ => hxi i)
    rw [← inner_conj_symm, map_eq_zero, L2.inner_def]
    exact (integral_congr_ae (hProd.mono fun x hx => by
      rw [RCLike.inner_apply, hx])).trans (hTest S hS v)

/-- Function-level separation on the product of norm-one block quotients. -/
theorem generalLinearNormOneBlockSeparation_ae
    (f : (∀ i, Y i) → ℂ) (hf : MemLp f 2 νπ)
    (hSlice : ∀ i, ∀ᵐ y ∂Measure.pi (fun j => ν (i.succAbove j)),
      ∃ w : Lp ℂ 2 (canonicalMeasure F (G i)),
        w ∈ canonicalFullAEL2CuspidalSubmodule F (G i) centralSplitTorusCharacter
          parabolicDynamic (hG i) ∧
        (fun t => f (i.insertNth t y)) =ᵐ[ν i] ⇑(canonicalToNormOneL2 F (d i) w))
    (hTest : ∀ (S : ∀ i, CuspidalOperatorRealization F (d i)),
      (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) →
      ∀ v : ∀ i, (S i).Space,
        ∫ x : (∀ i, Y i), f x * starRingEnd ℂ (∏ i,
          ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
            (adelicHomeomorph F (d i + 1) (x i).out.val)) ∂νπ = 0) :
    f =ᵐ[νπ] 0 := by
  let g := hf.toLp f
  have hg : (g : (∀ i, Y i) → ℂ) =ᵐ[νπ] f := hf.coeFn_toLp
  have hzero : g = 0 := generalLinearNormOneBlockSeparation F d g (by
    intro i
    let μ (j : Fin (n + 1)) := ν j
    let ρ := Measure.pi (fun j => ν (i.succAbove j))
    let q := MeasurableEquiv.piFinSuccAbove (fun j => Y j) i
    have hcomp := ((measurePreserving_piFinSuccAbove μ i).symm q).quasiMeasurePreserving.ae_eq_comp hg
    have hswap : MeasurePreserving Prod.swap (ρ.prod (ν i)) ((ν i).prod ρ) :=
      Measure.measurePreserving_swap
    have hcomp' : ∀ᵐ y ∂ρ, (fun t => g (i.insertNth t y)) =ᵐ[ν i]
        (fun t => f (i.insertNth t y)) :=
      Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae_eq_comp hcomp)
    filter_upwards [hSlice i, hcomp'] with y hy hgy
    obtain ⟨w, hw, hEq⟩ := hy
    exact ⟨w, hw, Filter.EventuallyEq.trans hgy hEq⟩) (by
      intro S hS v
      exact (integral_congr_ae (hg.mono fun x hx => by rw [hx])).trans (hTest S hS v))
  exact hg.symm.trans (hzero ▸ Lp.coeFn_zero ℂ 2 νπ)

end Langlands.Automorphic.DiscreteHeckeIsolation
