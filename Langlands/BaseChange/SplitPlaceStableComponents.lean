import Langlands.BaseChange.SplitPlaceCompletionCoordinates
import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.FiniteLocalCMTransport
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement

/-!
# Local components of a stable cusp at the coordinates of a split place

`SplitPlaceStableComponentsStatement`: at a finite place where `L/K` is cyclic-shift split for
`σ`, the local components of a presentation of a `σ`-stable cusp at the places above it, read
on `GL_{r+1}(K_p)` through the completed inclusions in the actual completion coordinates of
`SplitPlaceCompletionCoordinatesStatement`, are all equivalent. `splitPlaceStableComponents`
proves it. See the paired Markdown.
-/

noncomputable section

universe u v uW

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality IsDedekindDomain Langlands.Automorphic
open Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
open scoped NumberField FiniteExtension TensorProduct BigOperators

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K)

/-- The `w`-component of `finiteTensorMap p` after `id ⊗ σ` is the completed transport along `σ`
of the component at the place `finitePlaceEquiv σ w`. -/
theorem finiteTensorMap_congr_apply (σ : L ≃ₐ[K] L) (w : FinitePlacesAbove L p)
    (y : p.adicCompletion K ⊗[K] L) :
    haveI := w.2
    finiteTensorMap p (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) w =
      finiteCompletionEquiv σ.toRingEquiv w.1
        (finiteTensorMap p y ⟨finitePlaceEquiv σ.toRingEquiv w.1,
          liesOver_finitePlaceEquiv σ p w.1⟩) := by
  haveI := w.2
  haveI := liesOver_finitePlaceEquiv σ p w.1
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    simp only [finiteTensorMap_tmul]
    rw [map_mul, finiteCompletionEquiv_completionMap, finiteCompletionEquiv_coe]
    rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- In split coordinates, `σ` moves the place `ι (i + 1)` to the place `ι i`. -/
theorem finitePlaceEquiv_placeEnumeration (σ : L ≃ₐ[K] L) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y))
    (i : Fin l) :
    finitePlaceEquiv σ.toRingEquiv (ι i).1 = (ι (finRotate l i)).1 := by
  classical
  haveI := (ι i).2
  haveI := liesOver_finitePlaceEquiv σ p (ι i).1
  let w' : FinitePlacesAbove L p := ⟨finitePlaceEquiv σ.toRingEquiv (ι i).1, inferInstance⟩
  let j := ι.symm w'
  suffices hj : finRotate l i = j by
    rw [hj]
    exact (congrArg Subtype.val (ι.apply_symm_apply w')).symm
  have key : ∀ y, Θ y (finRotate l i) = Θ y j := by
    intro y
    have h1 := hι (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
      p.adicCompletion K) σ y) i
    rw [hΘ, splitCyclicShift_apply, finiteTensorMap_congr_apply] at h1
    have h2 := hι y j
    rw [ι.apply_symm_apply] at h2
    rw [h2] at h1
    have h3 : finiteCompletionEquiv σ.toRingEquiv (ι i).1
        (algebraMap (p.adicCompletion K) (w'.1.adicCompletion L) (Θ y j)) =
        algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y j) :=
      finiteCompletionEquiv_completionMap σ p (ι i).1 (Θ y j)
    rw [h3] at h1
    exact ((algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L)).injective h1).symm
  by_contra hne
  have := key (Θ.symm (Pi.single j 1))
  rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  exact zero_ne_one this

/-- A relation on `Fin l` that is reflexive, symmetric, transitive and relates `finRotate l i`
to `i` for every `i` relates any two elements. -/
theorem fin_rel_of_finRotate {l : ℕ} (R : Fin l → Fin l → Prop) (hrefl : ∀ i, R i i)
    (hsymm : ∀ i j, R i j → R j i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (hstep : ∀ i, R (finRotate l i) i) (i j : Fin l) : R i j := by
  have hiter : ∀ (k : ℕ) (a : Fin l), R ((finRotate l)^[k] a) a := by
    intro k
    induction k with
    | zero => exact hrefl
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply']
      exact htrans _ _ _ (hstep _) (ih a)
  by_cases hl : 2 ≤ l
  · have hsupp := support_finRotate_of_le hl
    have hx : finRotate l i ≠ i :=
      Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ i)
    have hy : finRotate l j ≠ j :=
      Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ j)
    obtain ⟨k, hk⟩ := (isCycle_finRotate_of_le hl).exists_pow_eq hx hy
    have hk' : (finRotate l)^[k] i = j := by
      rw [← Equiv.Perm.coe_pow]
      exact hk
    have := hiter k i
    rw [hk'] at this
    exact hsymm _ _ this
  · have hij : i = j := by
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega
    subst hij
    exact hrefl i

section Components

variable [CompactSpace (AdeleQuotient L)] {r : ℕ} {T : CuspidalOperatorRealization L r}

/-- For a `σ`-stable class, the local components at a place `w` above `p` and at the place
`finitePlaceEquiv σ w`, both read on `GL_{r+1}(K_p)` through the completed inclusions, are
equivalent. -/
theorem nonempty_localComponent_comp_algebraMap_equiv
    (P : CuspidalSpectralPresentation.{v, uW} T) (σ : L ≃ₐ[K] L)
    (hst : T.isoClass.IsGaloisStable σ) (w : FinitePlacesAbove L p)
    (q : HeightOneSpectrum (𝓞 L)) [q.asIdeal.LiesOver p.asIdeal]
    (hq : q = finitePlaceEquiv σ.toRingEquiv w.1)
    (hw : (P.localComponent w.1).IsIrreducible) (hqi : (P.localComponent q).IsIrreducible) :
    Nonempty (Representation.Equiv ((P.localComponent q).representation.comp
        (Matrix.GeneralLinearGroup.map
          (algebraMap (p.adicCompletion K) (q.adicCompletion L))))
      ((P.localComponent w.1).representation.comp
        (Matrix.GeneralLinearGroup.map
          (algebraMap (p.adicCompletion K) (w.1.adicCompletion L))))) := by
  subst hq
  haveI := w.2
  refine (CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_arithmeticTransport
    P P (finitePlaceEquiv σ.toRingEquiv w.1) w.1 σ.toRingEquiv
    (AdelicGLTransport.localEquiv (r + 1) σ.toRingEquiv w.1).toMulEquiv
    (AdelicGLTransport.finiteEquiv_localInclusion (r + 1) σ.toRingEquiv w.1)
    ((CuspidalOperatorRealization.IsoClass.isArithmeticTransport_isoClass_iff _ T T).mp hst)
    hqi hw).elim fun X => ?_
  have ha : ∀ g, (AdelicGLTransport.localEquiv (r + 1) σ.toRingEquiv w.1).symm
      (Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) g) =
      Matrix.GeneralLinearGroup.map
        (algebraMap (p.adicCompletion K)
          ((finitePlaceEquiv σ.toRingEquiv w.1).adicCompletion L)) g := by
    intro g
    apply (AdelicGLTransport.localEquiv (r + 1) σ.toRingEquiv w.1).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    refine Matrix.GeneralLinearGroup.ext fun a b => ?_
    rw [AdelicGLTransport.localEquiv_apply]
    exact (finiteCompletionEquiv_completionMap σ p w.1 (g a b)).symm
  refine ⟨Representation.Equiv.mk X.toLinearEquiv fun g => ?_⟩
  have h := X.isIntertwining' (Matrix.GeneralLinearGroup.map
    (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) g)
  have e1 : (P.localComponent (finitePlaceEquiv σ.toRingEquiv w.1)).representation
      ((AdelicGLTransport.localEquiv (r + 1) σ.toRingEquiv w.1).symm
        (Matrix.GeneralLinearGroup.map
          (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)) g)) =
      (P.localComponent (finitePlaceEquiv σ.toRingEquiv w.1)).representation
        (Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K)
          ((finitePlaceEquiv σ.toRingEquiv w.1).adicCompletion L)) g) :=
    congrArg _ (ha g)
  exact (congrArg (X.toLinearMap ∘ₗ ·) e1).symm.trans h

/-- The local component of `P` at the place `ι i`, read on `GL_{r+1}(K_p)` through the
completed inclusion `K_p → L_{ι i}`. -/
def splitCoordinateComponent (P : CuspidalSpectralPresentation.{v, uW} T) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p) (i : Fin l) :
    Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K))
      (P.localComponent (ι i).1).Space :=
  (P.localComponent (ι i).1).representation.comp
    (Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L)))

/-- **Local components of a stable cusp at a split place.** In the completion coordinates
`ι` of a split place, all local components of a presentation of a `σ`-stable cusp, read on
`GL_{r+1}(K_p)` through the completed inclusions, are equivalent. -/
theorem nonempty_localComponent_comp_algebraMap_equiv_of_split
    (P : CuspidalSpectralPresentation.{v, uW} T) (σ : L ≃ₐ[K] L)
    (hst : T.isoClass.IsGaloisStable σ)
    (hirr : ∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y))
    (i j : Fin l) :
    Nonempty (Representation.Equiv (splitCoordinateComponent p P ι i)
      (splitCoordinateComponent p P ι j)) := by
  have hstep : ∀ i, Nonempty (Representation.Equiv (splitCoordinateComponent p P ι (finRotate l i)) (splitCoordinateComponent p P ι i)) := fun i =>
    nonempty_localComponent_comp_algebraMap_equiv p P σ hst (ι i) (ι (finRotate l i)).1
      (finitePlaceEquiv_placeEnumeration p σ ι Θ hι hΘ i).symm (hirr _) (hirr _)
  exact fin_rel_of_finRotate
    (fun a b => Nonempty (Representation.Equiv (splitCoordinateComponent p P ι a)
      (splitCoordinateComponent p P ι b)))
    (fun _ => ⟨Representation.Equiv.refl _⟩)
    (fun _ _ h => h.elim fun x => ⟨x.symm⟩)
    (fun _ _ _ h1 h2 => h1.elim fun x => h2.elim fun y => ⟨x.trans y⟩)
    hstep i j

end Components

/-- **Local components of a stable cusp at a split place.** Let `L/K` be cyclic-shift split
for `σ` at a finite place `p`, `T` a cuspidal operator realization of `GL_{r+1}` over `L`
with `σ`-stable class, and `P` a spectral presentation of `T` whose local components at all
places above `p` are irreducible. Then there are an enumeration `ι` of the places above `p`
by `Fin l` and an isomorphism `Θ : K_p ⊗_K L ≃ K_p^l` whose coordinates are the actual
completions (`SplitPlaceCompletionCoordinatesStatement`), with `id ⊗ σ` acting as the forward
cyclic shift, such that the local components of `P` at the places `ι i`, read on
`GL_{r+1}(K_p)` through the completed inclusions (`splitCoordinateComponent`), are all
equivalent. -/
def SplitPlaceStableComponentsStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient L)] (p : Langlands.Global.FinitePlace K) (σ : L ≃ₐ[K] L)
    (l : ℕ), TraceFormula.IsCyclicShiftSplit K L (p.adicCompletion K) σ l →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{v, uW} T),
      T.isoClass.IsGaloisStable σ →
      (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) →
    ∃ (ι : Fin l ≃ FinitePlacesAbove L p)
      (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K)),
      ((∀ y i, finiteTensorMap p y (ι i) =
          algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i)) ∧
        ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
          p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y)) ∧
      ∀ i j, Nonempty (Representation.Equiv (splitCoordinateComponent p P ι i)
        (splitCoordinateComponent p P ι j))

/-- Proof of `SplitPlaceStableComponentsStatement`. -/
theorem splitPlaceStableComponents : SplitPlaceStableComponentsStatement.{u, v, uW} := by
  intro K L _ _ _ _ _ _ p σ l hsplit r T P hst hirr
  obtain ⟨ι, Θ, hι, hΘ⟩ := splitPlaceCompletionCoordinates K L p σ l hsplit
  exact ⟨ι, Θ, ⟨hι, hΘ⟩,
    nonempty_localComponent_comp_algebraMap_equiv_of_split p P σ hst hirr ι Θ hι hΘ⟩

end Langlands.BaseChange
