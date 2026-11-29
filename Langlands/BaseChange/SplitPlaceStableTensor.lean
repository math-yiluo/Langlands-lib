import Langlands.BaseChange.SplitPlaceStableComponents

/-!
# The local representation of a stable cusp at a split place as a tensor power

`SplitPlaceStableTensorStatement`: at a finite place where `L/K` is cyclic-shift split for `σ`,
the tensor product of the local components of a presentation of a `σ`-stable cusp at the
places above it, in the actual completion coordinates, is the tensor power `splitTensorRep π`
of one local representation `π` of `GL_{r+1}(K_p)`. `splitPlaceStableTensor` proves it, and
`splitTensorPullbackIntertwiner` gives the tensor shift as a `σ`-intertwiner in these
coordinates. See the paired Markdown.
-/

noncomputable section

universe u v uW

set_option autoImplicit false

namespace Langlands.BaseChange

open Global Global.AdelicFunctoriality IsDedekindDomain Langlands.Automorphic
open scoped NumberField FiniteExtension TensorProduct BigOperators

section Family

variable {F : Type u} [CommRing F] {n l : ℕ} {V : Fin l → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)]

/-- The representation `g ↦ ρ₀(g₀) ⊗ ⋯ ⊗ ρ_{l-1}(g_{l-1})` of `GL_n(F^l)` on `⨂[ℂ] i, V i`, with
`g_i` the image of `g` under the `i`-th coordinate map. For a constant family it is the
Library's `splitTensorRep`. -/
def splitTensorFamilyRep (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i)) :
    Representation ℂ (GeneralLinear n (Fin l → F)) (PiTensorProduct ℂ V) :=
  (PiTensorProduct.mapMonoidHom (R := ℂ) (s := V)).comp
    (MonoidHom.pi fun i =>
      (ρ i).comp (Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : Fin l => F) i)))

theorem splitTensorFamilyRep_tprod (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i))
    (g : GeneralLinear n (Fin l → F)) (x : ∀ i, V i) :
    splitTensorFamilyRep ρ g (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ fun i =>
        ρ i (Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : Fin l => F) i) g) (x i) := by
  simp [splitTensorFamilyRep]

/-- For a constant family, `splitTensorFamilyRep` is `splitTensorRep`. -/
theorem splitTensorFamilyRep_const {W : Type v} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear n F) W) :
    splitTensorFamilyRep (V := fun _ : Fin l => W) (fun _ => ρ) = splitTensorRep ρ := rfl

/-- Equivalences of the factors give an equivalence of the split tensor representations. -/
def splitTensorFamilyRepEquiv {V' : Fin l → Type v} [∀ i, AddCommGroup (V' i)]
    [∀ i, Module ℂ (V' i)] {ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i)}
    {ρ' : ∀ i, Representation ℂ (GeneralLinear n F) (V' i)} (e : ∀ i, (ρ i).Equiv (ρ' i)) :
    (splitTensorFamilyRep ρ).Equiv (splitTensorFamilyRep ρ') :=
  Representation.Equiv.mk (PiTensorProduct.congr fun i => (e i).toLinearEquiv) fun g => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, splitTensorFamilyRep_tprod, PiTensorProduct.congr_tprod]
    congr 1
    funext i
    exact Representation.IntertwiningMap.isIntertwining _ _ (e i).toIntertwiningMap _ (x i)

end Family

section Stable

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K) [CompactSpace (AdeleQuotient L)] {r : ℕ}
  {T : CuspidalOperatorRealization L r}

/-- The tensor product of the local components of `P` at the places above `p`, in the split
coordinates `ι`, as a representation of `GL_{r+1}(K_p^l)`. -/
def splitCoordinateTensor (P : CuspidalSpectralPresentation.{v, uW} T) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p) :
    Representation ℂ (GeneralLinear (r + 1) (Fin l → p.adicCompletion K))
      (PiTensorProduct ℂ fun i => (P.localComponent (ι i).1).Space) :=
  splitTensorFamilyRep fun i => splitCoordinateComponent p P ι i

/-- Pulled back by `Θ`, the split coordinate tensor acts by the actual local components of `P`
at the places above `p`, through the components of `finiteTensorMap p`. -/
theorem splitCoordinateTensor_map_apply (P : CuspidalSpectralPresentation.{v, uW} T) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (g : GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) :
    splitCoordinateTensor p P ι (Matrix.GeneralLinearGroup.map Θ.toRingHom g) =
      PiTensorProduct.map fun i => (P.localComponent (ι i).1).representation
        (Matrix.GeneralLinearGroup.map
          ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) (ι i)).comp
            (finiteTensorMap p).toRingHom) g) := by
  change PiTensorProduct.map (fun i => (P.localComponent (ι i).1).representation
      (Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L))
        (Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : Fin l => p.adicCompletion K) i)
          (Matrix.GeneralLinearGroup.map Θ.toRingHom g)))) = _
  congr 1
  funext i
  exact congrArg (P.localComponent (ι i).1).representation
    (Matrix.GeneralLinearGroup.ext fun a b => (hι (g a b) i).symm)

/-- **The split coordinate tensor of a stable cusp is a tensor power.** For a `σ`-stable class
and a presentation irreducible above `p`, the tensor product of the coordinate components is
equivalent to the tensor power `splitTensorRep` of any one of them. -/
theorem nonempty_splitCoordinateTensor_equiv (P : CuspidalSpectralPresentation.{v, uW} T)
    (σ : L ≃ₐ[K] L) (hst : T.isoClass.IsGaloisStable σ)
    (hirr : ∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y))
    (i₀ : Fin l) :
    Nonempty (Representation.Equiv (splitCoordinateTensor p P ι)
      (splitTensorRep (l := l) (splitCoordinateComponent p P ι i₀))) :=
  ⟨splitTensorFamilyRepEquiv (V' := fun _ => (P.localComponent (ι i₀).1).Space)
    (ρ' := fun _ => splitCoordinateComponent p P ι i₀) fun i =>
      Classical.choice (nonempty_localComponent_comp_algebraMap_equiv_of_split p P σ hst hirr
        ι Θ hι hΘ i i₀)⟩

/-- The same equivalence after pulling both sides back to `GL_{r+1}(K_p ⊗_K L)` by `Θ`. -/
theorem nonempty_splitCoordinateTensor_comp_equiv (P : CuspidalSpectralPresentation.{v, uW} T)
    (σ : L ≃ₐ[K] L) (hst : T.isoClass.IsGaloisStable σ)
    (hirr : ∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) {l : ℕ}
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y))
    (i₀ : Fin l) :
    Nonempty (Representation.Equiv
      ((splitCoordinateTensor p P ι).comp (Matrix.GeneralLinearGroup.map Θ.toRingHom))
      ((splitTensorRep (l := l) (splitCoordinateComponent p P ι i₀)).comp
        (Matrix.GeneralLinearGroup.map Θ.toRingHom))) :=
  (nonempty_splitCoordinateTensor_equiv p P σ hst hirr ι Θ hι hΘ i₀).elim fun X =>
    ⟨Representation.Equiv.mk X.toLinearEquiv fun g =>
      X.isIntertwining' (Matrix.GeneralLinearGroup.map Θ.toRingHom g)⟩

omit [NumberField L] [CompactSpace (AdeleQuotient L)] in
/-- In the coordinates `Θ`, `id ⊗ σ` on `GL_{r+1}(K_p ⊗_K L)` becomes the cyclic shift on
`GL_{r+1}(K_p^l)`. -/
theorem map_entrywiseAut_tensorCongr {σ : L ≃ₐ[K] L} {l : ℕ}
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y))
    {n : ℕ} (g : GeneralLinear n (p.adicCompletion K ⊗[K] L)) :
    Matrix.GeneralLinearGroup.map Θ.toRingHom
        (entrywiseAut (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
          p.adicCompletion K) σ) n g) =
      entrywiseAut (splitCyclicShift (p.adicCompletion K) l) n
        (Matrix.GeneralLinearGroup.map Θ.toRingHom g) :=
  Matrix.GeneralLinearGroup.ext fun a b => hΘ (g a b)

/-- The tensor shift is a `σ`-intertwiner of the tensor power pulled back by `Θ`. -/
def splitTensorPullbackIntertwiner {W : Type v} [AddCommGroup W] [Module ℂ W] {σ : L ≃ₐ[K] L}
    {l : ℕ} (ρ : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) W)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ y) = splitCyclicShift (p.adicCompletion K) l (Θ y)) :
    SigmaIntertwiner (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K]
        p.adicCompletion K) σ) (r + 1)
      ((splitTensorRep (l := l) ρ).comp (Matrix.GeneralLinearGroup.map Θ.toRingHom)) :=
  Representation.Equiv.mk (splitTensorShift W l) fun g => by
    have h := splitTensorShift_comp ρ (Matrix.GeneralLinearGroup.map Θ.toRingHom g)
    rw [← map_entrywiseAut_tensorCongr p Θ hΘ g] at h
    exact h

end Stable

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- **The local representation of a stable cusp at a split place as a tensor power.** Let
`L/K` be cyclic-shift split for `σ` at a finite place `p`, `T` a cuspidal operator realization
of `GL_{r+1}` over `L` with `σ`-stable class, and `P` a spectral presentation of `T` whose local
components at the places above `p` are irreducible. Then there are actual completion
coordinates `(ι, Θ)` at `p`, as in `SplitPlaceCompletionCoordinatesStatement`, such that the
tensor product of the local components of `P` at the places above `p`, pulled back by `Θ`,

* acts on `GL_{r+1}(K_p ⊗_K L)` by the actual local components through the components of
  `finiteTensorMap p`, and
* is equivalent to the tensor power `splitTensorRep π` of the component
  `π = splitCoordinateComponent p P ι i₀`, pulled back by `Θ`, for every coordinate `i₀`. -/
def SplitPlaceStableTensorStatement : Prop :=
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
      (∀ g : GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L),
        splitCoordinateTensor p P ι (Matrix.GeneralLinearGroup.map Θ.toRingHom g) =
          PiTensorProduct.map fun i => (P.localComponent (ι i).1).representation
            (Matrix.GeneralLinearGroup.map
              ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) (ι i)).comp
                (finiteTensorMap p).toRingHom) g)) ∧
      ∀ i₀ : Fin l, Nonempty (Representation.Equiv
        ((splitCoordinateTensor p P ι).comp (Matrix.GeneralLinearGroup.map Θ.toRingHom))
        ((splitTensorRep (l := l) (splitCoordinateComponent p P ι i₀)).comp
          (Matrix.GeneralLinearGroup.map Θ.toRingHom)))

/-- Proof of `SplitPlaceStableTensorStatement`. -/
theorem splitPlaceStableTensor : SplitPlaceStableTensorStatement.{u, v, uW} := by
  intro K L _ _ _ _ _ _ p σ l hsplit r T P hst hirr
  refine (splitPlaceCompletionCoordinates K L p σ l hsplit).elim fun ι h => ?_
  refine h.elim fun Θ h => ?_
  exact ⟨ι, Θ, h, splitCoordinateTensor_map_apply p P ι Θ h.1,
    nonempty_splitCoordinateTensor_comp_equiv p P σ hst hirr ι Θ h.1 h.2⟩

end Langlands.BaseChange
