import Langlands.BaseChange.SplitPlaceAuxiliaryTests
import Langlands.BaseChange.SplitPlaceStableTensor
import Langlands.BaseChange.SplitTensorTwistedTraceStatement
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.SigmaIntertwinerSchur
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison
import Langlands.Representation.Classification.GenericEllipticCharacter
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Clifford.Twist

/-!
# The twisted trace of the grouped local factor of a stable cusp at a split place

`SplitPlaceUpperTraceStatement`: at a finite place `p` of `K` with split coordinates in which
`id ⊗ σ` is the cyclic shift, the tensor product over the places above `p` of the local
components of a presentation of a `σ`-stable cusp of `GL_{r+1}` over `L`, as a representation of
`GL_{r+1}(K_p ⊗_K L)`, is admissible and irreducible, and its twisted trace for any
`σ`-intertwiner is a nonzero multiple of the trace of one local component, read on
`GL_{r+1}(K_p)`, on matched arrays of tests. The statement assumes
`SplitTensorTwistedTraceStatement`. `splitPlaceUpperTrace` proves it. See the paired Markdown.
-/

noncomputable section

universe u v uW

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Global Global.AdelicFunctoriality IsDedekindDomain Langlands.Automorphic
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped NumberField FiniteExtension TensorProduct BigOperators

section Power

variable {F : Type u} [CommRing F] [TopologicalSpace F] {n l : ℕ} {V : Type v} [AddCommGroup V]
  [Module ℂ V]

/-- The tensor power `splitTensorRep ρ` of `GL_n(F^l)` is the external tensor power of `ρ` on
`GL_n(F)^l`, read through the product coordinates `splitGLCoordinates`. -/
theorem splitTensorRep_eq_external_comp (ρ : Representation ℂ (GeneralLinear n F) V) :
    splitTensorRep (l := l) ρ =
      (FiniteTensor.external fun _ : Fin l => ρ).comp (splitGLCoordinates F n l).toMonoidHom := by
  refine MonoidHom.ext fun g => ?_
  change PiTensorProduct.map (fun i => ρ (Matrix.GeneralLinearGroup.map
      (Pi.evalRingHom (fun _ : Fin l => F) i) g)) =
    PiTensorProduct.map (fun i => ρ (splitGLCoordinates F n l g i))
  simp only [splitGLCoordinates_apply]

/-- The tensor power of an admissible representation is admissible. -/
theorem isAdmissible_splitTensorRep (ρ : Representation ℂ (GeneralLinear n F) V)
    (hρ : IsAdmissible ρ) : IsAdmissible (splitTensorRep (l := l) ρ) := by
  rw [splitTensorRep_eq_external_comp]
  exact isAdmissible_comp_continuousMulEquiv _ _
    (FiniteTensor.isAdmissible_external _ fun _ => hρ)

/-- The tensor power of an irreducible admissible representation is irreducible. -/
theorem isIrreducible_splitTensorRep (ρ : Representation ℂ (GeneralLinear n F) V)
    (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible) :
    (splitTensorRep (l := l) ρ).IsIrreducible := by
  rw [splitTensorRep_eq_external_comp]
  have : ∀ _ : Fin l, ρ.IsIrreducible := fun _ => hi
  exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr
    (FiniteTensor.isIrreducible_external (fun _ : Fin l => ρ)
      fun _ f => (admissibleSchur_scalarEndomorphism ρ hρ hi f).exists)

end Power

section Reindex

variable {A : Type*} [CommRing A] {J : Type*} {B : J → Type*} [∀ j, CommRing (B j)] {n : ℕ}
  (h : ∀ j, A →+* B j) {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (ρ : ∀ j, Representation ℂ (GeneralLinear n (B j)) (V j)) {I : Type*} (ι : I ≃ J)

/-- A tensor product of pulled-back representations acts on pure tensors factor by factor. -/
theorem tensorPullbackRepresentation_tprod (g : GeneralLinear n A) (x : ∀ j, V j) :
    TraceFormula.tensorPullbackRepresentation n h ρ g (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ fun j => ρ j (Matrix.GeneralLinearGroup.map (h j) g) (x j) := by
  simp [TraceFormula.tensorPullbackRepresentation]

/-- Reindexing of a tensor product along a bijection of the index types. -/
def tensorReindex : (⨂[ℂ] j, V j) ≃ₗ[ℂ] ⨂[ℂ] i : I, V (ι i) :=
  PiTensorProduct.reindex ℂ V ι.symm

theorem tensorReindex_tprod (x : ∀ j, V j) :
    tensorReindex (V := V) ι (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ fun i => x (ι i) :=
  PiTensorProduct.reindex_tprod _ _

variable {F : Type*} [CommRing F] {l : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Reindexing a tensor product of pulled-back representations into a tensor power.** Let
`ι : Fin l ≃ J` enumerate the index type, let `a i : F → B (ι i)` be ring maps and
`c : GL_n(A) → GL_n(F^l)` a group map such that the `i`-th coordinate of `c g`, mapped by
`a i`, is the image of `g` under `h (ι i)`. If every factor `ρ (ι i)`, read on `GL_n(F)`
through `a i`, is equivalent to one representation `π`, then the tensor product of the `ρ j`
pulled back to `GL_n(A)` is equivalent to the tensor power of `π` read through `c`. -/
def tensorPullbackSplitEquiv (ι : Fin l ≃ J) (a : ∀ i : Fin l, F →+* B (ι i))
    (c : GeneralLinear n A →* GeneralLinear n (Fin l → F))
    (hc : ∀ g i, Matrix.GeneralLinearGroup.map (a i)
      (Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : Fin l => F) i) (c g)) =
        Matrix.GeneralLinearGroup.map (h (ι i)) g)
    (π : Representation ℂ (GeneralLinear n F) W)
    (X : ∀ i, Representation.Equiv ((ρ (ι i)).comp (Matrix.GeneralLinearGroup.map (a i))) π) :
    (TraceFormula.tensorPullbackRepresentation n h ρ).Equiv
      ((splitTensorRep (l := l) π).comp c) :=
  Representation.Equiv.mk
    ((tensorReindex ι).trans (PiTensorProduct.congr fun i => (X i).toLinearEquiv)) fun g => by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [MonoidHom.comp_apply, tensorPullbackRepresentation_tprod, tensorReindex_tprod,
      tensorReindex_tprod, PiTensorProduct.congr_tprod, PiTensorProduct.congr_tprod,
      splitTensorRep_tprod]
    congr 1
    funext i
    have hx := Representation.IntertwiningMap.isIntertwining _ _ (X i).toIntertwiningMap
      (Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : Fin l => F) i) (c g)) (x (ι i))
    exact (congrArg (fun y => (X i).toLinearEquiv (ρ (ι i) y (x (ι i)))) (hc g i)).symm.trans hx

end Reindex

section Split

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K) {r : ℕ}
  [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)]

omit [NumberField L] in
/-- The tensor shift is a `σ`-intertwiner of the tensor power read through the split
coordinates on invertible matrices. -/
def splitTensorCoordinatesIntertwiner {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {σ : L ≃ₐ[K] L} {l : ℕ}
    (ρ : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) W)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) l (Θ y)) :
    SigmaIntertwiner (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ) (r + 1)
      ((splitTensorRep (l := l) ρ).comp (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom) :=
  Representation.Equiv.mk (splitTensorShift W l) fun g => by
    have h := splitTensorShift_comp ρ (splitCoordinatesGLEquiv p Θ (r + 1) g)
    have hg : splitCoordinatesGLEquiv p Θ (r + 1)
        (entrywiseAut (Algebra.TensorProduct.congr (AlgEquiv.refl :
          p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ) (r + 1) g) =
        entrywiseAut (splitCyclicShift (p.adicCompletion K) l) (r + 1)
          (splitCoordinatesGLEquiv p Θ (r + 1) g) := by
      rw [splitCoordinatesGLEquiv_apply, splitCoordinatesGLEquiv_apply]
      exact map_entrywiseAut_tensorCongr p Θ hΘ g
    rw [← hg] at h
    exact h

variable [ValuativeRel (p.adicCompletion K)] [IsNonarchimedeanLocalField (p.adicCompletion K)]
  [IsTopologicalRing (p.adicCompletion K ⊗[K] L)] {m : ℕ}
  [T2Space (GeneralLinear (r + 1) (p.adicCompletion K))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (p.adicCompletion K))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (p.adicCompletion K))]
  [T2Space (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))]
  [T2Space (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K))]

omit [NumberField L] in
/-- **The twisted trace of a representation equivalent to a tensor power in split
coordinates.** Let `Θ : K_p ⊗_K L ≃ K_p^{m+1}` carry `id ⊗ σ` to the cyclic shift, let `π` be
an irreducible admissible representation of `GL_{r+1}(K_p)` and `R` a representation of
`GL_{r+1}(K_p ⊗_K L)` equivalent to the tensor power of `π` read through `Θ`. Under
`SplitTensorTwistedTraceStatement`, `R` is admissible and irreducible, and for every
`id ⊗ σ`-intertwiner `A` of `R` there is `a ≠ 0` with
`tr(R(φ) ∘ A) = a · tr π(ψ₀ * ⋯ * ψ_m)` for all Haar measures `μF`, `μE` such that the
pushforward of `μE` by `Θ` is a split product Haar measure for `μF`, and every test `φ` that is
the split tensor of tests `ψ i` read through `Θ`. -/
theorem splitUpperTrace_of_equiv (σ : L ≃ₐ[K] L)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) (m + 1) (Θ y))
    {VG : Type*} [AddCommGroup VG] [Module ℂ VG] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (R : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) VG)
    (π : Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) W)
    (hπi : π.IsIrreducible) (H : SplitTensorTwistedTraceStatement.{u, uW})
    (hA : Langlands.IsAdmissible π)
    (E : R.Equiv ((splitTensorRep (l := m + 1) π).comp (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom)) :
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
    Langlands.IsAdmissible R ∧
      Representation.IsIrreducible R ∧
      ∀ (hG : Langlands.IsAdmissible R)
        (A : SigmaIntertwiner (Algebra.TensorProduct.congr
      (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ)
          (r + 1) R),
        ∃ a : ℂ, a ≠ 0 ∧
          ∀ (μF : Measure (GeneralLinear (r + 1) (p.adicCompletion K))) [μF.IsHaarMeasure]
            (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))) [μE.IsHaarMeasure],
            IsSplitProductHaar μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) →
            ∀ (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
              (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
              (∀ g, φ g = splitTensor
                (fun i => (ψ i : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ))
                (Matrix.GeneralLinearGroup.map Θ.toRingHom g)) →
              twistedDistribution μE R hG A.toLinearMap φ =
                a * Character.distribution μF π hA (convolutionProduct μF ψ) := by
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := ⟨rfl⟩
  have hT : Langlands.IsAdmissible (splitTensorRep (l := m + 1) π) :=
    isAdmissible_splitTensorRep _ hA
  have hTi : (splitTensorRep (l := m + 1) π).IsIrreducible :=
    isIrreducible_splitTensorRep _ hA hπi
  have hR0 : Langlands.IsAdmissible ((splitTensorRep (l := m + 1) π).comp (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv _ (splitCoordinatesGLEquiv p Θ (r + 1)) hT
  have hR0i : Representation.IsIrreducible ((splitTensorRep (l := m + 1) π).comp (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom) :=
    (isIrreducible_comp_continuousMulEquiv_iff _ (splitCoordinatesGLEquiv p Θ (r + 1))).mpr hTi
  have hG0 : Langlands.IsAdmissible R := isAdmissible_of_equiv E.symm hR0
  have hGi : R.IsIrreducible := Clifford.isIrreducible_of_equiv E.symm hR0i
  refine ⟨hG0, hGi, fun hG A => ?_⟩
  obtain ⟨a, ha, hAa⟩ := SigmaIntertwiner.exists_smul_toLinearMap
    ((splitTensorCoordinatesIntertwiner (σ := σ) p π Θ hΘ).transport E.symm) A hG hGi
  refine ⟨a, ha, fun μF _ μE _ hμ ψ φ hφ0 => ?_⟩
  have hmap : Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE =
      Measure.map (splitCoordinatesGLEquiv p Θ (r + 1)) μE :=
    congrArg (Measure.map · μE) (funext fun g => (splitCoordinatesGLEquiv_apply p Θ g).symm)
  have : (Measure.map (splitCoordinatesGLEquiv p Θ (r + 1)) μE).IsHaarMeasure :=
    (splitCoordinatesGLEquiv p Θ (r + 1)).isHaarMeasure_map μE
  rw [hmap] at hμ
  have h1 : twistedDistribution μE R hG A.toLinearMap φ =
      a * twistedDistribution μE ((splitTensorRep (l := m + 1) π).comp (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom) hR0 (splitTensorCoordinatesIntertwiner (σ := σ) p π Θ hΘ).toLinearMap φ := by
    rw [hAa, twistedDistribution_smul, SigmaIntertwiner.transport_toLinearMap,
      twistedDistribution_eq_of_equivalent μE hR0 hG E.symm (splitTensorCoordinatesIntertwiner (σ := σ) p π Θ hΘ).toLinearMap]
    rfl
  have h2 := twistedDistribution_comp_equiv (splitCoordinatesGLEquiv p Θ (r + 1)) μE
    (splitTensorRep (l := m + 1) π) hT hR0 (splitTensorCoordinatesIntertwiner (σ := σ) p π Θ hΘ).toLinearMap φ
  have hφ : ∀ g, Hecke.TestFunction.pullback (splitCoordinatesGLEquiv p Θ (r + 1)).symm.toHomeomorph φ g =
      splitTensor (fun i => (ψ i : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ)) g := by
    intro g
    have h := hφ0 ((splitCoordinatesGLEquiv p Θ (r + 1)).symm g)
    rw [← splitCoordinatesGLEquiv_apply p Θ ((splitCoordinatesGLEquiv p Θ (r + 1)).symm g)] at h
    exact h.trans (congrArg _ ((splitCoordinatesGLEquiv p Θ (r + 1)).apply_symm_apply g))
  have h3 := H (p.adicCompletion K) (r + 1) m μF (Measure.map (splitCoordinatesGLEquiv p Θ (r + 1)) μE) hμ W π hA hT ψ
    (Hecke.TestFunction.pullback (splitCoordinatesGLEquiv p Θ (r + 1)).symm.toHomeomorph φ) hφ
  rw [h1, h2]
  exact congrArg (a * ·) h3

end Split

section Family

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (p : Langlands.Global.FinitePlace K) {r : ℕ}
  (Λ : ∀ v : Langlands.Global.FinitePlace L, LocalRealization L (r + 1) v)

/-- The grouped local factor at `p` of a family `Λ` of local realizations of `GL_{r+1}` at the
finite places of `L`: the tensor product over the places `w` above `p` of the members
`Λ w`, as a representation of `GL_{r+1}(K_p ⊗_K L)` through the components `K_p ⊗_K L → L_w`
of `finiteTensorMap p`. -/
abbrev splitPlaceGroupedRep :=
  TraceFormula.tensorPullbackRepresentation (r + 1)
    (fun w : FinitePlacesAbove L p =>
      (Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
        (finiteTensorMap p).toRingHom)
    (fun w : FinitePlacesAbove L p => (Λ w.1).representation)

/-- The member of the family `Λ` at a place `w` above `p`, read on `GL_{r+1}(K_p)` through the
completed inclusion `K_p → L_w`. -/
def splitPlaceFamilyComponent (w : FinitePlacesAbove L p) :
    Representation ℂ (GeneralLinear (r + 1) (p.adicCompletion K)) (Λ w.1).Space :=
  (Λ w.1).representation.comp
    (Matrix.GeneralLinearGroup.map (algebraMap (p.adicCompletion K) (w.1.adicCompletion L)))

variable [TopologicalSpace (p.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)]

/-- In split coordinates `(ι, Θ)`, if all members of the family above `p` are equivalent on
`GL_{r+1}(K_p)` to the member at `ι i₀`, the grouped local factor is the tensor power of that
member read through `Θ`. -/
def splitPlaceGroupedRepEquiv {l : ℕ} (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (i₀ : Fin l)
    (X : ∀ i, (splitPlaceFamilyComponent p Λ (ι i)).Equiv
      (splitPlaceFamilyComponent p Λ (ι i₀))) :
    (splitPlaceGroupedRep p Λ).Equiv
      ((splitTensorRep (l := l) (splitPlaceFamilyComponent p Λ (ι i₀))).comp
        (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom) :=
  tensorPullbackSplitEquiv
    (fun w : FinitePlacesAbove L p =>
      (Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
        (finiteTensorMap p).toRingHom)
    (fun w : FinitePlacesAbove L p => (Λ w.1).representation) ι
    (fun i => algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L))
    (splitCoordinatesGLEquiv p Θ (r + 1)).toMonoidHom
    (fun g i => Matrix.GeneralLinearGroup.ext fun a b => (hι (g a b) i).symm)
    (splitPlaceFamilyComponent p Λ (ι i₀)) X

variable [ValuativeRel (p.adicCompletion K)] [IsNonarchimedeanLocalField (p.adicCompletion K)]
  [IsTopologicalRing (p.adicCompletion K ⊗[K] L)] {m : ℕ}
  [T2Space (GeneralLinear (r + 1) (p.adicCompletion K))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (p.adicCompletion K))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (p.adicCompletion K))]
  [T2Space (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))]
  [T2Space (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K))]
  [LocallyCompactSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K))]
  [TotallyDisconnectedSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K))]

/-- **The twisted trace of the grouped local factor of a family at a split place.** In split
coordinates `(ι, Θ)` in which `id ⊗ σ` is the cyclic shift, if all members of the family above
`p` are equivalent on `GL_{r+1}(K_p)` to the irreducible admissible member `π` at `ι i₀`, the
grouped local factor is admissible and irreducible, and its twisted trace for any
`σ`-intertwiner is a nonzero multiple of the trace of `π` on the convolution of the factors of
a split tensor test. -/
theorem splitUpperTrace_of_family (σ : L ≃ₐ[K] L) (ι : Fin (m + 1) ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K))
    (hι : ∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i))
    (hΘ : ∀ y, Θ (Algebra.TensorProduct.congr (AlgEquiv.refl :
        p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) (m + 1) (Θ y))
    (i₀ : Fin (m + 1))
    (hX : ∀ i, Nonempty (Representation.Equiv (splitPlaceFamilyComponent p Λ (ι i))
      (splitPlaceFamilyComponent p Λ (ι i₀))))
    (hπi : Representation.IsIrreducible (splitPlaceFamilyComponent p Λ (ι i₀)))
    (H : SplitTensorTwistedTraceStatement.{u, v})
    (hA : Langlands.IsAdmissible (splitPlaceFamilyComponent p Λ (ι i₀))) :
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
    Langlands.IsAdmissible (splitPlaceGroupedRep p Λ) ∧
      Representation.IsIrreducible (splitPlaceGroupedRep p Λ) ∧
      ∀ (hG : Langlands.IsAdmissible (splitPlaceGroupedRep p Λ))
        (A : SigmaIntertwiner (Algebra.TensorProduct.congr
            (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ)
          (r + 1) (splitPlaceGroupedRep p Λ)),
        ∃ a : ℂ, a ≠ 0 ∧
          ∀ (μF : Measure (GeneralLinear (r + 1) (p.adicCompletion K))) [μF.IsHaarMeasure]
            (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))) [μE.IsHaarMeasure],
            IsSplitProductHaar μF (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) →
            ∀ (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
              (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
              (∀ g, φ g = splitTensor
                (fun i => (ψ i : GeneralLinear (r + 1) (p.adicCompletion K) → ℂ))
                (Matrix.GeneralLinearGroup.map Θ.toRingHom g)) →
              twistedDistribution μE (splitPlaceGroupedRep p Λ) hG A.toLinearMap φ =
                a * Character.distribution μF (splitPlaceFamilyComponent p Λ (ι i₀)) hA
                  (convolutionProduct μF ψ) :=
  splitUpperTrace_of_equiv p σ Θ hΘ _ _ hπi H hA
    (splitPlaceGroupedRepEquiv p Λ ι Θ hι i₀ fun i => Classical.choice (hX i))

end Family

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- **The twisted trace of the grouped local factor of a stable cusp at a split place.** Let
`K : Type u` and `L : Type v` be number fields with `L` over `K`, the adele quotient of `L`
compact, `σ : L ≃ₐ[K] L`, `p` a finite place of `K`, `T` a cuspidal operator realization of
`GL_{r+1}` over `L` with `σ`-stable class and `P` a spectral presentation of `T` whose local
components at the places above `p` are irreducible. Assume
`SplitTensorTwistedTraceStatement.{u, v}`. Give `K_p ⊗_K L` its module topology over `K_p` and
the groups `GL_{r+1}(K_p)`, `GL_{r+1}(K_p ⊗_K L)`, `GL_{r+1}(K_p^{m+1})` their Borel
σ-algebras. Let `ι : Fin (m + 1) ≃ FinitePlacesAbove L p` and
`Θ : K_p ⊗_K L ≃ K_p^{m+1}` be completion coordinates at `p` (the `i`-th coordinate of `Θ` is
the `ι i`-component of `finiteTensorMap p` through the completed inclusion `K_p → L_{ι i}`) in
which `id ⊗ σ` is the cyclic shift. Let `w₀ = ι i₀` be any of the places above `p` and let
`π = splitPlaceComponent p P w₀`, the local component at `w₀` read on `GL_{r+1}(K_p)`, be
admissible. Then the grouped local factor `G = splitPlaceGroupedRep p P.localComponent` of
`GL_{r+1}(K_p ⊗_K L)` is admissible and irreducible, and for every admissibility proof of `G`
and every `id ⊗ σ`-intertwiner `A` of `G` there is `a ≠ 0` such that, for all Haar measures
`μF` on `GL_{r+1}(K_p)` and `μE` on `GL_{r+1}(K_p ⊗_K L)` with the pushforward of `μE` by `Θ`
a split product Haar measure for `μF`, and every matched array `(f, ψ, ψw, φ)`
(`IsSplitPlaceMatchedArray`), `tr(G(φ) ∘ A) = a · tr π(f)`.

Arthur–Clozel (1989), Chapter 1, §6.3, printed pp. 56–57: at a split place the local factor of
a `σ`-stable cusp is a tensor power `π^{⊗ℓ}` and the Shintani identity holds there. -/
def SplitPlaceUpperTraceStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient L)] (p : Langlands.Global.FinitePlace K) (σ : L ≃ₐ[K] L)
    (m r : ℕ) (T : CuspidalOperatorRealization L r)
    (P : CuspidalSpectralPresentation.{v, uW} T),
      T.isoClass.IsGaloisStable σ →
      (∀ w : FinitePlacesAbove L p, (P.localComponent w.1).IsIrreducible) →
      SplitTensorTwistedTraceStatement.{u, v} →
    letI : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
    haveI : IsNonarchimedeanLocalField (p.adicCompletion K) :=
      (CompletionPadic.topologicalData p).localField
    letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
    haveI := LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
    haveI := generalLinear_t2Space_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
      (p.adicCompletion K ⊗[K] L) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
    ∀ (ι : Fin (m + 1) ≃ FinitePlacesAbove L p)
      (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin (m + 1) → p.adicCompletion K)),
      (∀ y i, finiteTensorMap p y (ι i) =
        algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i)) →
      (∀ y, Θ (Algebra.TensorProduct.congr
        (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ y) =
          splitCyclicShift (p.adicCompletion K) (m + 1) (Θ y)) →
      ∀ (i₀ : Fin (m + 1)) (w₀ : FinitePlacesAbove L p), w₀ = ι i₀ →
      ∀ hA : Langlands.IsAdmissible (splitPlaceComponent p P w₀),
        Langlands.IsAdmissible (splitPlaceGroupedRep p P.localComponent) ∧
        Representation.IsIrreducible (splitPlaceGroupedRep p P.localComponent) ∧
        ∀ (hG : Langlands.IsAdmissible (splitPlaceGroupedRep p P.localComponent))
          (A : SigmaIntertwiner (Algebra.TensorProduct.congr
            (AlgEquiv.refl : p.adicCompletion K ≃ₐ[p.adicCompletion K] p.adicCompletion K) σ)
            (r + 1) (splitPlaceGroupedRep p P.localComponent)),
          ∃ a : ℂ, a ≠ 0 ∧
            ∀ (μF : Measure (GeneralLinear (r + 1) (p.adicCompletion K))) [μF.IsHaarMeasure]
              (μE : Measure (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)))
              [μE.IsHaarMeasure],
              IsSplitProductHaar μF
                (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE) →
              ∀ (f : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
                (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K)))
                (ψw : ∀ w : FinitePlacesAbove L p,
                  SchwartzBruhat (GeneralLinear (r + 1) (w.1.adicCompletion L)))
                (φ : SchwartzBruhat (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L))),
                IsSplitPlaceMatchedArray p σ ι Θ μF μE f ψ ψw φ →
                twistedDistribution μE (splitPlaceGroupedRep p P.localComponent) hG
                    A.toLinearMap φ =
                  a * Character.distribution μF (splitPlaceComponent p P w₀) hA f

/-- Proof of `SplitPlaceUpperTraceStatement`: the components at the places above `p` are all
equivalent on `GL_{r+1}(K_p)`, so `splitUpperTrace_of_family` applies to the family of local
components of `P`; a matched array supplies the split tensor form of the upper test and the
convolution of its factors. -/
theorem splitPlaceUpperTrace : SplitPlaceUpperTraceStatement.{u, v, uW} := by
  intro K L _ _ _ _ _ _ p σ m r T P hst hirr H
  let _ : ValuativeRel (p.adicCompletion K) := (CompletionPadic.topologicalData p).valuativeRel
  have : IsNonarchimedeanLocalField (p.adicCompletion K) :=
    (CompletionPadic.topologicalData p).localField
  let _ : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
    moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  have : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  have : IsTopologicalRing (p.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.isTopologicalRing (p.adicCompletion K) _
  have := LocalFieldTopology.generalLinear_t2Space (p.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (p.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (p.adicCompletion K) (r + 1)
  have := generalLinear_t2Space_of_finite (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) (r + 1)
  have := generalLinear_t2Space_of_finite (p.adicCompletion K) (Fin (m + 1) → p.adicCompletion K) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (p.adicCompletion K) (Fin (m + 1) → p.adicCompletion K) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (p.adicCompletion K)
    (Fin (m + 1) → p.adicCompletion K) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (m + 1) → p.adicCompletion K)) := borel _
  refine fun ι Θ hι hΘ i₀ w₀ hw₀ hA => ?_
  subst hw₀
  have hπi : Representation.IsIrreducible (splitPlaceComponent p P (ι i₀)) := by
    rw [splitPlaceComponent_eq_comp_fieldEquiv p P (ι i₀)
      (algebraMap_surjective_of_coordinates p ι Θ hι (ι i₀))]
    exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr (hirr (ι i₀))
  have key := splitUpperTrace_of_family p P.localComponent σ ι Θ hι hΘ i₀
    (fun i => nonempty_localComponent_comp_algebraMap_equiv_of_split p P σ hst hirr ι Θ hι hΘ
      i i₀) hπi H hA
  exact ⟨key.1, key.2.1, fun hG A => (key.2.2 hG A).elim fun a h =>
    ⟨a, h.1, fun μF _ μE _ hμ f ψ _ φ harr => (h.2 μF μE hμ ψ φ harr.2.2.2.2.1).trans
      (congrArg (fun x => a * Character.distribution μF (splitPlaceComponent p P (ι i₀)) hA x)
        harr.2.1)⟩⟩

end Langlands.BaseChange
