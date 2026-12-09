import Langlands.Automorphic.ArchimedeanStandardAdmissibleProof
import Langlands.Global.Factors.CuspidalArchimedeanParameterPartial
import Langlands.Global.Factors.CuspidalBlockStandardCoefficients
import Langlands.Global.Factors.CuspidalSupportRealParameterBridge
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedDiscreteProductPresentation

/-!
# Block models of the archimedean place factors of cuspidal realizations

Let `T` be a cuspidal operator realization of `GL_{r+1}` over a number field `F` with compact
adele quotient, and let `D = T.placeDensityModels` be the irreducible admissible place factors
used by `CuspidalOperatorRealization.allPlaceTensorEquiv`. For a real place `v` and a real
place parameter `ds` of `T` at `v`, the real standard block `realStandardBlock (r + 1) ds` is
irreducible and admissible, and its compact-finite `(𝔤, K)`-module is isomorphic to the factor
`D.subspace (.inl v)` with its compact and Lie actions (`realPlaceBlockEquiv`). The same holds
at a complex place for `complexStandardBlock` (`complexPlaceBlockEquiv`). Since place parameters
exist at every infinite place, every infinite place factor of `T` has such a block model
(`exists_realPlaceBlockModel`, `exists_complexPlaceBlockModel`). See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Automorphic

open Langlands.Global Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}

local notation "RP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v}
local notation "CP" =>
  {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

local instance blockModelsRationalGroup : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance blockModelsContinuousGroup : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance blockModelsSmoothGroup : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance blockModelsFormsGroup : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance blockModelsStableGroup : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
local instance blockModelsSpaceGroup (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

namespace CuspidalOperatorRealization

variable [CompactSpace (AdeleQuotient F)] {r : ℕ} (T : CuspidalOperatorRealization F r)

local instance blockModelsFactorGroup (i : InfinitePlaceFamily.Index F) :
    AddCommGroup (T.placeDensityModels.subspace i) :=
  Submodule.addCommGroup _

/-! ### Irreducibility and admissibility of the standard blocks -/

/-- The real standard block of a real place parameter of a cuspidal realization is irreducible
and admissible. -/
theorem isIrreducibleAdmissible_realStandardBlock (v : RP) {ds : List RealBlock}
    (hp : T.realization.HasRealPlaceParameter v ds) :
    (realStandardBlock (r + 1) ds).IsIrreducibleAdmissible :=
  ⟨T.isIrreducibleRealStandard v ds hp, archimedeanStandardAdmissible.1 (r + 1) ds⟩

/-- The complex standard block of a complex place parameter of a cuspidal realization is
irreducible and admissible. -/
theorem isIrreducibleAdmissible_complexStandardBlock (v : CP)
    {ds : List ComplexCharacterData} (hp : T.realization.HasComplexPlaceParameter v ds) :
    (complexStandardBlock (r + 1) ds r.succ_pos hp.1).IsIrreducibleAdmissible :=
  ⟨T.isIrreducibleComplexStandard v ds hp, archimedeanStandardAdmissible.2 (r + 1) ds⟩

/-! ### The real places -/

/-- The block model at a real place: for a real place parameter `ds` of `T` at `v`, the
`ℂ`-linear isomorphism from the `O(r + 1)`-finite functions of the real standard block of `ds`
onto the place factor `T.placeDensityModels.subspace (.inl v)`. It intertwines the compact and
Lie actions (`realPlaceBlockEquiv_gkRep`, `realPlaceBlockEquiv_gkLie`). -/
def realPlaceBlockEquiv (v : RP) {ds : List RealBlock}
    (hp : T.realization.HasRealPlaceParameter v ds) :
    (realStandardBlock (r + 1) ds).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace (.inl v) :=
  (CuspidalBlockInduction.realStandardCoefficientEquiv T v hp).toLinearEquiv

/-- The real block model carries right translation by `k ∈ O(r + 1)` to the compact action of
`k` on the place factor. -/
theorem realPlaceBlockEquiv_gkRep (v : RP) {ds : List RealBlock}
    (hp : T.realization.HasRealPlaceParameter v ds)
    (k : Matrix.unitaryGroup (Fin (r + 1)) ℝ) (f : (realStandardBlock (r + 1) ds).KFinite) :
    T.realPlaceBlockEquiv v hp ((realStandardBlock (r + 1) ds).gkRep k f) =
      T.placeDensityModels.sourceCompact (.inl v) k (T.realPlaceBlockEquiv v hp f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (CuspidalBlockInduction.realStandardCoefficientEquiv T v hp).toIntertwiningMap
    (FreeMonoid.of (Sum.inl k)) f

/-- The real block model carries the action of every `X ∈ ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℝ)` by right
derivatives to the Lie action of `X` on the place factor. -/
theorem realPlaceBlockEquiv_gkLie (v : RP) {ds : List RealBlock}
    (hp : T.realization.HasRealPlaceParameter v ds)
    (X : ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (f : (realStandardBlock (r + 1) ds).KFinite) :
    T.realPlaceBlockEquiv v hp ((realStandardBlock (r + 1) ds).gkLie X f) =
      T.placeDensityModels.sourceLie (.inl v) X (T.realPlaceBlockEquiv v hp f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (CuspidalBlockInduction.realStandardCoefficientEquiv T v hp).toIntertwiningMap
    (FreeMonoid.of (Sum.inr X)) f

/-- The compact covariance of the real block model, written with the right translate of the
function. -/
theorem realPlaceBlockEquiv_rightTranslation (v : RP) {ds : List RealBlock}
    (hp : T.realization.HasRealPlaceParameter v ds)
    (k : Matrix.unitaryGroup (Fin (r + 1)) ℝ) (f : (realStandardBlock (r + 1) ds).KFinite) :
    ∃ hf : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (r + 1) ℝ)
        (Unitary.toUnits k) (f : Langlands.GeneralLinear (r + 1) ℝ → ℂ) ∈
          (realStandardBlock (r + 1) ds).KFinite,
      T.realPlaceBlockEquiv v hp ⟨_, hf⟩ =
        T.placeDensityModels.sourceCompact (.inl v) k (T.realPlaceBlockEquiv v hp f) :=
  ⟨((realStandardBlock (r + 1) ds).gkRep k f).2, T.realPlaceBlockEquiv_gkRep v hp k f⟩

/-- The Lie covariance of the real block model, written with the right derivative of the
function along a real direction `X ∈ 𝔤𝔩_{r+1}(ℝ)`. -/
theorem realPlaceBlockEquiv_rightDerivative (v : RP) {ds : List RealBlock}
    (hp : T.realization.HasRealPlaceParameter v ds)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (f : (realStandardBlock (r + 1) ds).KFinite) :
    ∃ hf : rightDerivative (matrixModel ℝ (r + 1)) X
        (f : Langlands.GeneralLinear (r + 1) ℝ → ℂ) ∈ (realStandardBlock (r + 1) ds).KFinite,
      T.realPlaceBlockEquiv v hp ⟨_, hf⟩ =
        T.placeDensityModels.sourceLie (.inl v) (1 ⊗ₜ X) (T.realPlaceBlockEquiv v hp f) := by
  let b := realStandardBlock (r + 1) ds
  have hc : ((b.gkLie (1 ⊗ₜ X) f : b.KFinite) : Langlands.GeneralLinear (r + 1) ℝ → ℂ) =
      rightDerivative (matrixModel ℝ (r + 1)) X f :=
    kFiniteLie_one_tmul_apply_coe _ _ _ _ X f
  have hmem : rightDerivative (matrixModel ℝ (r + 1)) X
      (f : Langlands.GeneralLinear (r + 1) ℝ → ℂ) ∈ b.KFinite := by
    rw [← hc]
    exact (b.gkLie (1 ⊗ₜ X) f).2
  refine ⟨hmem, ?_⟩
  have he : (⟨_, hmem⟩ : b.KFinite) = b.gkLie (1 ⊗ₜ X) f := Subtype.ext hc.symm
  exact (congrArg (T.realPlaceBlockEquiv v hp) he).trans (T.realPlaceBlockEquiv_gkLie v hp _ f)

/-! ### The complex places -/

/-- The block model at a complex place: for a complex place parameter `ds` of `T` at `v`, the
`ℂ`-linear isomorphism from the `U(r + 1)`-finite functions of the complex standard block of
`ds` onto the place factor `T.placeDensityModels.subspace (.inr v)`, with `F_v` identified with
`ℂ` as in the complex place actions of `T`. It intertwines the compact and Lie actions
(`complexPlaceBlockEquiv_gkRep`, `complexPlaceBlockEquiv_gkLie`). -/
def complexPlaceBlockEquiv (v : CP) {ds : List ComplexCharacterData}
    (hp : T.realization.HasComplexPlaceParameter v ds) :
    (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite ≃ₗ[ℂ]
      T.placeDensityModels.subspace (.inr v) :=
  (CuspidalBlockInduction.complexStandardCoefficientEquiv T v hp).toLinearEquiv

/-- The complex block model carries right translation by `k ∈ U(r + 1)` to the compact action
of `k` on the place factor. -/
theorem complexPlaceBlockEquiv_gkRep (v : CP) {ds : List ComplexCharacterData}
    (hp : T.realization.HasComplexPlaceParameter v ds)
    (k : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (f : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite) :
    T.complexPlaceBlockEquiv v hp ((complexStandardBlock (r + 1) ds r.succ_pos hp.1).gkRep k f) =
      T.placeDensityModels.sourceCompact (.inr v) k (T.complexPlaceBlockEquiv v hp f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (CuspidalBlockInduction.complexStandardCoefficientEquiv T v hp).toIntertwiningMap
    (FreeMonoid.of (Sum.inl k)) f

/-- The complex block model carries the action of every `X ∈ ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℂ)` by right
derivatives to the Lie action of `X` on the place factor. -/
theorem complexPlaceBlockEquiv_gkLie (v : CP) {ds : List ComplexCharacterData}
    (hp : T.realization.HasComplexPlaceParameter v ds)
    (X : ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (f : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite) :
    T.complexPlaceBlockEquiv v hp ((complexStandardBlock (r + 1) ds r.succ_pos hp.1).gkLie X f) =
      T.placeDensityModels.sourceLie (.inr v) X (T.complexPlaceBlockEquiv v hp f) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (CuspidalBlockInduction.complexStandardCoefficientEquiv T v hp).toIntertwiningMap
    (FreeMonoid.of (Sum.inr X)) f

/-- The compact covariance of the complex block model, written with the right translate of the
function. -/
theorem complexPlaceBlockEquiv_rightTranslation (v : CP) {ds : List ComplexCharacterData}
    (hp : T.realization.HasComplexPlaceParameter v ds)
    (k : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (f : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite) :
    ∃ hf : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (r + 1) ℂ)
        (Unitary.toUnits k) (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ) ∈
          (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite,
      T.complexPlaceBlockEquiv v hp ⟨_, hf⟩ =
        T.placeDensityModels.sourceCompact (.inr v) k (T.complexPlaceBlockEquiv v hp f) :=
  ⟨((complexStandardBlock (r + 1) ds r.succ_pos hp.1).gkRep k f).2,
    T.complexPlaceBlockEquiv_gkRep v hp k f⟩

/-- The Lie covariance of the complex block model, written with the right derivative of the
function along a real direction `X ∈ 𝔤𝔩_{r+1}(ℂ)`. -/
theorem complexPlaceBlockEquiv_rightDerivative (v : CP) {ds : List ComplexCharacterData}
    (hp : T.realization.HasComplexPlaceParameter v ds)
    (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (f : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite) :
    ∃ hf : rightDerivative (matrixModel ℂ (r + 1)) X
        (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ) ∈
          (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite,
      T.complexPlaceBlockEquiv v hp ⟨_, hf⟩ =
        T.placeDensityModels.sourceLie (.inr v) (1 ⊗ₜ X) (T.complexPlaceBlockEquiv v hp f) := by
  let b := complexStandardBlock (r + 1) ds r.succ_pos hp.1
  have hc : ((b.gkLie (1 ⊗ₜ X) f : b.KFinite) : Langlands.GeneralLinear (r + 1) ℂ → ℂ) =
      rightDerivative (matrixModel ℂ (r + 1)) X f :=
    kFiniteLie_one_tmul_apply_coe _ _ _ _ X f
  have hmem : rightDerivative (matrixModel ℂ (r + 1)) X
      (f : Langlands.GeneralLinear (r + 1) ℂ → ℂ) ∈ b.KFinite := by
    rw [← hc]
    exact (b.gkLie (1 ⊗ₜ X) f).2
  refine ⟨hmem, ?_⟩
  have he : (⟨_, hmem⟩ : b.KFinite) = b.gkLie (1 ⊗ₜ X) f := Subtype.ext hc.symm
  exact (congrArg (T.complexPlaceBlockEquiv v hp) he).trans
    (T.complexPlaceBlockEquiv_gkLie v hp _ f)

/-! ### Existence of the block models -/

/-- **Block models at the real places.** At every real place `v` of `F`, a cuspidal realization
`T` has a real place parameter `ds` whose real standard block is irreducible and admissible
and whose compact-finite `(𝔤, K)`-module is isomorphic to the place factor
`T.placeDensityModels.subspace (.inl v)` of the place tensor decomposition, compatibly with
the actions of `O(r + 1)` and of `ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℝ)`. -/
theorem exists_realPlaceBlockModel (v : RP) :
    ∃ ds : List RealBlock, T.realization.HasRealPlaceParameter v ds ∧
      (realStandardBlock (r + 1) ds).IsIrreducibleAdmissible ∧
      ∃ e : (realStandardBlock (r + 1) ds).KFinite ≃ₗ[ℂ]
          T.placeDensityModels.subspace (.inl v),
        (∀ (k : Matrix.unitaryGroup (Fin (r + 1)) ℝ)
            (f : (realStandardBlock (r + 1) ds).KFinite),
          e ((realStandardBlock (r + 1) ds).gkRep k f) =
            T.placeDensityModels.sourceCompact (.inl v) k (e f)) ∧
        ∀ (X : ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
            (f : (realStandardBlock (r + 1) ds).KFinite),
          e ((realStandardBlock (r + 1) ds).gkLie X f) =
            T.placeDensityModels.sourceLie (.inl v) X (e f) := by
  have hex : ∃ ds, T.realization.HasRealPlaceParameter v ds := realCuspidalParameters F r T v
  obtain ⟨ds, hp⟩ := hex
  refine ⟨ds, hp, T.isIrreducibleAdmissible_realStandardBlock v hp, T.realPlaceBlockEquiv v hp,
    ?_, ?_⟩
  · exact T.realPlaceBlockEquiv_gkRep v hp
  · exact T.realPlaceBlockEquiv_gkLie v hp

/-- **Block models at the complex places.** At every complex place `v` of `F`, a cuspidal
realization `T` has a complex place parameter `ds` whose complex standard block is irreducible
and admissible and whose compact-finite `(𝔤, K)`-module is isomorphic to the place factor
`T.placeDensityModels.subspace (.inr v)` of the place tensor decomposition, compatibly with the
actions of `U(r + 1)` and of `ℂ ⊗_ℝ 𝔤𝔩_{r+1}(ℂ)`. -/
theorem exists_complexPlaceBlockModel (v : CP) :
    ∃ (ds : List ComplexCharacterData) (hp : T.realization.HasComplexPlaceParameter v ds),
      (complexStandardBlock (r + 1) ds r.succ_pos hp.1).IsIrreducibleAdmissible ∧
      ∃ e : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite ≃ₗ[ℂ]
          T.placeDensityModels.subspace (.inr v),
        (∀ (k : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
            (f : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite),
          e ((complexStandardBlock (r + 1) ds r.succ_pos hp.1).gkRep k f) =
            T.placeDensityModels.sourceCompact (.inr v) k (e f)) ∧
        ∀ (X : ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
            (f : (complexStandardBlock (r + 1) ds r.succ_pos hp.1).KFinite),
          e ((complexStandardBlock (r + 1) ds r.succ_pos hp.1).gkLie X f) =
            T.placeDensityModels.sourceLie (.inr v) X (e f) := by
  have hex : ∃ ds, T.realization.HasComplexPlaceParameter v ds :=
    exists_cuspidalComplexPlaceParameter T v
  obtain ⟨ds, hp⟩ := hex
  refine ⟨ds, hp, T.isIrreducibleAdmissible_complexStandardBlock v hp,
    T.complexPlaceBlockEquiv v hp, ?_, ?_⟩
  · exact T.complexPlaceBlockEquiv_gkRep v hp
  · exact T.complexPlaceBlockEquiv_gkLie v hp

end CuspidalOperatorRealization

end Langlands.Automorphic
