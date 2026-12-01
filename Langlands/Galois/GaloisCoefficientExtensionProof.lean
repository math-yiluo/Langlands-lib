import Langlands.Galois.HarrisMiddleDegreeNormalizationStatement

/-!
# Extension of the coefficients of a continuous Galois representation

The theorem `galoisCoefficientExtension` proves `GaloisCoefficientExtensionStatement`.
For a continuous ring homomorphism `f : L → M` of topological fields and a continuous
finite-dimensional representation `A` of `Gal(K̄/K)` over `L`, the representation
`extendCoefficients f hf A` over `M` acts on `M^d` (`d = dim A`) by the matrices
`f(Mat_b(A(g)))` in a basis `b` of `A`; up to isomorphism it is `M ⊗_{L,f} A`. It is
continuous because `φ ↦ f(Mat_b(φ))` is an `f`-semilinear map between finite-dimensional
spaces with their module topologies, it has the dimension of `A`, it is unramified
wherever `A` is, and its characteristic polynomials, hence its Euler polynomials, are the
images under `f` of those of `A`. The coordinates are indexed by `ULift (Fin d)`, so the
carrier lies in any universe containing that of `M`.
-/

noncomputable section

universe uK uL uM uV uW

namespace Langlands.GaloisRepresentation

open Polynomial

namespace GaloisCoefficientExtension

variable {L : Type uL} [Field L] {M : Type uM} [Field M] (f : L →+* M)
variable {V : Type uV} [AddCommGroup V] [Module L V]
variable {n : Type uW} [Fintype n] [DecidableEq n] (b : Module.Basis n L V)

/-- An `L`-linear endomorphism of `V`, written in the basis `b`, with its matrix
coefficients transported along `f`, as an `M`-linear endomorphism of `n → M`. -/
def endHom : Module.End L V →+* Module.End M (n → M) :=
  (Matrix.toLinAlgEquiv' : Matrix n n M ≃ₐ[M] Module.End M (n → M)).toRingEquiv.toRingHom.comp
    (f.mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom)

/-- The matrix of `endHom f b φ` is the image under `f` of the matrix of `φ` in `b`. -/
theorem endHom_apply (φ : Module.End L V) :
    endHom f b φ = Matrix.toLin' ((LinearMap.toMatrix b b φ).map f) := rfl

/-- `endHom` is additive and `f`-semilinear. -/
def endSemilinear : Module.End L V →ₛₗ[f] Module.End M (n → M) where
  toFun := endHom f b
  map_add' := map_add (endHom f b)
  map_smul' c φ := by
    simp only [endHom_apply, map_smul]
    rw [← map_smul]
    ext i j
    simp

/-- The characteristic polynomial of `endHom f b φ` is the image under `f` of that of `φ`. -/
theorem charpoly_endHom (φ : Module.End L V) [Module.Finite L V] :
    (endHom f b φ).charpoly = φ.charpoly.map f := by
  rw [endHom_apply, Matrix.charpoly_toLin', Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

end GaloisCoefficientExtension

open GaloisCoefficientExtension

variable {K : Type uK} [Field K]
variable {L : Type uL} [Field L] [TopologicalSpace L]
variable {M : Type uM} [Field M] [TopologicalSpace M]

/-- The index type of the coordinates of the extended representation, in the universe `uW`. -/
abbrev coefficientIndex (A : Objects.{uK, uL, uV} K L) : Type uW :=
  ULift.{uW} (Fin (Module.finrank L A.val))

/-- A basis of the carrier of `A` indexed by `coefficientIndex`. -/
def coefficientBasis (A : Objects.{uK, uL, uV} K L) :
    Module.Basis (coefficientIndex.{uK, uL, uV, uW} A) L A.val :=
  (Module.finBasis L A.val).reindex Equiv.ulift.symm

/-- The extension of the coefficients of `A` along `f`, carried by the coordinate space
`coefficientIndex A → M`. -/
def extendCoefficients (f : L →+* M) (hf : Continuous f) (A : Objects.{uK, uL, uV} K L) :
    Objects.{uK, uM, max uM uW} K M := by
  refine ⟨FiniteRepresentation.of
    ((endHom f (coefficientBasis.{uK, uL, uV, uW} A)).toMonoidHom.comp A.val.representation), ?_⟩
  let : TopologicalSpace (Module.End L A.val) := moduleTopology L (Module.End L A.val)
  let : IsModuleTopology L (Module.End L A.val) := ⟨rfl⟩
  let : TopologicalSpace (Module.End M (coefficientIndex.{uK, uL, uV, uW} A → M)) :=
    moduleTopology M _
  let : ContinuousAdd (Module.End M (coefficientIndex.{uK, uL, uV, uW} A → M)) :=
    ModuleTopology.continuousAdd M _
  let : ContinuousSMul M (Module.End M (coefficientIndex.{uK, uL, uV, uW} A → M)) :=
    ModuleTopology.continuousSMul M _
  exact (IsModuleTopology.continuous_of_linearMapₛₗ hf
    (endSemilinear f (coefficientBasis.{uK, uL, uV, uW} A))).comp A.property

/-- The action of `g` on the extension of coefficients is `endHom` of its action on `A`. -/
theorem extendCoefficients_representation (f : L →+* M) (hf : Continuous f)
    (A : Objects.{uK, uL, uV} K L) (g : Field.absoluteGaloisGroup K) :
    (extendCoefficients.{uK, uL, uM, uV, uW} f hf A).val.representation g =
      endHom f (coefficientBasis.{uK, uL, uV, uW} A) (A.val.representation g) := rfl

/-- The extension of coefficients preserves the dimension. -/
theorem rank_extendCoefficients (f : L →+* M) (hf : Continuous f)
    (A : Objects.{uK, uL, uV} K L) :
    (extendCoefficients.{uK, uL, uM, uV, uW} f hf A).val.rank = A.val.rank := by
  change Module.finrank M (coefficientIndex.{uK, uL, uV, uW} A → M) =
    Module.finrank L A.val
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_ulift, Fintype.card_fin]

variable [NumberField K]

/-- The extension of coefficients of a representation unramified at `v` is unramified
at `v`. -/
theorem isUnramifiedAt_extendCoefficients (f : L →+* M) (hf : Continuous f)
    (A : Objects.{uK, uL, uV} K L) {v : Global.FinitePlace K} (hA : IsUnramifiedAt A v) :
    IsUnramifiedAt (extendCoefficients.{uK, uL, uM, uV, uW} f hf A) v := by
  intro i
  have hi : A.val.representation
      (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) i.val) = 1 := hA i
  change endHom f (coefficientBasis.{uK, uL, uV, uW} A) (A.val.representation
    (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) i.val)) = 1
  rw [hi, map_one]

/-- The local Euler polynomials of the extension of coefficients are the images under
`f` of those of `A`. -/
theorem eulerPolynomial_extendCoefficients (f : L →+* M) (hf : Continuous f)
    (A : Objects.{uK, uL, uV} K L) (v : Global.FinitePlace K) (g : LocalGroup v) :
    eulerPolynomial (atFinitePlace v (extendCoefficients.{uK, uL, uM, uV, uW} f hf A)) g =
      (eulerPolynomial (atFinitePlace v A) g).map f := by
  change (endHom f (coefficientBasis.{uK, uL, uV, uW} A) (A.val.representation
      (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) g))).charpoly.reverse =
    (A.val.representation
      (Field.absoluteGaloisGroup.map (NumberField.FinitePlace.embedding v) g)).charpoly.reverse.map f
  rw [charpoly_endHom, reverse, reverse, natDegree_map_eq_of_injective f.injective,
    reflect_map]

/-- **Extension of the coefficients of a Galois representation.** -/
theorem galoisCoefficientExtension :
    GaloisCoefficientExtensionStatement.{uK, uL, uM, uV, uW} := by
  intro K _ _ L _ _ _ M _ _ _ f hf A
  refine ⟨extendCoefficients.{uK, uL, uM, uV, uW} f hf A, rank_extendCoefficients f hf A, ?_⟩
  rintro v P ⟨hur, g, hg, rfl⟩
  exact ⟨isUnramifiedAt_extendCoefficients f hf A hur, g, hg,
    eulerPolynomial_extendCoefficients f hf A v g⟩

end Langlands.GaloisRepresentation
