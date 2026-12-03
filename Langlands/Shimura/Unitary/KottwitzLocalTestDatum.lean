import Langlands.BaseChange.Norm
import Langlands.LocalField.Normalization.Definitions
import Langlands.Shimura.LevelHeckeAlgebra
import Langlands.Shimura.Unitary.KottwitzFrobeniusPlaces
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The unramified local datum for Kottwitz's spherical test functions -/

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global.AdelicFunctoriality

variable (p : ℕ) [Fact p.Prime]

/-- The completion at the rational prime corresponding to `p`. -/
abbrev BaseField := (rationalPrimePlace p).adicCompletion ℚ

/-- The canonical identification of the chart's base field with Mathlib's `ℚ_[p]`. -/
def baseFieldEquiv : BaseField p ≃ₐ[ℚ] ℚ_[p] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.toAlgEquiv

/-- The base field inside the chosen algebraic closure. -/
def baseEmbedding : BaseField p →ₐ[ℚ] PadicAlgCl p :=
  (IsScalarTower.toAlgHom ℚ ℚ_[p] (PadicAlgCl p)).comp (baseFieldEquiv p).toAlgHom

/-- The integers of the chosen algebraic closure. -/
abbrev geometricIntegers : Subring (PadicAlgCl p) := (PadicAlgCl.valued p).v.integer

/-- An unramified extension of the specified degree, with arithmetic Frobenius
and its embedding in the closure used to label the CM embeddings. -/
structure FrobeniusExtension (r : ℕ) where
  field : PadicField.{uU} p
  localData : field.TopologicalData
  unramified : localData.ramificationIndex = 1
  embedding : field.Carrier →ₐ[ℚ_[p]] PadicAlgCl p
  frobenius : field.Carrier ≃ₐ[ℚ_[p]] field.Carrier
  cyclic : BaseChange.IsCyclicAlgebra frobenius r
  arithmetic : ∀ x, embedding (frobenius x) = (geometricFrobenius p).symm (embedding x)

variable {p} {r : ℕ}

local instance (D : PadicField.{uU} p) : CharZero D.Carrier :=
  Algebra.charZero_of_charZero (Padic p) D.Carrier

/-- Scalar extension from the chart's base field to the Frobenius extension. -/
def FrobeniusExtension.baseMap (D : FrobeniusExtension.{uU} p r) :
    BaseField p →ₐ[ℚ] D.field.Carrier :=
  (IsScalarTower.toAlgHom ℚ ℚ_[p] D.field.Carrier).comp (baseFieldEquiv p).toAlgHom

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n : ℕ}

/-- The identification over `ℚ̄_p` induced by extending the matrix charts
along the completions selected by the embeddings `θ ∘ i`. -/
structure GeometricChart (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (θ : ℂ →+* PadicAlgCl p) where
  placeEmbedding : ∀ i : K →+* ℂ, (harrisPlace p θ i).1.adicCompletion K →+* PadicAlgCl p
  restricts : ∀ (i : K →+* ℂ) (k : K), placeEmbedding i (algebraMap K _ k) = θ (i k)
  integers : ∀ (i : K →+* ℂ) (x : (harrisPlace p θ i).1.adicCompletion K),
    placeEmbedding i x ∈ geometricIntegers p ↔ x ∈ (harrisPlace p θ i).1.adicCompletionIntegers K
  coordinates : (PadicAlgCl p ⊗[ℚ] A) ≃ₐ[PadicAlgCl p]
    ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p))
  extendsChart : ∀ (x : BaseField p ⊗[ℚ] A) (i : K →+* ℂ),
    coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) x) i =
      (chartEquiv c.charts x (harrisPlace p θ i)).map (placeEmbedding i)

variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

section Points

variable {S : Type*} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

/-- Matrix coordinates of a point after its scalar extension to `ℚ̄_p`. -/
def pointMatrices (g : σ.rationalInvolution.Points S) :
    (K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
  C.coordinates (AlgebraInvolution.changeCoefficients e (g.1.1 : S ⊗[ℚ] A))

/-- The order defined by entrywise integrality after extending the chart. -/
def matrixOrder : Subring (S ⊗[ℚ] A) :=
  let integers : Subring ((K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p)) :=
    { carrier := {x | ∀ i k l, x i k l ∈ geometricIntegers p}
      mul_mem' := fun {x y} hx hy i k l => by
        change (x * y) i k l ∈ geometricIntegers p
        simp only [Pi.mul_apply, Matrix.mul_apply]
        exact sum_mem fun j _ => mul_mem (hx i k j) (hy i j l)
      one_mem' := fun i k l => by
        classical
        simp only [Pi.one_apply, Matrix.one_apply]
        split
        · exact one_mem _
        · exact zero_mem _
      add_mem' := fun hx hy i k l => add_mem (hx i k l) (hy i k l)
      zero_mem' := fun _ _ _ => zero_mem _
      neg_mem' := fun hx i k l => neg_mem (hx i k l) }
  integers.comap (C.coordinates.toRingHom.comp
    (AlgebraInvolution.changeCoefficients e).toRingHom)

/-- The points in the units of the order obtained by scalar extension
of the hyperspecial chart, also for extensions that leave inert factors. -/
def integralLevel : Subgroup (σ.rationalInvolution.Points S) :=
  (matrixOrder C e).toSubmonoid.units.comap
    (σ.rationalInvolution.baseChange S).underlyingUnit

/-- The source cocharacter evaluated at `p`, in the ordinary group after
the inverse-opposite transport. -/
def IsHodgeRepresentative (nfun : (K →+* ℂ) → ℕ)
    (g : σ.rationalInvolution.Points S) : Prop :=
  e (AlgebraInvolution.Points.multiplier σ.rationalInvolution S g : S) = (p : PadicAlgCl p) ∧
    ∀ i, pointMatrices C e g i =
      Matrix.diagonal fun k => (p : PadicAlgCl p) ^ (if k.val < nfun i then 1 else 0 : ℕ)

end Points

/-- Over the base field geometric integrality recovers the order in the chart. -/
theorem mem_baseMatrixOrder (C : GeometricChart c θ) (x : BaseField p ⊗[ℚ] A) :
    x ∈ matrixOrder C (baseEmbedding p) ↔
      chartEquiv c.charts x ∈ integralMatrices K (rationalPrimePlace p) n := by
  change (∀ i k l, C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p) x)
    i k l ∈ geometricIntegers p) ↔ ∀ w k l,
      chartEquiv c.charts x w k l ∈ w.1.adicCompletionIntegers K
  constructor
  · intro hx w k l
    obtain ⟨i, rfl⟩ := harrisPlace_surjective p θ w
    have hi := hx i k l
    rw [C.extendsChart x i] at hi
    exact (C.integers i _).mp hi
  · intro hx i k l
    rw [C.extendsChart x i]
    exact (C.integers i _).mpr (hx (harrisPlace p θ i) k l)

/-- The hyperspecial subgroup in the base chart is also the subgroup of units
defined by the geometric integrality criterion. -/
theorem integralLevel_base (C : GeometricChart c θ) :
    integralLevel C (baseEmbedding p) = c.level := by
  ext g
  rw [c.mem_level]
  change (_ ∈ matrixOrder C (baseEmbedding p) ∧ _ ∈ matrixOrder C (baseEmbedding p)) ↔ _
  rw [mem_baseMatrixOrder, mem_baseMatrixOrder]
  rfl

/-- Base change of the chart and its hyperspecial level for the `j`th
Frobenius power at the place of the reflex field selected by `θ`. -/
structure TestDatum (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (θ : ℂ →+* PadicAlgCl p) (nfun : (K →+* ℂ) → ℕ) (j : ℕ) where
  cmUnramified : IsUnramifiedAt (rationalPrimePlace p) K
  hodgeConjugate : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n
  geometric : GeometricChart c θ
  extension : FrobeniusExtension.{uU} p (localDegree p θ nfun * j)
  baseOpen : IsOpen (c.level : Set (LocalPoints σ (rationalPrimePlace p)))
  baseCompact : IsCompact (c.level : Set (LocalPoints σ (rationalPrimePlace p)))
  extensionOpen :
    letI := extension.localData.topology
    IsOpen (integralLevel geometric (extension.embedding.restrictScalars ℚ) :
      Set (σ.rationalInvolution.Points extension.field.Carrier))
  extensionCompact :
    letI := extension.localData.topology
    IsCompact (integralLevel geometric (extension.embedding.restrictScalars ℚ) :
      Set (σ.rationalInvolution.Points extension.field.Carrier))
  representative : σ.rationalInvolution.Points extension.field.Carrier
  representative_spec :
    IsHodgeRepresentative geometric (extension.embedding.restrictScalars ℚ) nfun representative

namespace TestDatum

variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ} (D : TestDatum.{u, v, w, uU} c θ nfun j)

/-- The actual group over the unramified extension. -/
abbrev ExtensionPoints := σ.rationalInvolution.Points D.extension.field.Carrier

/-- The points of the chart's integral model over `ℚ_p`. -/
def baseLevel : CompactOpenLevel (LocalPoints σ (rationalPrimePlace p)) :=
  ⟨⟨c.level, D.baseOpen⟩, D.baseCompact⟩

/-- The points of the same integral model over the extension's integers. -/
def extensionLevel :
    letI := D.extension.localData.topology
    CompactOpenLevel D.ExtensionPoints := by
  letI := D.extension.localData.topology
  exact ⟨⟨integralLevel D.geometric (D.extension.embedding.restrictScalars ℚ), D.extensionOpen⟩,
    D.extensionCompact⟩

/-- The extension level, as a subgroup of the points. -/
abbrev extensionSubgroup : Subgroup D.ExtensionPoints :=
  integralLevel D.geometric (D.extension.embedding.restrictScalars ℚ)

/-- Arithmetic Frobenius acting on the points by its action on coefficients. -/
def twist : D.ExtensionPoints →* D.ExtensionPoints :=
  σ.rationalInvolution.pointsMap (D.extension.frobenius.toAlgHom.restrictScalars ℚ)

/-- The scalar extension of base points. -/
def extendPoints : LocalPoints σ (rationalPrimePlace p) →* D.ExtensionPoints :=
  σ.rationalInvolution.pointsMap D.extension.baseMap

/-- The ordered cyclic product `δ τ(δ) ⋯ τ^(r−1)(δ)`. -/
def norm (δ : D.ExtensionPoints) : D.ExtensionPoints :=
  ((List.range (localDegree p θ nfun * j)).map fun i => D.twist^[i] δ).prod

/-- The transported characteristic function of the hyperspecial double coset. -/
def phi [Module.Finite ℚ A] : LevelHecke.LevelHeckeAlgebra ℚ D.extensionSubgroup :=
  letI := D.extension.localData.topology
  letI := D.extension.localData.valuativeRel
  letI := D.extension.localData.localField
  LevelHecke.doubleCoset D.extensionLevel D.representative

end TestDatum

end Langlands.Shimura.KottwitzLocal
