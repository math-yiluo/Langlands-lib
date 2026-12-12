import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Mathlib.GroupTheory.DoubleCoset

/-! # The common-multiplier reduction on regular similitude charts -/

noncomputable section

set_option autoImplicit false

open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.KottwitzLocal Langlands.TraceFormula
open MeasureTheory
open scoped ENNReal Pointwise TensorProduct

namespace Langlands.BaseChange.Unitary

/-- The diagonal scalar constraint of a similitude chart or the multiplier-one
constraint of a unitary chart. -/
inductive ChartMultiplierConstraint where
  | common
  | one

namespace ChartMultiplierConstraint

/-- The subgroup specified by a scalar embedding and the chosen constraint. -/
def scalars {S A : Type*} [Group S] [Group A] (c : ChartMultiplierConstraint)
    (e : S →* A) : Subgroup A :=
  match c with
  | .common => e.range
  | .one => ⊥

end ChartMultiplierConstraint

section RelativeData

universe a₀ b₀ u v z w a b

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  (F : I → Type*) [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]

/-- A family of relative similitude groups for a single cyclic scalar extension.
The equivariant tensor coordinates use the actual extension algebra of each factor.
An étale scalar algebra also permits the split quadratic unitary chart. -/
structure SimilitudeChartDatum (n : ℕ) where
  extension : UnramifiedEtaleCoordinates.{a₀,b₀} F₀
  degree : ℕ
  generator : extension.L ≃ₐ[F₀] extension.L
  cyclic : IsCyclicAlgebra generator degree
  relative : ∀ i, UnramifiedSimilitudeDatum.{u,v,z,w,a,b} (F i) n
  degree_eq (i : I) : (relative i).degree = degree
  tensor (i : I) : (F i ⊗[F₀] extension.L) ≃+* (relative i).extension.L
  tensor_left (i : I) (a : F i) : tensor i (a ⊗ₜ[F₀] 1) =
    algebraMap (F i) (relative i).extension.L a
  tensor_generator (i : I) (a : F i) (s : extension.L) :
    (relative i).generator (tensor i (a ⊗ₜ[F₀] s)) = tensor i (a ⊗ₜ[F₀] generator s)

namespace SimilitudeChartDatum

variable {F} {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- The ambient groups of points before imposing the common multiplier. -/
abbrev P₀ := ∀ i, (D.relative i).base.G
abbrev Pₑ := ∀ i, (D.relative i).upper.G

/-- The two product groups of possible multiplier coordinates. -/
abbrev A₀ (_D : SimilitudeChartDatum (F₀ := F₀) F n) := ∀ i, (F i)ˣ
abbrev Aₑ := ∀ i, (D.relative i).extension.Lˣ

/-- The ordinary and extension multiplier maps. -/
def ν₀ : D.P₀ →* D.A₀ :=
  MonoidHom.pi fun i => (D.relative i).base.multiplier.comp (Pi.evalMonoidHom _ i)

def νₑ : D.Pₑ →* D.Aₑ :=
  MonoidHom.pi fun i => (D.relative i).upper.multiplier.comp (Pi.evalMonoidHom _ i)

/-- The coordinate embeddings of the common scalar groups. -/
def scalars₀ : F₀ˣ →* D.A₀ :=
  MonoidHom.pi fun i => Units.map (algebraMap F₀ (F i)).toMonoidHom

def scalarsₑ : D.extension.Lˣ →* D.Aₑ :=
  MonoidHom.pi fun i => Units.map ((D.tensor i).toRingHom.comp
    (Algebra.TensorProduct.includeRight : D.extension.L →ₐ[F₀] F i ⊗[F₀] D.extension.L).toRingHom).toMonoidHom

abbrev B₀ := D.ν₀.range
abbrev Bₑ := D.νₑ.range

def C₀ (c : ChartMultiplierConstraint) : Subgroup D.A₀ := c.scalars D.scalars₀
def Cₑ (c : ChartMultiplierConstraint) : Subgroup D.Aₑ := c.scalars D.scalarsₑ

def J₀ (c : ChartMultiplierConstraint) : Subgroup D.P₀ := (D.C₀ c).comap D.ν₀
def Jₑ (c : ChartMultiplierConstraint) : Subgroup D.Pₑ := (D.Cₑ c).comap D.νₑ

def Q₀ (c : ChartMultiplierConstraint) : Subgroup D.A₀ := D.B₀ ⊓ D.C₀ c
def Qₑ (c : ChartMultiplierConstraint) : Subgroup D.Aₑ := D.Bₑ ⊓ D.Cₑ c

@[simp] theorem map_J₀ (c : ChartMultiplierConstraint) : (D.J₀ c).map D.ν₀ = D.Q₀ c := by
  rw [J₀, Q₀, Subgroup.map_comap_eq, inf_comm]

@[simp] theorem map_Jₑ (c : ChartMultiplierConstraint) : (D.Jₑ c).map D.νₑ = D.Qₑ c := by
  rw [Jₑ, Qₑ, Subgroup.map_comap_eq, inf_comm]

/-- The product cyclic action on the extension multipliers. -/
def scalarAction : MulAut D.Aₑ :=
  MulEquiv.piCongrRight fun i => Units.mapEquiv (D.relative i).generator.toRingEquiv.toMulEquiv

/-- The product of the relative scalar norms. -/
def scalarNorm : D.Aₑ →* D.A₀ :=
  MonoidHom.pi fun i => (D.relative i).scalarNorm.comp (Pi.evalMonoidHom _ i)

/-- Scalar norm on the common extension algebra, including its split case. -/
def commonNorm : D.extension.Lˣ →* F₀ˣ :=
  letI := D.cyclic.1
  Units.map (Algebra.norm F₀)

/-- Scalar base change, used to identify invariant twisted-centralizer multipliers. -/
def extendScalars : D.A₀ →* D.Aₑ :=
  MonoidHom.pi fun i => (Units.map (algebraMap (F i) (D.relative i).extension.L).toMonoidHom).comp
    (Pi.evalMonoidHom _ i)

/-- The multiplicative coboundary `σ(b)/b` on the multiplier group. -/
def coboundary : D.Aₑ →* D.Aₑ := D.scalarAction.toMonoidHom / MonoidHom.id D.Aₑ

/-- The multipliers of conjugators whose twisted conjugates stay on the chart. -/
def Bₑσ (c : ChartMultiplierConstraint) : Subgroup D.Aₑ :=
  D.Bₑ ⊓ (D.Qₑ c).comap D.coboundary

/-- The common multiplier of an ordinary chart point lies in the scalar norm image. -/
def ScalarNormCondition (c : ChartMultiplierConstraint) (γ : D.J₀ c) : Prop :=
  D.ν₀ γ.val ∈ (D.Qₑ c).map D.scalarNorm

variable [NeZero n]

/-- The product cyclic action on the extension point group. -/
def action : MulAut D.Pₑ := MulEquiv.piCongrRight fun i => (D.relative i).action

@[simp] theorem νₑ_action (x : D.Pₑ) : D.νₑ (D.action x) = D.scalarAction (D.νₑ x) := by
  funext i
  exact (D.relative i).action_multiplier (x i)

omit [NeZero n] in
private theorem scalarAction_scalarsₑ (s : D.extension.Lˣ) :
    D.scalarAction (D.scalarsₑ s) = D.scalarsₑ (Units.map D.generator.toRingHom.toMonoidHom s) := by
  funext i
  apply Units.ext
  exact D.tensor_generator i 1 s.val

/-- The extension action restricted to the chart subgroup. -/
def chartTwist (c : ChartMultiplierConstraint) : D.Jₑ c →* D.Jₑ c :=
  { toFun := fun x => ⟨D.action x.val, by
    change D.νₑ (D.action x.val) ∈ D.Cₑ c
    rw [D.νₑ_action]
    cases c with
    | one =>
      have hx : D.νₑ x.val = 1 := x.property
      rw [hx, map_one]
      exact (D.Cₑ .one).one_mem
    | common =>
      obtain ⟨s, hs⟩ : D.νₑ x.val ∈ D.scalarsₑ.range := x.property
      rw [← hs, D.scalarAction_scalarsₑ]
      exact ⟨_, rfl⟩⟩
    map_one' := by
      apply Subtype.ext
      exact D.action.toMonoidHom.map_one
    map_mul' x y := by
      apply Subtype.ext
      exact D.action.toMonoidHom.map_mul x.val y.val }

/-- Product hyperspecial subgroups of the relative models. -/
def K₀ : Subgroup D.P₀ := Subgroup.pi Set.univ fun i => (D.relative i).base.K.subgroup
def Kₑ : Subgroup D.Pₑ := Subgroup.pi Set.univ fun i => (D.relative i).upper.K.subgroup

/-- The chart levels are intersections with the ambient product levels. -/
def chartLevel₀ (c : ChartMultiplierConstraint) : Subgroup (D.J₀ c) :=
  D.K₀.subgroupOf (D.J₀ c)

def chartLevelₑ (c : ChartMultiplierConstraint) : Subgroup (D.Jₑ c) :=
  D.Kₑ.subgroupOf (D.Jₑ c)

abbrev Hecke₀ (c : ChartMultiplierConstraint) :=
  Hecke.TestFunction.biInvariant (D.chartLevel₀ c) (D.chartLevel₀ c)

abbrev Heckeₑ (c : ChartMultiplierConstraint) :=
  Hecke.TestFunction.biInvariant (D.chartLevelₑ c) (D.chartLevelₑ c)

/-- Regularity is separability in every coefficient component of every relative group. -/
def IsRegular (γ : D.P₀) : Prop := ∀ i, (D.relative i).base.IsRegularSemisimple (γ i)

/-- Relative stable conjugacy on the chart, in component coordinates. -/
def ordinaryFibre (c : ChartMultiplierConstraint) (γ : D.J₀ c) : Set (D.J₀ c) :=
  { x | ∀ i, (D.relative i).base.IsStablyConjugate (γ.val i) (x.val i) }

/-- The ambient relative stable norm fibre, before imposing the scalar condition. -/
def ambientNormFibre (γ : D.P₀) : Set D.Pₑ :=
  {δ | ∀ i, (D.relative i).IsNormOf (γ i) (δ i)}

/-- The chart candidates for the stable norm fibre, in relative coordinates. -/
def normFibre (c : ChartMultiplierConstraint) (γ : D.J₀ c) : Set (D.Jₑ c) :=
  (D.Jₑ c).subtype ⁻¹' D.ambientNormFibre γ.val

end SimilitudeChartDatum
end RelativeData

section Classes

variable {G A : Type*} [Group G] [CommGroup A]

/-- The quotient of eligible multipliers by the ambient centralizer image and the chart
multiplier image. The formula on conjugators specifies its indexing of chart classes. -/
def ChartClassIndexing (ν : G →* A) (C B' : Subgroup A) (τ : G →* G)
    (x : C.comap ν) : Prop :=
  let J := C.comap ν
  let T := twistedCentralizer τ x.val
  let denominator := T.map ν ⊔ (ν.range ⊓ C)
  B' ≤ ν.range ∧ denominator ≤ B' ∧ Finite (B' ⧸ denominator.subgroupOf B') ∧
  (∀ g, twistedConj τ g x.val ∈ J ↔ ν g ∈ B') ∧
  ∀ g h : G, ν g ∈ B' → ν h ∈ B' →
    (IsTwistedConjugate J τ (twistedConj τ g x.val) (twistedConj τ h x.val) ↔
      ν h / ν g ∈ denominator)

end Classes

section RelativeComparisons

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)
  (c : ChartMultiplierConstraint)

/-- On the regular locus the relative norms and the common scalar norm describe the
chart fibre. Every eligible ambient twisted class can be represented at a chosen
preimage of the multiplier, and the two quotient groups index finite chart fibres. -/
def ChartNormFibreComparison [Finite I] [Nonempty I] : Prop :=
  (∀ s : D.extension.Lˣ, D.scalarNorm (D.scalarsₑ s) = D.scalars₀ (D.commonNorm s)) ∧
  (D.Qₑ c).map D.scalarNorm ≤ D.Q₀ c ∧
  D.Bₑ ⊓ D.scalarNorm.ker = D.Bₑ.map D.coboundary ∧
  ∀ γ : D.J₀ c, D.IsRegular γ.val →
    ((D.normFibre c γ).Nonempty ↔ D.ScalarNormCondition c γ ∧
      (D.ambientNormFibre γ.val).Nonempty) ∧
    (∀ δ ∈ D.ambientNormFibre γ.val, ∀ b ∈ D.Qₑ c, D.scalarNorm b = D.ν₀ γ.val →
      ∃ g : D.Pₑ, D.νₑ (twistedConj D.action g δ) = b ∧
        twistedConj D.action g δ ∈ D.ambientNormFibre γ.val) ∧
    (∀ x ∈ D.ordinaryFibre c γ, ChartClassIndexing D.ν₀ (D.C₀ c) D.B₀
      (MonoidHom.id D.P₀) x) ∧
    (∀ δ ∈ D.normFibre c γ, ChartClassIndexing D.νₑ (D.Cₑ c) (D.Bₑσ c)
      D.action.toMonoidHom δ) ∧
    (∀ x ∈ D.ordinaryFibre c γ, twistedCentralizer (MonoidHom.id (D.J₀ c)) x =
      (twistedCentralizer (MonoidHom.id D.P₀) x.val).comap (D.J₀ c).subtype) ∧
    (∀ δ ∈ D.normFibre c γ, twistedCentralizer (D.chartTwist c) δ =
      (twistedCentralizer D.action.toMonoidHom δ.val).comap (D.Jₑ c).subtype) ∧
    Nonempty (ConjugacyRepresentatives (MonoidHom.id (D.J₀ c)) (D.ordinaryFibre c γ)) ∧
    Nonempty (ConjugacyRepresentatives (D.chartTwist c) (D.normFibre c γ))

end RelativeComparisons

section SphericalExtensions

variable {P : Type*} [Group P] [TopologicalSpace P]

/-- The extension of a chart test takes its chart value throughout the ambient
double coset and vanishes on the double cosets disjoint from the chart. -/
structure IsChartSphericalExtension (J K : Subgroup P)
    (f : SchwartzBruhat J) (F : SchwartzBruhat P) : Prop where
  spherical : F ∈ Hecke.TestFunction.biInvariant K K
  on_doubleCosets : ∀ (x : J) (y : P),
    y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K → F y = f x
  support : Function.support (F : P → ℂ) ⊆
    ⋃ x : J, DoubleCoset.doubleCoset x.val (K : Set P) K

/-- The chart test in the coefficient integral over the common radical. -/
def chartTestOnProduct (J : Subgroup P) (f : SchwartzBruhat J) (x : P) : ℂ := by
  classical
  exact if h : x ∈ J then f ⟨x, h⟩ else 0

/-- Intersecting an ambient double coset through a chart point with the chart
recovers the double coset for the chart level. -/
def AmbientDoubleCosetRestricts (J K : Subgroup P) : Prop :=
  ∀ x : J,
    J.subtype ⁻¹' DoubleCoset.doubleCoset x.val (K : Set P) K =
      DoubleCoset.doubleCoset x (K.subgroupOf J : Set J) (K.subgroupOf J)

end SphericalExtensions

section Satake

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}

namespace SimilitudeChartDatum

variable [Fintype I] {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)]
  [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- Products of the diagonal tori and upper unipotent radicals. -/
abbrev T₀ := ∀ i, (D.relative i).base.T
abbrev Tₑ := ∀ i, (D.relative i).upper.T
abbrev N₀ := ∀ i, (D.relative i).base.N
abbrev Nₑ := ∀ i, (D.relative i).upper.N

def torusι₀ : D.T₀ →* D.P₀ :=
  MonoidHom.pi fun i => (D.relative i).base.T.subtype.comp (Pi.evalMonoidHom _ i)

def torusιₑ : D.Tₑ →* D.Pₑ :=
  MonoidHom.pi fun i => (D.relative i).upper.T.subtype.comp (Pi.evalMonoidHom _ i)

def radicalι₀ : D.N₀ →* D.P₀ :=
  MonoidHom.pi fun i => (D.relative i).base.N.subtype.comp (Pi.evalMonoidHom _ i)

def radicalιₑ : D.Nₑ →* D.Pₑ :=
  MonoidHom.pi fun i => (D.relative i).upper.N.subtype.comp (Pi.evalMonoidHom _ i)

/-- The chart tori and their levels in product coordinates. -/
def chartTorus₀ (c : ChartMultiplierConstraint) : Subgroup D.T₀ :=
  (D.J₀ c).comap D.torusι₀

def chartTorusₑ (c : ChartMultiplierConstraint) : Subgroup D.Tₑ :=
  (D.Jₑ c).comap D.torusιₑ

def chartTorusLevel₀ (c : ChartMultiplierConstraint) : Subgroup (D.chartTorus₀ c) :=
  (D.K₀.comap D.torusι₀).subgroupOf (D.chartTorus₀ c)

def chartTorusLevelₑ (c : ChartMultiplierConstraint) : Subgroup (D.chartTorusₑ c) :=
  (D.Kₑ.comap D.torusιₑ).subgroupOf (D.chartTorusₑ c)

/-- The multiplier valuations of a torus element are taken in normalized local
coordinates. The image of `C` below retains the local ramification factors. -/
def multiplierOrd₀ (s : D.A₀) : I → ℤ :=
  fun i => (LocalFieldData.ofInstances (F i)).ord (s i).val

def multiplierOrdₑ (s : D.Aₑ) : ∀ i, (D.relative i).extension.I → ℤ :=
  fun i j => ((D.relative i).extension.localData j).ord ((s i).val j)

/-- A Cartan cocharacter in the diagonal valuation coordinates of each factor. -/
def cartanOrd₀ (t : D.T₀) : ∀ i, (D.relative i).base.unitary.W → Fin n → ℤ :=
  fun i w j => ((D.relative i).base.unitary.localData w).ord
    (((D.relative i).base.linearMatrix (t i).val) j j w)

def cartanOrdₑ (t : D.Tₑ) : ∀ i, (D.relative i).upper.unitary.W → Fin n → ℤ :=
  fun i w j => ((D.relative i).upper.unitary.localData w).ord
    (((D.relative i).upper.linearMatrix (t i).val) j j w)

def torusNorm : D.Tₑ →* D.T₀ :=
  MonoidHom.pi fun i => (D.relative i).torusNorm.comp (Pi.evalMonoidHom _ i)

def torusNormCharacter (χ : D.T₀ →* ℂˣ) : D.Tₑ →* ℂˣ := χ.comp D.torusNorm

def UnramifiedProductCharacter :=
  {χ : D.T₀ →* ℂˣ // ∀ t, D.torusι₀ t ∈ D.K₀ → χ t = 1}

def satakeCoefficient₀ (f : D.P₀ → ℂ) (t : D.T₀) : ℂ :=
  (∫ u : D.N₀, f (D.torusι₀ t * D.radicalι₀ u)
      ∂Measure.pi (fun i => (D.relative i).base.radicalHaar)) *
    ∏ i, (Real.sqrt ((D.relative i).base.borelModulus (t i)) : ℂ)

def satakeCoefficientₑ (f : D.Pₑ → ℂ) (t : D.Tₑ) : ℂ :=
  (∫ u : D.Nₑ, f (D.torusιₑ t * D.radicalιₑ u)
      ∂Measure.pi (fun i => (D.relative i).upper.radicalHaar)) *
    ∏ i, (Real.sqrt ((D.relative i).upper.borelModulus (t i)) : ℂ)

def satakeTransform₀ (f : D.P₀ → ℂ) (χ : D.T₀ →* ℂˣ) : ℂ :=
  ∫ t : D.T₀, D.satakeCoefficient₀ f t * (χ t : ℂ)
    ∂Measure.pi (fun i => (D.relative i).base.torusHaar)

def satakeTransformₑ (f : D.Pₑ → ℂ) (χ : D.Tₑ →* ℂˣ) : ℂ :=
  ∫ t : D.Tₑ, D.satakeCoefficientₑ f t * (χ t : ℂ)
    ∂Measure.pi (fun i => (D.relative i).upper.torusHaar)

/-- The relative Satake character condition in the ambient products. -/
def IsProductNormPair (f : SchwartzBruhat D.P₀) (φ : SchwartzBruhat D.Pₑ) : Prop :=
  f ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀ ∧
  φ ∈ Hecke.TestFunction.biInvariant D.Kₑ D.Kₑ ∧
  ∀ χ : D.UnramifiedProductCharacter,
    D.satakeTransform₀ f χ.val = D.satakeTransformₑ φ (D.torusNormCharacter χ.val)

/-- The chart Satake condition uses the product radical in the coefficient
integral and the separately normalized Haar measures on the chart tori. -/
def IsChartNormPair (c : ChartMultiplierConstraint)
    (μ₀ : Measure (D.chartTorus₀ c)) (μₑ : Measure (D.chartTorusₑ c))
    (f : SchwartzBruhat (D.J₀ c)) (φ : SchwartzBruhat (D.Jₑ c)) : Prop :=
  f ∈ D.Hecke₀ c ∧ φ ∈ D.Heckeₑ c ∧
  ∀ χ : D.UnramifiedProductCharacter,
    (∫ t : D.chartTorus₀ c, D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t.val *
      (χ.val t.val : ℂ) ∂μ₀) =
    ∫ t : D.chartTorusₑ c, D.satakeCoefficientₑ (chartTestOnProduct (D.Jₑ c) φ) t.val *
      (D.torusNormCharacter χ.val t.val : ℂ) ∂μₑ

end SimilitudeChartDatum

variable {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- Chart Cartan double cosets extend to the product with the same cocharacters.
The normalized coefficients agree along the chart lattice, and the relative
torus norm respects this lattice and the common scalar norm. -/
def ChartSatakeComparison [Fintype I] [Nonempty I] (c : ChartMultiplierConstraint) : Prop :=
  AmbientDoubleCosetRestricts (D.J₀ c) D.K₀ ∧
  AmbientDoubleCosetRestricts (D.Jₑ c) D.Kₑ ∧
  (∀ x : D.J₀ c, ∃ t : D.T₀, D.torusι₀ t ∈ D.J₀ c ∧
    x.val ∈ DoubleCoset.doubleCoset (D.torusι₀ t) (D.K₀ : Set D.P₀) D.K₀) ∧
  (∀ x : D.Jₑ c, ∃ t : D.Tₑ, D.torusιₑ t ∈ D.Jₑ c ∧
    x.val ∈ DoubleCoset.doubleCoset (D.torusιₑ t) (D.Kₑ : Set D.Pₑ) D.Kₑ) ∧
  (∀ t : D.T₀, D.multiplierOrd₀ (D.ν₀ (D.torusι₀ t)) ∈
      D.multiplierOrd₀ '' (D.C₀ c : Set D.A₀) ↔
    ∃ t' : D.T₀, D.torusι₀ t' ∈ D.J₀ c ∧ D.cartanOrd₀ t' = D.cartanOrd₀ t) ∧
  (∀ t : D.Tₑ, D.multiplierOrdₑ (D.νₑ (D.torusιₑ t)) ∈
      D.multiplierOrdₑ '' (D.Cₑ c : Set D.Aₑ) ↔
    ∃ t' : D.Tₑ, D.torusιₑ t' ∈ D.Jₑ c ∧ D.cartanOrdₑ t' = D.cartanOrdₑ t) ∧
  (∀ u : D.N₀, D.ν₀ (D.radicalι₀ u) = 1) ∧
  (∀ u : D.Nₑ, D.νₑ (D.radicalιₑ u) = 1) ∧
  (∀ t : D.Tₑ, D.ν₀ (D.torusι₀ (D.torusNorm t)) = D.scalarNorm (D.νₑ (D.torusιₑ t))) ∧
  (∀ t : D.Tₑ, D.torusιₑ t ∈ D.Jₑ c → D.torusι₀ (D.torusNorm t) ∈ D.J₀ c) ∧
  (∀ t u : D.Tₑ, D.cartanOrdₑ t = D.cartanOrdₑ u →
    D.cartanOrd₀ (D.torusNorm t) = D.cartanOrd₀ (D.torusNorm u)) ∧
  (∀ (s : D.extension.Lˣ) (k : ℤ),
    (∀ j, (D.extension.localData j).ord (s.val j) = k) →
    (LocalFieldData.ofInstances F₀).ord (D.commonNorm s).val = (D.degree : ℤ) * k) ∧
  (∀ (f : SchwartzBruhat (D.J₀ c)), f ∈ D.Hecke₀ c →
    ∃ F, IsChartSphericalExtension (D.J₀ c) D.K₀ f F) ∧
  (∀ (φ : SchwartzBruhat (D.Jₑ c)), φ ∈ D.Heckeₑ c →
    ∃ Φ, IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ) ∧
  (∀ (f : ∀ i, SchwartzBruhat (D.relative i).base.G)
      (φ : ∀ i, SchwartzBruhat (D.relative i).upper.G),
    (∀ i, IsNormPair (D.relative i) (f i) (φ i)) →
      D.IsProductNormPair (SchwartzBruhat.piTensor f) (SchwartzBruhat.piTensor φ)) ∧
  ∃ (μ₀ : Measure (D.chartTorus₀ c)) (μₑ : Measure (D.chartTorusₑ c)),
    μ₀.IsHaarMeasure ∧ μₑ.IsHaarMeasure ∧
    μ₀ (D.chartTorusLevel₀ c).carrier = 1 ∧
    μₑ (D.chartTorusLevelₑ c).carrier = 1 ∧
    ∀ f φ F Φ, IsChartSphericalExtension (D.J₀ c) D.K₀ f F →
      IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ →
      (∀ t : D.T₀, D.torusι₀ t ∈ D.J₀ c →
        D.satakeCoefficient₀ F t = D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t) ∧
      (∀ t : D.Tₑ, D.torusιₑ t ∈ D.Jₑ c →
        D.satakeCoefficientₑ Φ t = D.satakeCoefficientₑ (chartTestOnProduct (D.Jₑ c) φ) t) ∧
      (∀ t : D.T₀, D.multiplierOrd₀ (D.ν₀ (D.torusι₀ t)) ∉
        D.multiplierOrd₀ '' (D.C₀ c : Set D.A₀) → D.satakeCoefficient₀ F t = 0) ∧
      (∀ t : D.Tₑ, D.multiplierOrdₑ (D.νₑ (D.torusιₑ t)) ∉
        D.multiplierOrdₑ '' (D.Cₑ c : Set D.Aₑ) → D.satakeCoefficientₑ Φ t = 0) ∧
      (D.IsChartNormPair c μ₀ μₑ f φ ↔ D.IsProductNormPair F Φ) ∧
      (D.IsChartNormPair c μ₀ μₑ f φ → ∀ γ : D.J₀ c, D.IsRegular γ.val →
        ¬D.ScalarNormCondition c γ → f γ = 0)

end Satake

section MeasureComparison

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A]

/-- The multiplier quotient `B/Q`, where `B` is the image of the ambient multiplier. -/
abbrev ChartMultiplierQuotient (ν : P →* A) (C : Subgroup A) :=
  ν.range ⧸ C.subgroupOf ν.range

def chartMultiplierProjection (ν : P →* A) (C : Subgroup A) :
    P →* ChartMultiplierQuotient ν C :=
  (QuotientGroup.mk' (C.subgroupOf ν.range)).comp ν.rangeRestrict

/-- The scalar base of the orbital quotient. -/
abbrev ChartOrbitalBase (ν : P →* A) (C : Subgroup A) (T : Subgroup P) :=
  LeftQuotient (T.map (chartMultiplierProjection ν C))

def chartOrbitalBasePoint (ν : P →* A) (C : Subgroup A) (T : Subgroup P)
    (g : P) : ChartOrbitalBase ν C T :=
  leftQuotientMap _ (chartMultiplierProjection ν C g)

/-- The fibre centralizer is the intersection of the conjugated ambient
centralizer with the chart group. -/
abbrev chartFibreCentralizer (J : Subgroup P) (τ : P →* P) (x g : P) : Subgroup J :=
  (twistedCentralizer τ (twistedConj τ g x)).comap J.subtype

/-- The inclusion of the fibre into the ambient orbital quotient, `[j] ↦ [g * j]`. -/
def chartFibreInclusion (J : Subgroup P) (τ : P →* P) (x g : P) :
    LeftQuotient (chartFibreCentralizer J τ x g) → LeftQuotient (twistedCentralizer τ x) :=
  descend _ (fun j => leftQuotientMap _ (g * j.val)) (by
    intro h j
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change (g * (h.val.val * j.val)) * (g * j.val)⁻¹ ∈ twistedCentralizer τ x
    rw [show (g * (h.val.val * j.val)) * (g * j.val)⁻¹ = g * h.val.val * g⁻¹ by group]
    apply (conj_mem_twistedCentralizer_iff τ g x _).mp
    have hh : h.val.val ∈ twistedCentralizer τ (twistedConj τ g x) := h.property
    simpa only [show g⁻¹ * (g * h.val.val * g⁻¹) * g = h.val.val by group]
      using hh)

variable [TopologicalSpace P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace A] [IsTopologicalGroup A]

local instance (ν : P →* A) (C : Subgroup A) : MeasurableSpace (ChartMultiplierQuotient ν C) :=
  borel _

local instance (ν : P →* A) (C : Subgroup A) : BorelSpace (ChartMultiplierQuotient ν C) :=
  ⟨rfl⟩

/-- Quotient measures for a single ambient orbit and its chart fibres. The
measure on the scalar image of the centralizer normalizes the transport of
centralizer Haar to each chart fibre. -/
structure ChartOrbitalDisintegration (ν : P →* A) (C : Subgroup A) (K : Subgroup P)
    (τ : P →* P) (x : P) (μP : Measure P)
    (μT : Measure (twistedCentralizer τ x)) where
  chartHaar : Measure (C.comap ν)
  scalarHaar : Measure (ChartMultiplierQuotient ν C)
  imageHaar : Measure ((twistedCentralizer τ x).map (chartMultiplierProjection ν C))
  intersectionHaar : Measure ((C.comap ν).subgroupOf (twistedCentralizer τ x))
  intersectionQuotient : Measure (LeftQuotient ((C.comap ν).subgroupOf (twistedCentralizer τ x)))
  scalarQuotient : Measure (ChartOrbitalBase ν C (twistedCentralizer τ x))
  ambientQuotient : Measure (LeftQuotient (twistedCentralizer τ x))
  fibreHaar (g : P) : Measure (chartFibreCentralizer (C.comap ν) τ x g)
  fibreQuotient (g : P) : Measure (LeftQuotient (chartFibreCentralizer (C.comap ν) τ x g))
  lift (b : ChartOrbitalBase ν C (twistedCentralizer τ x)) : P
  lift_spec (b) : chartOrbitalBasePoint ν C (twistedCentralizer τ x) (lift b) = b
  chartHaar_isHaar : chartHaar.IsHaarMeasure
  chartLevel_volume : chartHaar (K.subgroupOf (C.comap ν)).carrier = 1
  scalarHaar_isHaar : scalarHaar.IsHaarMeasure
  unitImage_volume : scalarHaar (K.map (chartMultiplierProjection ν C)).carrier = 1
  imageHaar_isHaar : imageHaar.IsHaarMeasure
  imageUnit_volume : imageHaar
    ((K.map (chartMultiplierProjection ν C)).subgroupOf
      ((twistedCentralizer τ x).map (chartMultiplierProjection ν C))).carrier = 1
  intersectionHaar_isHaar : intersectionHaar.IsHaarMeasure
  intersectionHaar_right : intersectionHaar.IsMulRightInvariant
  imageHaar_right : imageHaar.IsMulRightInvariant
  ambientHaar_right : μT.IsMulRightInvariant
  fibreHaar_isHaar (g) : (fibreHaar g).IsHaarMeasure
  fibreHaar_right (g) : (fibreHaar g).IsMulRightInvariant
  intersection_compatible :
    letI := intersectionHaar_right
    IsCompatible _ μT intersectionHaar intersectionQuotient
  intersection_transport :
    ∃ e : LeftQuotient ((C.comap ν).subgroupOf (twistedCentralizer τ x)) →
        (twistedCentralizer τ x).map (chartMultiplierProjection ν C),
      (∀ t : twistedCentralizer τ x,
        (e (leftQuotientMap _ t)).val = chartMultiplierProjection ν C t.val) ∧
      MeasurePreserving e intersectionQuotient imageHaar
  fibre_transport (g : P) :
    ∃ e : ((C.comap ν).subgroupOf (twistedCentralizer τ x)) ≃ₜ*
        chartFibreCentralizer (C.comap ν) τ x g,
      (∀ t, (e t).val.val = g⁻¹ * t.val.val * g) ∧
      MeasurePreserving e intersectionHaar (fibreHaar g)
  scalar_compatible :
    letI := imageHaar_right
    IsCompatible _ scalarHaar imageHaar scalarQuotient
  ambient_compatible :
    letI := ambientHaar_right
    IsCompatible _ μP μT ambientQuotient
  fibre_compatible (g : P) :
    letI := fibreHaar_right g
    IsCompatible _ chartHaar (fibreHaar g) (fibreQuotient g)
  integral_formula (h : LeftQuotient (twistedCentralizer τ x) → ℂ)
      (hc : Continuous h) (hs : HasCompactSupport h) :
    let inner := fun b =>
      ∫ q, h (chartFibreInclusion (C.comap ν) τ x (lift b) q) ∂fibreQuotient (lift b)
    (∀ b, Integrable (fun q => h (chartFibreInclusion (C.comap ν) τ x (lift b) q))
      (fibreQuotient (lift b))) ∧
    Integrable h ambientQuotient ∧ Integrable inner scalarQuotient ∧
    (∫ q, h q ∂ambientQuotient) = ∫ b, inner b ∂scalarQuotient

/-- A finite family of conjugators giving precisely the chart classes of an
ambient orbit that meets the chart. -/
def IsChartClassFamily (J : Subgroup P) (τ : P →* P) (x : P)
    {m : ℕ} (r : Fin m → P) : Prop :=
  (∀ i, twistedConj τ (r i) x ∈ J) ∧
  (∀ g : P, twistedConj τ g x ∈ J →
    ∃ i, IsTwistedConjugate J τ (twistedConj τ (r i) x) (twistedConj τ g x)) ∧
  ∀ i j, IsTwistedConjugate J τ (twistedConj τ (r i) x) (twistedConj τ (r j) x) → i = j

/-- The scalar piece above one chart class, obtained by multiplying its
conjugator on the right by the ambient level. -/
def chartClassPiece (ν : P →* A) (C : Subgroup A) (K T : Subgroup P) (g : P) :
    Set (ChartOrbitalBase ν C T) :=
  Set.range fun k : K => chartOrbitalBasePoint ν C T (g * k.val)

/-- Comparison for the actual orbital integrals of a spherical extension. -/
def ChartOrbitalClassSum {ν : P →* A} {C : Subgroup A} {K : Subgroup P}
    {τ : P →* P} {x : P} {μP : Measure P} {μT : Measure (twistedCentralizer τ x)}
    (M : ChartOrbitalDisintegration ν C K τ x μP μT)
    (f : SchwartzBruhat (C.comap ν)) (F : SchwartzBruhat P) : Prop :=
  let T := twistedCentralizer τ x
  ∀ {m : ℕ} (r : Fin m → P), IsChartClassFamily (C.comap ν) τ x r →
    let piece := fun i => chartClassPiece ν C K T (r i)
    let orbit := twistedOrbitFunction τ x (F : P → ℂ)
    let chartOrbit := fun i q => twistedOrbitFunction τ x (chartTestOnProduct (C.comap ν) f)
      (chartFibreInclusion (C.comap ν) τ x (r i) q)
    (∀ i, IsCompact (piece i) ∧ MeasurableSet (piece i) ∧ M.scalarQuotient (piece i) = 1) ∧
    Pairwise (fun i j => Disjoint (piece i) (piece j)) ∧
    (∀ g, F (twistedConj τ g x) ≠ 0 →
      chartOrbitalBasePoint ν C T g ∈ ⋃ i, piece i) ∧
    Integrable orbit M.ambientQuotient ∧
    (∀ i, Integrable (chartOrbit i) (M.fibreQuotient (r i))) ∧
    twistedOrbitalIntegral τ x M.ambientQuotient F =
      ∑ i, ∫ q, chartOrbit i q ∂M.fibreQuotient (r i)

/-- Every normalization of the ambient regular centralizer determines
compatible chart orbital measures and the orbital sum. -/
def HasChartOrbitalDisintegration (ν : P →* A) (C : Subgroup A) (K : Subgroup P)
    (τ : P →* P) (x : C.comap ν) : Prop :=
  (∃ (m : ℕ) (r : Fin m → P), IsChartClassFamily (C.comap ν) τ x.val r) ∧
  ∀ (μP : Measure P) (μT : Measure (twistedCentralizer τ x.val)),
    μP.IsHaarMeasure → μP K.carrier = 1 → μT.IsHaarMeasure →
    ∃ M : ChartOrbitalDisintegration ν C K τ x.val μP μT,
      ∀ f F, IsChartSphericalExtension (C.comap ν) K f F → ChartOrbitalClassSum M f F

end MeasureComparison

section RelativeMeasures

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- At an associated regular pair the ambient centralizer transport preserves
the multipliers, including their intersections with the chart constraints.
With the specified quotient masses the same transport preserves the chart
centralizer Haar measures induced from associated ambient measures. -/
def ChartAssociatedCentralizerMeasures (c : ChartMultiplierConstraint)
    (γ : D.J₀ c) (δ : D.Jₑ c) : Prop :=
  letI : MeasurableSpace D.P₀ := borel D.P₀
  letI : BorelSpace D.P₀ := ⟨rfl⟩
  letI : MeasurableSpace D.Pₑ := borel D.Pₑ
  letI : BorelSpace D.Pₑ := ⟨rfl⟩
  let τ₀ := MonoidHom.id D.P₀
  let τₑ := D.action.toMonoidHom
  let T₀ := twistedCentralizer τ₀ γ.val
  let Tₑ := twistedCentralizer τₑ δ.val
  (T₀.map D.ν₀).map D.extendScalars = Tₑ.map D.νₑ ∧
  ((T₀.map D.ν₀) ⊓ D.Q₀ c).map D.extendScalars = (Tₑ.map D.νₑ) ⊓ D.Qₑ c ∧
  ∃ e : T₀ ≃ₜ* Tₑ,
    (∀ t, D.νₑ (e t).val = D.extendScalars (D.ν₀ t.val)) ∧
    ∀ (μP₀ : Measure D.P₀) (μPₑ : Measure D.Pₑ) (μT₀ : Measure T₀) (μTₑ : Measure Tₑ)
      (M₀ : ChartOrbitalDisintegration D.ν₀ (D.C₀ c) D.K₀ τ₀ γ.val μP₀ μT₀)
      (Mₑ : ChartOrbitalDisintegration D.νₑ (D.Cₑ c) D.Kₑ τₑ δ.val μPₑ μTₑ),
      MeasurePreserving e μT₀ μTₑ →
      ∃ eJ : (D.J₀ c).subgroupOf T₀ ≃ₜ* (D.Jₑ c).subgroupOf Tₑ,
        (∀ t, (eJ t).val = e t.val) ∧
        MeasurePreserving eJ M₀.intersectionHaar Mₑ.intersectionHaar

/-- Disintegration of both regular product orbital integrals into chart sums.
The multiplier identities identify the scalar support and the unit pieces of
quotient mass one. -/
def ChartQuotientMeasureComparison [Finite I] [Nonempty I] (c : ChartMultiplierConstraint) : Prop :=
  letI : MeasurableSpace D.P₀ := borel D.P₀
  letI : BorelSpace D.P₀ := ⟨rfl⟩
  letI : MeasurableSpace D.Pₑ := borel D.Pₑ
  letI : BorelSpace D.Pₑ := ⟨rfl⟩
  let fixedMultipliers := D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ)
  let fixedPoints := D.action.toMonoidHom.eqLocus (MonoidHom.id D.Pₑ)
  let τ₀ := MonoidHom.id D.P₀
  let τₑ := D.action.toMonoidHom
  D.Bₑσ c = (D.Bₑ ⊓ fixedMultipliers) ⊔ D.Qₑ c ∧
  (D.Kₑ.map D.νₑ) ⊓ fixedMultipliers ≤
    (D.Kₑ ⊓ Subgroup.center D.Pₑ ⊓ fixedPoints).map D.νₑ ∧
  ∀ γ : D.J₀ c, D.IsRegular γ.val →
    (∀ x ∈ D.ordinaryFibre c γ,
      D.K₀.map D.ν₀ ≤ (twistedCentralizer τ₀ x.val).map D.ν₀ ∧
      HasChartOrbitalDisintegration D.ν₀ (D.C₀ c) D.K₀ τ₀ x) ∧
    ∀ δ ∈ D.normFibre c γ,
      (∀ (φ : SchwartzBruhat (D.Jₑ c)) (Φ : SchwartzBruhat D.Pₑ),
        IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ →
        ∀ g, Φ (twistedConj τₑ g δ.val) ≠ 0 → D.νₑ g ∈ D.Bₑσ c ⊔ D.Kₑ.map D.νₑ) ∧
      HasChartOrbitalDisintegration D.νₑ (D.Cₑ c) D.Kₑ τₑ δ ∧
      ChartAssociatedCentralizerMeasures D c γ δ

end RelativeMeasures

end Langlands.BaseChange.Unitary
