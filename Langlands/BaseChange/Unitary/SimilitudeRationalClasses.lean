import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.Global.NumberFieldAdeleTensorComparison
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints

/-! # Rational classes over adelic similitude norms -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section NormCohomology

variable (k K P : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P]

/-- The first cohomology of the centralizer torus in norm coordinates. -/
abbrev SimilitudeRationalNormCohomology [FiniteDimensional K P] :=
  Kˣ ⧸ ((LocalClassField.normUnits K P).range ⊔ (Units.map (algebraMap k K).toMonoidHom).range)

/-- Local centralizer cohomology in determinant norm coordinates, including
completions where the tensor algebras have several field factors. -/
abbrev SimilitudeLocalNormCohomology (F : Type) [Field F] [Algebra k F] :=
  (K ⊗[k] F)ˣ ⧸
    ((Langlands.Algebra.tensorNormUnits K P (K ⊗[k] F)).range ⊔
      (Units.map (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F).toMonoidHom).range)

/-- Take the component above `v` of an idèle in the completed tensor algebra. -/
def similitudeFiniteIdeleCoordinate [FiniteDimensional k K] (v : Langlands.Global.FinitePlace k) :
    Ideles K →* (K ⊗[k] FiniteCompletion k v)ˣ :=
  (Units.map (Algebra.TensorProduct.lTensor (S := K) K (adeleProjection k (.inr v))).toMonoidHom).comp
    (Units.map (numberFieldAdeleTensorEquiv k K).symm.toMonoidHom)

/-- The adelic first cohomology in norm coordinates prior to dividing out
rational classes. -/
abbrev SimilitudeAdelicNormCohomology :=
  Ideles K ⧸ ((ideleNorm (K := K) (L := P)).toMonoidHom.range ⊔
    (ideleInclusion (K := k) (L := K)).toMonoidHom.range)

/-- The torus class-module obstruction quotient, expressed on idèles by
including the principal idèles in the denominator. -/
abbrev SimilitudeNormObstruction :=
  Ideles K ⧸ (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (ideleNorm (K := K) (L := P)).toMonoidHom.range ⊔
    (ideleInclusion (K := k) (L := K)).toMonoidHom.range)

/-- The idèle followed by its class in the obstruction quotient. -/
def similitudeObstructionOfIdele (a : Ideles K) : SimilitudeNormObstruction k K P :=
  QuotientGroup.mk a

/-- Idèles that are trivial at every place outside the places above `v`. -/
def IsSimilitudeIdeleAt (v : Langlands.Global.FinitePlace k) (a : Ideles K) : Prop :=
  (∀ w : NumberField.InfinitePlace K, infiniteIdeleProjection K w a = 1) ∧
  ∀ w : Langlands.Global.FinitePlace K, w.under (𝓞 k) ≠ v → finiteIdeleProjection K w a = 1

variable (M : Type) [Field M] [NumberField M] [Algebra k M] [IsQuadraticExtension k M]
  [FiniteDimensional K P] (n l : ℕ)

private local instance : FiniteDimensional k M :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)

private local instance : IsAbelianGalois k M where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := M ≃ₐ[k] M)).mul_comm x y⟩

/-- Localization is given by principal idèles. In even rank the cocentre
map is the quadratic Artin symbol of the norm to `k`. Restriction to
the extension raises that symbol to the extension degree. -/
structure SimilitudeNormCohomologyMaps where
  localization : SimilitudeRationalNormCohomology k K P →* SimilitudeAdelicNormCohomology k K P
  localization_mk : ∀ a : Kˣ, localization (QuotientGroup.mk a) =
    QuotientGroup.mk (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a)
  finiteKernel : Finite localization.ker
  cocentre : SimilitudeNormObstruction k K P →* (M ≃ₐ[k] M)
  cocentre_mk : ∀ a : Ideles K,
    cocentre (similitudeObstructionOfIdele k K P a) =
      if 2 ∣ n then Artin.arithmeticFiniteArtin k M
        (QuotientGroup.mk (ideleNorm (K := k) (L := K) a)) else 1
  cocentreInjective : Function.Injective cocentre
  obstructionOrder : Nat.card (SimilitudeNormObstruction k K P) = Nat.gcd 2 n
  upperCocentre : SimilitudeNormObstruction k K P →* (M ≃ₐ[k] M)
  upperCocentre_eq : ∀ b, upperCocentre b = cocentre b ^ l
  upperKernelOrder : Nat.card upperCocentre.ker = Nat.gcd (Nat.gcd 2 n) l

end NormCohomology

section Orbits

variable {X : Type} [Group X]

/-- Twisted conjugacy using the specified subgroup of conjugators. -/
def similitudeTwistedClassSetoid (C : Subgroup X) (θ : X →* X) (p : X → Prop) :
    Setoid {x // p x} where
  r a b := IsTwistedConjugate C θ a.val b.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨1, C.one_mem, by simp⟩
    · rintro a b ⟨x, hx, h⟩
      refine ⟨x⁻¹, C.inv_mem hx, ?_⟩
      rw [← h, inv_inv, map_inv]
      group
    · rintro a b c ⟨x, hx, h⟩ ⟨y, hy, h'⟩
      refine ⟨x * y, C.mul_mem hx hy, ?_⟩
      rw [← h', ← h, mul_inv_rev, map_mul]
      group

/-- The rational classes in one actual adelic conjugacy class. The same
quotient applies to conjugacy and to generator-twisted conjugacy. -/
abbrev SimilitudeRationalLifts (Γ : Subgroup X) (θ : X →* X) (x : X) :=
  Quotient (similitudeTwistedClassSetoid Γ θ
    (fun y => y ∈ Γ ∧ IsTwistedConjugate ⊤ θ x y))

variable [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]

/-- The finite support of an unrestricted stable orbital sum on a norm-one
adelic group. All classes in the support are taken up to adelic conjugacy. -/
structure SimilitudeStableOrbitalSum (θ : X →* X) (mu : Measure X)
    (f : X → ℂ) (p : X → Prop) where
  measures : SimilitudeLocalOrbitalMeasures θ mu
  integrable : ∀ x, p x → Integrable (twistedOrbitFunction θ x f) (measures.quotient x)
  invariant : ∀ x y, p x → p y → IsTwistedConjugate ⊤ θ x y →
    measures.value f x = measures.value f y
  support : SimilitudeFibreRepresentatives θ (fun x => p x ∧ measures.value f x ≠ 0)

/-- Sum of the orbital integrals over all contributing adelic classes in the fibre. -/
def SimilitudeStableOrbitalSum.value {θ : X →* X} {mu : Measure X} {f : X → ℂ} {p : X → Prop}
    (r : SimilitudeStableOrbitalSum θ mu f p) : ℂ :=
  ∑ i, r.measures.value f (r.support.point i)

end Orbits

section AdelicParameters

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]

/-- Local stable conjugacy of an adelic point to the rational parameter at every place. -/
def IsSimilitudeAdelicStableClass (g : RationalGroupPoints k G) (x : AdelicGroupPoints k G) : Prop :=
  (∀ v : NumberField.InfinitePlace k, SimilitudeStablyConjugate (k := k) (F := v.Completion) (G := G)
    (atPlace k G (.inl v) (rational k G g)) (atPlace k G (.inl v) x)) ∧
  ∀ v : Langlands.Global.FinitePlace k,
    SimilitudeStablyConjugate (k := k) (F := FiniteCompletion k v) (G := G)
      (atPlace k G (.inr v) (rational k G g)) (atPlace k G (.inr v) x)

/-- Local stable norm matching to the rational parameter at every place. -/
def IsSimilitudeAdelicNormClass (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (g : RationalGroupPoints k G) (y : AdelicGroupPoints k H) : Prop :=
  (∀ v : NumberField.InfinitePlace k, IsSimilitudeStableNorm (k := k) (F := v.Completion) j τ l
    (atPlace k G (.inl v) (rational k G g)) (atPlace k H (.inl v) y)) ∧
  ∀ v : Langlands.Global.FinitePlace k, IsSimilitudeStableNorm (k := k) (F := FiniteCompletion k v) j τ l
    (atPlace k G (.inr v) (rational k G g)) (atPlace k H (.inr v) y)

end AdelicParameters

section Fibres

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [IsTotallyReal L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

/-- The fibres of adelic conjugacy and twisted conjugacy classes. -/
abbrev SimilitudeOrdinaryAdelicClasses (g : RationalGroupPoints k G) :=
  Quotient (similitudeTwistedClassSetoid ⊤ (MonoidHom.id X) (fun x => baseFibre[g, x]))

abbrev SimilitudeTwistedAdelicClasses (g : RationalGroupPoints k G) :=
  Quotient (similitudeTwistedClassSetoid ⊤ θ (fun y => upperFibre[g, y]))

/-- The norm descends to a rational stable parameter on the compact inner
form, and rational stable parameters are distinguished by a local fibre. -/
def SimilitudeRationalNormDescent : Prop :=
  (∀ y : RationalGroupPoints k H,
    IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y) →
    ∃ g : RationalGroupPoints k G,
      IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) ∧
      IsSimilitudeStableNorm (k := k) (F := k) j τ l g y ∧
      upperFibre[g, rationalNormOne k H y]) ∧
  ∀ g g' : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    baseFibre[g, rationalNormOne k G g'] →
    SimilitudeStablyConjugate (k := k) (F := k) g g'

variable (K P : Type) [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [IsQuadraticExtension K P]

/-- The field in the division algebra, its involution-fixed field, and the
norm equation on the actual regular centralizer. -/
structure SimilitudeRegularCentralizerFields (g : RationalGroupPoints k G) where
  rank : Module.finrank k K = n
  compositum : (K ⊗[k] M) ≃ₐ[k] P
  fromFixed : ∀ x : K, compositum (x ⊗ₜ[k] (1 : M)) = algebraMap K P x
  fromCM : ∀ x : M, compositum ((1 : K) ⊗ₜ[k] x) = algebraMap M P x
  centralizer : P ≃ₐ[k] (s).similitudeCentralizerAlgebra
    ((s).basePointsEquiv.symm
      (Langlands.Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv
        D.basis s (CommAlgCat.of k k) g))
  centralizerCM : ∀ x : M, (centralizer (algebraMap M P x)).val = algebraMap M B x
  involutionFixed : ∀ x : P, s (centralizer x).val = (centralizer x).val ↔
    x ∈ Set.range (algebraMap K P)
  involutionNorm : ∀ x : P, s (centralizer x).val * (centralizer x).val =
    (centralizer (algebraMap K P (Algebra.norm K x))).val

variable [FiniteDimensional k K] [FiniteDimensional K P]

/-- The extended regular centralizer field in the extended similitude algebra. -/
private def similitudeCentralizerTensorInclusion {g : RationalGroupPoints k G}
    (C : SimilitudeRegularCentralizerFields D K P g) (R : Type) [CommRing R] [Algebra k R] :
    P ⊗[K] (K ⊗[k] R) →ₐ[k] R ⊗[k] B :=
  let e := (Algebra.TensorProduct.cancelBaseChange k K K P R).restrictScalars k
  let i := (Subalgebra.val _).comp C.centralizer.toAlgHom
  (Algebra.TensorProduct.map (AlgHom.id k R) i).comp
    ((Algebra.TensorProduct.comm k P R).toAlgHom.comp e.toAlgHom)

/-- A change at the stabilizing place leaves the local twisted class at
every other place fixed. -/
def SimilitudeSameAwayFromStabilizer (x y : Y) : Prop :=
  ∀ v : Place k, v ≠ .inr D.v₁ →
    IsTwistedConjugate ⊤ (GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k v))
      (atPlace k H v x) (atPlace k H v y)

/-- The boundary of a local determinant norm class equals the relative cocycle
of a geometric twisted conjugator. The norm conjugator identifies the
centralizer of the rational parameter with the twisted centralizer. -/
def IsSimilitudeStabilizerInvariant {g : RationalGroupPoints k G}
    (C : SimilitudeRegularCentralizerFields D K P g) (y z : Y)
    (a : SimilitudeLocalNormCohomology k K P (FiniteCompletion k D.v₁)) : Prop :=
  let v := D.v₁
  let F := FiniteCompletion k v
  let R := AlgebraicClosure F
  let A := CommAlgCat.of k R
  let gR := (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k R)) g
  let yR := geometricPointMap H (atPlace k H (.inr v) y)
  let zR := geometricPointMap H (atPlace k H (.inr v) z)
  let θR := (H).affinePointsTarget (τ).asIso.hom A
  let jR := (G).affinePointsTarget j A
  let extendK := Algebra.TensorProduct.lTensor (S := K) K
    ((Algebra.ofId F R).restrictScalars k)
  let includeP := similitudeCentralizerTensorInclusion D K P C R
  ∃ (c h : (H).affinePoints A) (u : (K ⊗[k] F)ˣ) (b : (P ⊗[K] (K ⊗[k] R))ˣ),
    c⁻¹ * jR gR * c = similitudeOrderedNorm θR l yR ∧
    h⁻¹ * yR * θR h = zR ∧
    QuotientGroup.mk u = a ∧
    Langlands.Algebra.tensorNormUnits K P (K ⊗[k] R) b = Units.map extendK.toMonoidHom u ∧
    ∀ ρ : R ≃ₐ[F] R,
      let actH := (H).affinePointMap (CommAlgCat.ofHom (ρ.toAlgHom.restrictScalars k))
      let actK := Algebra.TensorProduct.lTensor (S := K) K (ρ.toAlgHom.restrictScalars k)
      let actP := Algebra.TensorProduct.lTensor (S := P) P actK
      ∃ t : twistedCentralizer (MonoidHom.id _) gR,
        let tB := Langlands.Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv
          D.basis s A t.val
        ((s).baseChange R).underlyingUnit tB =
          Units.map includeP.toMonoidHom (b * (Units.map actP.toMonoidHom b)⁻¹) ∧
        ((s).baseChange R).multiplier tB = 1 ∧
        h * (actH h)⁻¹ = c⁻¹ * jR t.val * c

/-- The local class variation is represented by idèles supported at the
stabilizing place. Their quadratic Artin symbols give the change in
obstruction, including for a fibre without a chosen rational point. -/
structure SimilitudeFibreObstruction (g : RationalGroupPoints k G)
    (C : SimilitudeRegularCentralizerFields D K P g)
    (a : SimilitudeNormCohomologyMaps k K P M n l) where
  obstruction : SimilitudeTwistedAdelicClasses D g → a.upperCocentre.ker
  upstairsLifts : ∀ (y : Y) (hy : upperFibre[g, y]),
    Nonempty (SimilitudeRationalLifts Γσ θ y ≃
      Fin (if obstruction (Quotient.mk _ ⟨y, hy⟩) = 1 then Nat.card a.localization.ker else 0))
  downstairsLifts : ∀ x : X, baseFibre[g, x] →
    Nonempty (SimilitudeRationalLifts Γ₁ (MonoidHom.id X) x ≃ Fin (Nat.card a.localization.ker))
  relativeObstruction : ∀ (y z : Y) (hy : upperFibre[g, y]) (hz : upperFibre[g, z]) (u : Ideles K),
    SimilitudeSameAwayFromStabilizer D y z → IsSimilitudeIdeleAt k K D.v₁ u →
    IsSimilitudeStabilizerInvariant D K P C y z
      (QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K D.v₁ u)) →
    (obstruction (Quotient.mk _ ⟨z, hz⟩)).val =
      similitudeObstructionOfIdele k K P u * (obstruction (Quotient.mk _ ⟨y, hy⟩)).val
  stabilizerVariation : 2 ∣ n → 2 ∣ l →
    ∀ b : a.upperCocentre.ker,
    ∃ e : SimilitudeTwistedAdelicClasses D g ≃ SimilitudeTwistedAdelicClasses D g,
      (∀ c, obstruction (e c) = b * obstruction c) ∧
      ∀ (y : Y) (hy : upperFibre[g, y]),
        ∃ (z : Y) (hz : upperFibre[g, z]) (u : Ideles K),
          e (Quotient.mk _ ⟨y, hy⟩) = Quotient.mk _ ⟨z, hz⟩ ∧
          SimilitudeSameAwayFromStabilizer D y z ∧ IsSimilitudeIdeleAt k K D.v₁ u ∧
          IsSimilitudeStabilizerInvariant D K P C y z
            (QuotientGroup.mk (similitudeFiniteIdeleCoordinate k K D.v₁ u)) ∧
          similitudeObstructionOfIdele k K P u = b.val

/-- Field and obstruction data for computing the number of rational lifts. -/
def SimilitudeNormFibreCohomology (g : RationalGroupPoints k G) (m : ℕ) : Prop :=
  ∃ (K P : Type) (fK : Field K) (fP : Field P)
      (_ : @NumberField K fK) (_ : @NumberField P fP)
      (_ : Algebra k K) (_ : Algebra K P) (_ : Algebra M P) (_ : Algebra k P)
      (_ : IsScalarTower k K P) (_ : IsScalarTower k M P)
      (_ : IsQuadraticExtension K P) (_ : FiniteDimensional k K) (_ : FiniteDimensional K P)
      (C : SimilitudeRegularCentralizerFields D K P g)
      (a : SimilitudeNormCohomologyMaps k K P M n l),
    m = Nat.card a.localization.ker ∧ Nonempty (SimilitudeFibreObstruction D K P g C a)

/-- The regular stable class has the indicated torus, and the rational
lifts of every adelic class are counted by the localization kernel and
the cocentre obstruction. -/
def SimilitudeAdelicNormFibreCount : Prop :=
  SimilitudeRationalNormDescent D ∧
  ∀ g : RationalGroupPoints k G,
    IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
    ∃ m : ℕ, SimilitudeNormFibreCohomology D g m

local notation "θ₁" => ContinuousMulEquiv.refl X
local notation "θσ" => normOneAut k τ

/-- The transport of the adelic centralizer Haar measure and its rational
subgroup on an ordinary or twisted rational class. -/
def SimilitudeTraceCentralizerTransport
    (g : RationalGroupPoints k G) (μT : Measure (twistedCentralizer θ₁ (rationalNormOne k G g)))
    {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {ΓZ : Subgroup Z} {θZ : Z →* Z}
    {z : Z} {μZ : Measure Z} (m : TwistedGeometricMeasures ΓZ θZ z μZ) : Prop :=
  ∃ e : twistedCentralizer θ₁ (rationalNormOne k G g) ≃ₜ* twistedCentralizer θZ z,
    Measure.map e μT = m.centralizer ∧
    ∀ x, x.val ∈ Γ₁ ↔ (e x).val ∈ ΓZ

/-- Rational trace terms over a regular stable parameter, with the Haar
choices for the unrestricted adelic stable sum on the same fibre. -/
def SimilitudeWeightedGeometricFibre
    (g : RationalGroupPoints k G) (μT : Measure (twistedCentralizer θ₁ (rationalNormOne k G g)))
    (V : ℝ≥0∞) (weight : ℂ)
    {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {ΓZ : Subgroup Z} {θZ : Z →* Z}
    {μZ : Measure Z} {f : Z → ℂ} {p : Z → Prop}
    (r : ContributingTwistedClasses ΓZ θZ f)
    (m : ∀ i, TwistedGeometricMeasures ΓZ θZ (r.representative i : Z) μZ)
    (a : SimilitudeStableOrbitalSum θZ μZ f p) : Prop :=
  (∀ z, p z →
    ∃ e : twistedCentralizer θ₁ (rationalNormOne k G g) ≃ₜ* twistedCentralizer θZ z,
      Measure.map e μT = a.measures.centralizer z) ∧
  (∀ i, p (r.representative i : Z) →
    SimilitudeTraceCentralizerTransport D g μT (m i) ∧
    (m i).centralizer = a.measures.centralizer (r.representative i : Z) ∧
    (m i).orbital = a.measures.quotient (r.representative i : Z) ∧
    (m i).rational Set.univ = V) ∧
  (∑ i, if p (r.representative i : Z) then (m i).term f else 0) = weight * a.value

private def similitudeRealCentralAverage
    (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ J)
    (u : InfiniteAdelicGroupPoints k J → ℂ) (x : InfiniteAdelicGroupPoints k J) : ℂ :=
  ∫ a, u (infinite k J (positivePointMap k J (Gm (Spec (CommRingCat.of k))) i a) * x)
    ∂similitudeDiagonalHaar k

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

/-- The common outside factor is the averaged real orbital integral times the
finite stable sums away from the prescribed place. The upper real average
includes the Jacobian of the l-th power on the diagonal positive group. -/
def SimilitudePrescribedOrbitalFactorization
    {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {awayFromPrescribed : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ awayFromPrescribed)
    (g : RationalGroupPoints k G) (y : Y) (ordinary twisted : ℂ) : Prop :=
  let baseReal := infinite k G (rational k G g)
  let upperReal := infinite k H (y : AdelicGroupPoints k H)
  let realAlgebra := CommAlgCat.of k (InfiniteAdeleRing k)
  let realTwist : InfiniteAdelicGroupPoints k H →* InfiniteAdelicGroupPoints k H :=
    GroupScheme.affinePointsTarget H (τ).asIso.hom realAlgebra
  let realDiagonal := GroupScheme.affinePointsTarget G j realAlgebra
  let gAt := fun v : Langlands.Global.FinitePlace k => atPlace k G (.inr v) (rational k G g)
  let twistAt := fun v : Langlands.Global.FinitePlace k =>
    GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))
  ∃ (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) U.infiniteMeasure)
    (m' : SimilitudeLocalOrbitalMeasures realTwist W.infiniteMeasure)
    (c : InfiniteAdelicGroupPoints k H)
    (e : twistedCentralizer (MonoidHom.id _) baseReal ≃ₜ* twistedCentralizer realTwist upperReal)
    (R : Finset (Langlands.Global.FinitePlace k))
    (t' : SimilitudeGlobalFiniteMatch D f φ awayFromPrescribed)
    (a : ∀ v, SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate (gAt v)))
    (b : ∀ v, SimilitudeFibreRepresentatives (twistAt v)
      (IsSimilitudeStableNorm j τ l (gAt v))),
    let baseAverage := m.value (similitudeRealCentralAverage G iG f.arch) baseReal
    let upperAverage := m'.value (similitudeRealCentralAverage H iH φ.arch) upperReal
    let baseSum := fun v => ∑ i, (t'.baseMeasures v).value (f.atFinite v) ((a v).point i)
    let twistedSum := fun v => ∑ i, (t'.twistedMeasures v).value (φ.atFinite v) ((b v).point i)
    let outside := baseAverage * ∏ v ∈ R.erase D.v₀, baseSum v
    c⁻¹ * realDiagonal baseReal * c = similitudeOrderedNorm realTwist l upperReal ∧
    (∀ z : twistedCentralizer (MonoidHom.id _) baseReal, c⁻¹ * realDiagonal z.val * c = (e z).val) ∧
    Measure.map e (m.centralizer baseReal) = m'.centralizer upperReal ∧
    upperAverage = baseAverage / l ∧
    S ⊆ R ∧
    (∀ v ∈ R, t'.baseMeasures v = t.baseMeasures v ∧ t'.twistedMeasures v = t.twistedMeasures v) ∧
    (∀ v ≠ D.v₀, baseSum v = twistedSum v) ∧
    (∀ v ∉ R, baseSum v = 1 ∧ twistedSum v = 1) ∧
    ordinary = outside * baseSum D.v₀ ∧ twisted = (outside / l) * twistedSum D.v₀ ∧
    (outside ≠ 0 ↔ baseAverage ≠ 0 ∧ ∀ v ∈ R.erase D.v₀, baseSum v ≠ 0)

/-- The ordinary and twisted geometric weights after grouping the rational
classes by their common stable parameter. The local sign variation removes
the nontrivial obstruction contribution on the twisted side. -/
def SimilitudeStableBaseChangeGeometricComparison : Prop :=
  ∀ (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH)
    (S : Finset (Langlands.Global.FinitePlace k))
    (U : SimilitudeTensorLevel k G S) (W : SimilitudeTensorLevel k H S)
    (f : SimilitudeTensorTest k G U) (φ : SimilitudeTensorTest k H W) (awayFromPrescribed : Bool)
    (t : SimilitudeGlobalFiniteMatch D f φ awayFromPrescribed)
    (c : SimilitudeGlobalArchimedeanCharts D),
    SimilitudeDiagonalHaarComparison D d d' →
    SimilitudeArchimedeanMatch D c f φ →
    let fOne := similitudeCentralAverage k G iG d f.global
    let φOne := similitudeCentralAverage k H iH d' φ.global
    ∀ (r : SimilitudeTraceRepresentatives k G θ₁ fOne (IsSimilitudeOrdinaryTraceRepresentative D))
      (r' : SimilitudeTraceRepresentatives k H θσ φOne (IsSimilitudeTwistedTraceRepresentative D)),
    ∃ (m₁ : ∀ i, TwistedGeometricMeasures Γ₁ θ₁ (r.representative i : X) Measure.haar)
      (mσ : ∀ i, TwistedGeometricMeasures Γσ θσ (r'.representative i : Y) Measure.haar),
    ∀ g : RationalGroupPoints k G,
      IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g) →
      ∃ (m : ℕ)
        (ref : TwistedGeometricMeasures Γ₁ θ₁ (rationalNormOne k G g) Measure.haar)
        (a : SimilitudeStableOrbitalSum (θ₁).toMonoidHom Measure.haar fOne (fun x => baseFibre[g, x]))
        (b : SimilitudeStableOrbitalSum (θσ).toMonoidHom Measure.haar φOne (fun y => upperFibre[g, y])),
      let V := ref.rational Set.univ
      SimilitudeNormFibreCohomology D g m ∧ 0 < V ∧ V ≠ ⊤ ∧
      SimilitudeWeightedGeometricFibre D g ref.centralizer V ((m : ℂ) * V.toReal)
        r.toContributingTwistedClasses m₁ a ∧
      SimilitudeWeightedGeometricFibre D g ref.centralizer V
        ((m : ℂ) * V.toReal / (Nat.gcd (Nat.gcd 2 n) l : ℂ))
        r'.toContributingTwistedClasses mσ b ∧
      (∀ y : Y, upperFibre[g, y] → SimilitudePrescribedOrbitalFactorization D t g y a.value b.value) ∧
      (awayFromPrescribed = false → (¬ ∃ y : Y, upperFibre[g, y]) → a.value = 0 ∧ b.value = 0)

end Fibres

end Langlands.BaseChange.Unitary
