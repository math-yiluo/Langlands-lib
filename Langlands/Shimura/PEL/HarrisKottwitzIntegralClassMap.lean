import Langlands.Shimura.PEL.HarrisKottwitzIntegralGeometricClass
import Langlands.Shimura.PEL.HarrisKottwitzProductOrbitMaps
import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedIso
import Langlands.AbelianScheme.Tate.WeilPrimeLocalizedIso

/-!
# The rational comparison on isomorphism classes
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S]
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)
    (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (hb : b = s ≫ primeLocalGenericMap K p)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "reflexStructure" => D.harrisTaylorReflexStructure C sCM
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "hu" => cmBaseTorsionUnit s
local notation "Reps" => WithAwayLevel (Dat := Dat) (P := P) (s := b) hAway compatibility U
local notation "Classes" => WithAwayLevel.Classes (Dat := Dat) (P := P) (s := b)
  (hAway := hAway) (compatibility := compatibility) U
local notation "family" => CompatibleGeometricFamily D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale hu additivity lev
local notation "rationalClass[" x "," u "," a "]" =>
  integralProductClassAt Kp s (x : Reps).tuple u hAway compatibility (x : Reps).level additivity hb a
local notation "rationalFamily[" x "," u "]" =>
  integralProductFamily Kp s (x : Reps).tuple u hAway compatibility (x : Reps).level additivity hb

include hb in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
/-- A prime-local isomorphism respecting the away level gives the same
rational class for any actual polarization numerators. -/
theorem integralProductClassAt_eq_of_iso {x y : Reps} (u : PolarizationNumerator x.tuple)
    (v : PolarizationNumerator y.tuple) (e : WithAwayLevel.Iso x y) (a : HarrisGeometricPoint S) :
    rationalClass[x,u,a] = rationalClass[y,v,a] := by
  let τ := e.tupleIso
  let := auxiliaryStarRing D C
  let ox := x.tuple.toGenericPolarizedAction s (inferInstance : Nonempty S) u
  let oy := y.tuple.toGenericPolarizedAction s (inferInstance : Nonempty S) v
  let rx := integralProductRepresentativeAt Kp s x.tuple u hAway compatibility x.level a
  let ry := integralProductRepresentativeAt Kp s y.tuple v hAway compatibility y.level a
  have hx := integralProductRepresentativeAt_condition Kp s x.tuple u hAway compatibility x.level hb a
  have hy := integralProductRepresentativeAt_condition Kp s y.tuple v hAway compatibility y.level hb a
  let q := τ.rationalNumeratorScalar u v
  let e₀ := τ.toRationalActionIso
  have hq := τ.toGenericPolarizedAction_multiple u v s (inferInstance : Nonempty S) additivity
  apply (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    reflexStructure compatibility h a.hom a.finiteFibers torsionFiniteEtale hu additivity L sCM
    rx ry hx hy (x.tuple.toGenericPolarizedAction_numerical s u hb)
    (y.tuple.toGenericPolarizedAction_numerical s v hb)).mpr
  refine ⟨q, e₀, hq, ?_⟩
  apply productInvariantOrbitLocalData_injective Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu oy U
  have hmap := productInvariantOrbitLocalData_levelIso Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu additivity ox oy U q e₀ hq rx.2
  have hdx := integralProductOrbit_localData Kp s x.tuple u hAway compatibility x.level a
  have hdy := integralProductOrbit_localData Kp s y.tuple v hAway compatibility y.level a
  let T := Over.mk a.hom
  let bx := x.tuple.abelian
  let by' := y.tuple.abelian
  let Λx := GroupScheme.Tate.PrimeAdic.integralImage bx.toGrp T p
  let Λy := GroupScheme.Tate.PrimeAdic.integralImage by'.toGrp T p
  let r : Tate.PrimeAdic.Rational bx T p ≃ₗ[ℚ_[p]] Tate.PrimeAdic.Rational by' T p :=
    Tate.PrimeAdic.rationalIso T p (RationalAlgebraAction.underlyingIso e₀)
  have hi : IsPrimeToPQuasiIsogeny p τ.iso.hom := inferInstance
  have hm (z : Tate.PrimeAdic.Rational bx T p) : r z ∈ Λy ↔ z ∈ Λx :=
    Tate.PrimeAdic.rationalHomMap_mem_integralImage_iff p T hi z
  have hp : r '' (Λx : Set _) = (Λy : Set _) := by
    ext z
    obtain ⟨z, rfl⟩ := r.surjective z
    exact ⟨fun ⟨w, hw, he⟩ => (hm z).mpr (r.injective he ▸ hw),
      fun hz => ⟨z, (hm z).mp hz, rfl⟩⟩
  let move (d : Set (Tate.PrimeAdic.Rational bx T p) × TameOrbit U (x.tuple.AwayTate a)) :=
    (r '' d.1, TameOrbit.postcomp (τ.awayMap a) d.2)
  exact hmap.trans ((congrArg move hdx).trans ((Prod.ext hp (e.orbit_eq a)).trans hdy.symm))

include hb in
/-- The unpointed comparison is independent of the integral representative
and of the actual polarization numerator. -/
theorem integralProductFamily_eq_of_iso {x y : Reps} (u : PolarizationNumerator x.tuple)
    (v : PolarizationNumerator y.tuple) (e : WithAwayLevel.Iso x y) :
    rationalFamily[x,u] = rationalFamily[y,v] :=
  Subtype.ext (funext fun a =>
    integralProductClassAt_eq_of_iso Kp s hAway compatibility U additivity hb u v e a)

include hb in
/-- The forward comparison on connected generic isomorphism classes. -/
def integralGenericClassMap : Classes → family :=
  Quotient.lift (fun x : Reps => rationalFamily[x,x.tuple.polarizationNumerator])
    (fun x y ⟨e⟩ => integralProductFamily_eq_of_iso Kp s hAway compatibility U additivity hb
      x.tuple.polarizationNumerator y.tuple.polarizationNumerator e)

include hb in
/-- The comparison of an integral representative may use any of its
actual polarization numerators. -/
theorem integralGenericClassMap_mk (x : Reps) (u : PolarizationNumerator x.tuple) :
    integralGenericClassMap Kp s hAway compatibility U additivity hb (Quotient.mk _ x) =
      rationalFamily[x,u] :=
  integralProductFamily_eq_of_iso Kp s hAway compatibility U additivity hb
    x.tuple.polarizationNumerator u (WithAwayLevel.Iso.refl x)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
