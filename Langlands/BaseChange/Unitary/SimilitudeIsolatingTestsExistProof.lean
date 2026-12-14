import Langlands.BaseChange.Unitary.SimilitudeEtaleRegular
import Langlands.BaseChange.Unitary.SimilitudePolynomialExchange
import Langlands.BaseChange.Unitary.SimilitudeGeometricIntertwiner
import Langlands.BaseChange.Unitary.SimilitudeIntegralComparison

/-! # Matrix regularity and existence of isolating tests -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Shimura.FiniteUnitary Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open private base_algebra_entry from Langlands.BaseChange.Unitary.SimilitudeRealizedComparisonNaturality

section Geometric
variable {k M B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n : ℕ}

section Chart

variable {F : Type} [Field F] [Algebra k F] (s : SecondKindInvolution k M B)
  {d : ℕ} (b : Module.Basis (Fin d) k B)

local notation "G" => globalSimilitudeGroup b s.involution
local notation "χ" => affinePointsEquiv b s.involution (CommAlgCat.of k F)

/-- A torus centralizer implies separable characteristic polynomials after
every field specialization of the local matrix chart. -/
theorem similitude_separable_of_torus (x : (G).affinePoints (CommAlgCat.of k F))
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap k F)).obj G}
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G x) t)
    (q : (F ⊗[k] B) ≃ₐ[F] Matrix (Fin n) (Fin n) (F ⊗[k] M))
    {J : Type} [Field J] (a : (F ⊗[k] M) →+* J) :
    ((q (((χ) x).val.1 : F ⊗[k] B)).map a).charpoly.Separable := by
  have : Algebra.Etale k M :=
    ⟨Algebra.FormallyEtale.of_isSeparable k M, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  apply similitude_separable_of_etale_chart q _ _ a
  intro K _ _ _ y hy hy2
  let : Algebra k K := Algebra.compHom K (algebraMap k F)
  have : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let inc := (Algebra.ofId F K).restrictScalars k
  let e := (Algebra.TensorProduct.rid F K K).restrictScalars k
  let r := similitudeAmbientExtension B e
  have he (z : F) : e ((1 : K) ⊗ₜ[F] z) = inc z := by simp [e, inc, Algebra.smul_def]
  have hc := hy.map r
  rw [show r ((1 : K) ⊗ₜ[F] (((χ) x).val.1 : F ⊗[k] B)) = _ from
    similitudeAmbientExtension_one_tmul e inc he _] at hc
  apply r.injective
  rw [map_zero]
  exact similitude_no_square_zero_of_exchange b s.involution x
    (similitudePolynomialRigidity_of_torus ht)
    (geometricSimilitudeExchange s ((Algebra.ofId K (Polynomial K)).restrictScalars k))
    _ hc (by rw [← map_mul, hy2, map_zero])

end Chart
end Geometric

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

section Integral
variable [NeZero n]

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  SimilitudeIntegralDatum.completionCharZero SimilitudeIntegralDatum.integralPrime

variable {D} {v : Langlands.Global.FinitePlace k} {d : ℕ} {a : Module.Basis (Fin d) k L}
    (U : SimilitudeIntegralComparison D v a)
local notation "F" => FiniteCompletion k v
local notation "χ" => affinePointsEquiv D.basis D.involution.involution (CommAlgCat.of k (F))
local notation "iG" => scalarTorus D.basis D.involution.involution
local notation "R" => U.comparison.localEquiv

/-- Regularity of an ordinary local point passes to its unramified matrix model. -/
theorem SimilitudeIntegralComparison.regular (x : U.model.base.G)
    (hx : IsSimilitudeRegularAt iG v false ((R).base x)) :
    U.model.base.IsRegularSemisimple x := by
  obtain ⟨_, T, t, ht, _⟩ := hx
  intro w
  let β := U.charts.β
  let p := (Pi.evalRingHom U.model.base.unitary.B w).comp β.symm.toRingHom
  have hm : (U.datum.q (((χ) ((R).base x)).val.1 : F ⊗[k] B)).map p =
      (U.model.base.matrixUnit x).val w := by
    ext i j
    have he : U.datum.q (((χ) ((R).base x)).val.1 : F ⊗[k] B) i j =
        β (U.model.base.linearMatrix x i j) :=
      base_algebra_entry U.datum.prescribed U.datum.q U.model U.charts.α U.charts.β
        U.charts.continuous U.charts.continuous_symm U.charts.scalar U.charts.conjugation
        U.datum.adj x i j
    change β.symm (U.datum.q (((χ) ((R).base x)).val.1 : F ⊗[k] B) i j) w = _
    rw [he, RingEquiv.symm_apply_apply]
    rfl
  rw [← hm]
  exact similitude_separable_of_torus D.involution D.basis ((R).base x) ht U.datum.q p

end Integral

/-- At almost all places the two integral indicators give matching regular sums. -/
theorem nonempty_similitudeCofiniteUnits [NeZero n] : Nonempty (SimilitudeCofiniteUnits D) :=
  SimilitudeIntegralComparison.cofiniteUnits_of_regular D (Module.finBasis k L)
    (fun _ U => U.regular)

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

/-- Isolating tests for a prescribed regular norm pair. -/
theorem similitudeIsolatingTestsExist [IsTotallyReal L] (C : SimilitudeRealizationCharts D E) :
    SimilitudeIsolatingTestsExist D E C := by
  obtain ⟨U⟩ := nonempty_similitudeCofiniteUnits D
  exact similitudeIsolatingTestsExist_of_cofiniteUnits D E C U


end Langlands.BaseChange.Unitary
