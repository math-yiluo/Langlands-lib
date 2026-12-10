import Langlands.Global.PrimeToFiniteAdeleCoordinates
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCentralizerTransport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricNormalization
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent

/-! # Compatibility of prime-to-place centralizer transports -/

noncomputable section

open NumberField
open Langlands.BaseChange Langlands.CentralSimple Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : ℕ} [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x
local notation "Gaway" => (σ).PrimeToPoints p
local notation "C" x:max => twistedCentralizer (MonoidHom.id Gaway) x
local notation "away" x:max => (localSplit p σ ((σ).finiteAdelicDiagonal x)).2
local notation "Fv" v:max => FiniteCompletion ℚ (v : PrimeToFinitePlace p).1
local notation "Lv" v:max => AlgebraicClosure (Fv v)

local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (AlgebraicClosure (FiniteCompletion ℚ v)) :=
  AlgebraicClosure.instAlgebra (FiniteCompletion ℚ v)

private def geometricEvaluation (v : PrimeToFinitePlace p) : PrimeToFiniteAdeles p →ₐ[ℚ] Lv v :=
  (IsScalarTower.toAlgHom ℚ (Fv v) (Lv v)).comp (DefiniteForms.primeToEvaluation p v)

local notation "geom[" s ", " v "]" => (s).pointsMap (geometricEvaluation v)

omit [Fact p.Prime] in
private theorem primeToPoint_ext {x y : Gaway} (h : ∀ v, geom[σ, v] x = geom[σ, v] y) : x = y := by
  have hlocal (v : PrimeToFinitePlace p) :
      DefiniteForms.primeToLocalMap σ p v x = DefiniteForms.primeToLocalMap σ p v y := by
    apply pointsMap_injective σ (f := IsScalarTower.toAlgHom ℚ (Fv v) (Lv v))
      (algebraMap (Fv v) (Lv v)).injective
    simpa only [DefiniteForms.primeToLocalMap, pointsMap_apply_apply, geometricEvaluation] using h v
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply PrimeToFiniteAdeleCoordinates.ext_evalTensor p (Module.finBasis ℚ A)
    intro v
    simp only [PrimeToFiniteAdeleCoordinates.evalTensor, ← changeCoefficients_eq_rTensor]
    exact congrArg (fun z : (σ).Points (Fv v) => (z.val.1 : Fv v ⊗[ℚ] A)) (hlocal v)
  · apply Units.ext
    apply RestrictedProduct.ext
    intro v
    exact congrArg (fun z : (σ).Points (Fv v) => (z.val.2 : Fv v)) (hlocal v)

section Naturality

variable {S R : Type} [CommRing S] [Algebra ℚ S] [TopologicalSpace S]
  [CommRing R] [Algebra ℚ R] [TopologicalSpace R]

omit [Module.Finite ℚ A] [Fact p.Prime] in
private theorem centralizerPoint_map (f : S →ₐ[ℚ] R) (γ : (σ).similitudes)
    (x : (τ γ).Points S) :
    (σ).pointsMap f ((σ).similitudeCentralizerPointsContinuousEquiv γ S x).val =
      ((σ).similitudeCentralizerPointsContinuousEquiv γ R ((τ γ).pointsMap f x)).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients f ((σ).similitudeCentralizerInclusion γ S (x.val.1 : S ⊗[ℚ] _)) =
      (σ).similitudeCentralizerInclusion γ R (changeCoefficients f (x.val.1 : S ⊗[ℚ] _))
    generalize (x.val.1 : S ⊗[ℚ] (σ).similitudeCentralizerAlgebra γ) = z
    induction z using TensorProduct.inductionOn with
    | tmul s b => rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · rfl

omit [Module.Finite ℚ A] [Fact p.Prime] in
private theorem transportPoint_map (f : S →ₐ[ℚ] R) {γ η : (σ).similitudes}
    (e : RegularCentralizerTransport D γ η) (x : (τ γ).Points S) :
    (τ η).pointsMap f (e.pointsContinuousEquiv S x) =
      e.pointsContinuousEquiv R ((τ γ).pointsMap f x) := by
  let c := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients f
        (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) c (x.val.1 : S ⊗[ℚ] _)) =
      Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) c
        (changeCoefficients f (x.val.1 : S ⊗[ℚ] _))
    generalize (x.val.1 : S ⊗[ℚ] (σ).similitudeCentralizerAlgebra γ) = z
    induction z using TensorProduct.inductionOn with
    | tmul s b => rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · rfl

end Naturality

private theorem geom_away_diagonal (v : PrimeToFinitePlace p) (γ : (σ).similitudes) :
    geom[σ, v] (away γ) = (σ).diagonalPoints (Lv v) γ := by
  rw [localSplit_apply, congrArg Prod.snd
    ((σ).finiteAdelicPointsSplit_diagonal p (Fact.out : p.Prime).ne_zero γ),
    pointsMap_diagonalPoints]

set_option maxHeartbeats 1600000 in
variable (D p) in
/-- The count and geometric away transports from a common regular reference
agree after ordinary conjugation of the two away entries. -/
abbrev RegularAwayCentralizerTransportStatement : Prop :=
  D.IsDivision → ∀ {γ η ζ : (σ).similitudes}, IsRegularRational D γ →
    ∀ (e₀ : RegularCentralizerTransport D γ η) (e₁ : RegularCentralizerTransport D γ ζ)
      (x : Gaway) (f : (τ η).PrimeToPoints p ≃ₜ* C x),
    (∀ v : PrimeToFinitePlace p, ∃ a : (σ).Points (Lv v),
      a * (σ).diagonalPoints (Lv v) η * a⁻¹ = geom[σ, v] x ∧
      ∀ z : (τ η).PrimeToPoints p,
        geom[σ, v] (f z).val = a * ((σ).similitudeCentralizerPointsEquiv η (Lv v)
          (geom[τ η, v] z)).val * a⁻¹) →
    ∀ (k : Gaway), k * x * k⁻¹ = away ζ → ∀ z : (τ γ).PrimeToPoints p,
      (centralizerAwayContinuousEquiv p ζ (e₁.pointsContinuousEquiv (PrimeToFiniteAdeles p) z)).val =
        k * (f (e₀.pointsContinuousEquiv (PrimeToFiniteAdeles p) z)).val * k⁻¹

set_option maxHeartbeats 1600000 in
theorem regularAwayCentralizerTransport : RegularAwayCentralizerTransportStatement D p := by
  intro hD γ η ζ hγ e₀ e₁ x f hf k hk z
  apply primeToPoint_ext
  intro v
  obtain ⟨a, ha, hf⟩ := hf v
  let R := Lv v
  let : TopologicalSpace R := ⊥
  let q := geom[σ, v]
  let u : (σ).Points R →* (R ⊗[ℚ] A)ˣ := ((σ).baseChange R).underlyingUnit
  let d := extendUnit (F := ℚ) R e₀.conjugator
  let c := u (q k) * u a
  have hd : extendUnit R ((σ).underlyingUnit η) =
      d * extendUnit R ((σ).underlyingUnit γ) * d⁻¹ := by
    simpa only [d, extendUnit, _root_.map_mul, map_inv] using
      congrArg (extendUnit (F := ℚ) R) e₀.conjugates
  have hc : extendUnit R ((σ).underlyingUnit ζ) =
      c * extendUnit R ((σ).underlyingUnit η) * c⁻¹ := by
    have hk' := congrArg q hk
    change q (k * x * k⁻¹) = q (away ζ) at hk'
    rw [_root_.map_mul, _root_.map_mul, map_inv, ← ha,
      show q (away ζ) = _ from geom_away_diagonal v ζ] at hk'
    change u ((σ).diagonalPoints R ζ) = c * u ((σ).diagonalPoints R η) * c⁻¹
    rw [← hk']
    simp only [c, u.map_mul, map_inv u, mul_inv_rev, mul_assoc]
    rfl
  have hcd : extendUnit R ((σ).underlyingUnit ζ) =
      (c * d) * extendUnit R ((σ).underlyingUnit γ) * (c * d)⁻¹ := by
    rw [hc, hd]
    simp only [mul_inv_rev, mul_assoc]
  let : IsSimpleRing A := D.simple
  apply ((σ).baseChange R).underlyingUnit_injective
    (Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap ℚ A).injective)
  change u (geom[σ, v] ((σ).similitudeCentralizerPointsContinuousEquiv ζ (PrimeToFiniteAdeles p)
    (e₁.pointsContinuousEquiv (PrimeToFiniteAdeles p) z)).val) = u (q (k * _ * k⁻¹))
  rw [q.map_mul, q.map_mul, map_inv q, hf, centralizerPoint_map, transportPoint_map,
    transportPoint_map]
  let zR := geom[τ γ, v] z
  let w := u ((σ).similitudeCentralizerPointsEquiv γ R zR).val
  have h₀ : u ((σ).similitudeCentralizerPointsEquiv η R (e₀.pointsContinuousEquiv R zR)).val =
      d * w * d⁻¹ := e₀.pointsContinuousEquiv_unit_eq_conj R hD hγ d hd zR
  have h₁ : u ((σ).similitudeCentralizerPointsEquiv ζ R (e₁.pointsContinuousEquiv R zR)).val =
      (c * d) * w * (c * d)⁻¹ := e₁.pointsContinuousEquiv_unit_eq_conj R hD hγ (c * d) hcd zR
  change u ((σ).similitudeCentralizerPointsEquiv ζ R
      (e₁.pointsContinuousEquiv R zR)).val =
    u (q k * (a * ((σ).similitudeCentralizerPointsEquiv η R
      (e₀.pointsContinuousEquiv R zR)).val * a⁻¹) * (q k)⁻¹)
  simp only [h₁, u.map_mul, map_inv u, h₀, c, mul_inv_rev, mul_assoc]

section Count

open MeasureTheory

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {T : TestDatum.{0, 0, 0, 0} c θ nfun j}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- The away isomorphism of a count triple agrees with the geometric
centralizer isomorphism after transport from the common rational reference. -/
theorem regularTriple_awayEquiv_eq_conj {γ ζ : (σ).similitudes}
    {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure Gaway}
    {μext : letI := T.extension.localData.topology
      Measure T.ExtensionPoints}
    (I : RegularTripleOrbitalData T t μaway μext) (hD : D.IsDivision)
    (hγ : IsRegularRational D γ) (e₀ : RegularCentralizerTransport D γ t.rational)
    (e₁ : RegularCentralizerTransport D γ ζ) (k : Gaway) (hk : k * t.away * k⁻¹ = away ζ)
    (z : (τ γ).PrimeToPoints p) :
    (centralizerAwayContinuousEquiv p ζ (e₁.pointsContinuousEquiv (PrimeToFiniteAdeles p) z)).val =
      k * (I.awayEquiv (e₀.pointsContinuousEquiv (PrimeToFiniteAdeles p) z)).val * k⁻¹ := by
  apply regularAwayCentralizerTransport hD hγ e₀ e₁ t.away I.awayEquiv _ k hk z
  intro v
  obtain ⟨g, hg, hpoints⟩ := I.awayEquiv_spec v
  refine ⟨g, ?_, ?_⟩
  · simpa only [DefiniteForms.primeToLocalMap, pointsMap_apply_apply, geometricEvaluation] using hg
  intro y
  let : TopologicalSpace (Lv v) := ⊥
  let i := IsScalarTower.toAlgHom ℚ (Fv v) (Lv v)
  let yv := DefiniteForms.primeToLocalMap (τ t.rational) p v y
  have hmap :
      (σ).pointsMap i ((σ).similitudeCentralizerPointsEquiv t.rational (Fv v) yv).val =
        ((σ).similitudeCentralizerPointsEquiv t.rational (Lv v) (geom[τ t.rational, v] y)).val := by
    change (σ).pointsMap i
        ((σ).similitudeCentralizerPointsContinuousEquiv t.rational (Fv v) yv).val =
      ((σ).similitudeCentralizerPointsContinuousEquiv t.rational (Lv v) (geom[τ t.rational, v] y)).val
    simpa only [i, yv, DefiniteForms.primeToLocalMap, pointsMap_apply_apply, geometricEvaluation]
      using centralizerPoint_map i t.rational yv
  have hy := hpoints y
  change _ = g * (σ).pointsMap i
    ((σ).similitudeCentralizerPointsEquiv t.rational (Fv v) yv).val * g⁻¹ at hy
  rw [hmap] at hy
  simpa only [DefiniteForms.primeToLocalMap, pointsMap_apply_apply, geometricEvaluation] using hy

end Count

end Langlands.Shimura.KottwitzGlobal
