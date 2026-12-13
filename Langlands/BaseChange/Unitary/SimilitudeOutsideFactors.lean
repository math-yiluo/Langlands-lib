import Langlands.BaseChange.Unitary.SimilitudeIsolatedTraceFibre

/-! # Cancellation of the outside orbital factors -/

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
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
local notation "θ₁" => ContinuousMulEquiv.refl X

open private similitudeRealCentralAverage from Langlands.BaseChange.Unitary.SimilitudeRationalClasses

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

local notation "gAt[" v ", " g "]" => atPlace k G (.inr v) (rational k G g)
local notation "twistAt[" v "]" =>
  GroupScheme.affinePointsTarget H (τ).asIso.hom (placeCompletion k (.inr v))

variable {S : Finset (Langlands.Global.FinitePlace k)}

/-- The ordinary finite stable factor at a rational parameter for a specified
set of local representatives and quotient measures. -/
def similitudeFiniteStableFactor {U : SimilitudeTensorLevel k G S}
    (f : SimilitudeTensorTest k G U) (g : RationalGroupPoints k G)
    (v : Langlands.Global.FinitePlace k)
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) (U.localMeasure v))
    (r : SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate gAt[v, g])) : ℂ :=
  ∑ i, m.value (f.atFinite v) (r.point i)

private theorem cancel_outside {a b c u w : ℂ} (hl : (l : ℂ) ≠ 0) (hc : c ≠ 0)
    (h : b = a / l) (ha : a = c * u) (hb : b = (c / l) * w) : u = w := by
  apply mul_left_cancel₀ (div_ne_zero hc hl)
  rw [div_mul_eq_mul_div₀, ← ha, ← h, hb]

/-- An isolated trace identity gives equality of the two prescribed sums if
the average at infinity and each ordinary factor away from the prescribed
place are nonzero. The measures at retained places are those of the given tests. -/
theorem exists_prescribed_sums_eq_of_factorization
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {away : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ away) (g : RationalGroupPoints k G) (y : Y)
    {a b : ℂ} (h : b = a / l) (hfac : SimilitudePrescribedOrbitalFactorization D t g y a b)
    (hReal : ∀ m : SimilitudeLocalOrbitalMeasures (MonoidHom.id _) U.infiniteMeasure,
      m.value (similitudeRealCentralAverage G iG f.arch) (infinite k G (rational k G g)) ≠ 0)
    (hFin : ∀ v, v ≠ D.v₀ → ∀ r, similitudeFiniteStableFactor D f g v (t.baseMeasures v) r ≠ 0) :
    ∃ (r : SimilitudeFibreRepresentatives (MonoidHom.id _) (SimilitudeStablyConjugate gAt[D.v₀, g]))
      (r' : SimilitudeFibreRepresentatives twistAt[D.v₀] (IsSimilitudeStableNorm j τ l gAt[D.v₀, g])),
      (∑ i, (t.baseMeasures D.v₀).value (f.atFinite D.v₀) (r.point i)) =
        ∑ i, (t.twistedMeasures D.v₀).value (φ.atFinite D.v₀) (r'.point i) := by
  classical
  obtain ⟨m, _, _, _, T, t', r, r', _, _, _, _, hS, hm, _, _, ha, hb, hc⟩ := hfac
  have hne := hc.mpr ⟨hReal m, fun v hv => by
    obtain ⟨hv₀, hvT⟩ := Finset.mem_erase.mp hv
    have hnv := hFin v hv₀ (r v)
    rw [← (hm v hvT).1] at hnv
    exact hnv⟩
  refine ⟨r D.v₀, r' D.v₀, ?_⟩
  have he := hm D.v₀ (hS t.retained.1)
  rw [← he.1, ← he.2]
  exact cancel_outside (Nat.cast_ne_zero.mpr D.cyclic.pos.ne') hne h ha hb

end

end Langlands.BaseChange.Unitary
