import Langlands.Stabilization.Descent.PGL2Indices
import Langlands.Stabilization.Descent.PGL2Endoscopy
import Langlands.Stabilization.Descent.PGL2Levels
import Langlands.Stabilization.Descent.PGL2Tamagawa

/-! # The two coefficient definitions on the projective involution germ -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Filter Global GeometricCoefficients MeasureTheory
open scoped _root_.Topology Classical

universe u

namespace PGL2Involution

section Local
variable {k : Type} [NontriviallyNormedField k] (m : Measures k) (f : PGL2 k → ℝ)

/-- A local factor of the integral in VI.2.3(7). -/
def neutralRow : ℝ :=
  letI := borel (Q k)
  ∫ q : Q k, f (Matrix.ProjGenLinGroup.mk (q.out⁻¹ * M k * q.out)) ∂m.ν

/-- The same factor on the chart of strongly regular points in I.4.8. -/
def regularRow (t : k) : ℝ :=
  letI := borel (Q k)
  if ht : t ^ 2 + 1 ≠ 0 then
    rootD k t * ∫ q : Q k, f (Matrix.ProjGenLinGroup.mk (orbit k t ht q)) ∂m.ν
  else 0

end Local

def CompactImage {k : Type} [NontriviallyNormedField k] (f : PGL2 k → ℝ) : Prop :=
  ∃ C : Set (GL2 k), IsCompact C ∧ Function.support f ⊆ Matrix.ProjGenLinGroup.mk '' C

variable {S : Finset Primes}

/-- Factorizable tests in the projective coordinates. -/
structure Tensor (S : Finset Primes) where
  real : PGL2 ℝ → ℝ
  padic : ∀ p : ↥S, PGL2 (FieldAt p.val) → ℝ
  smooth : RealSmooth (real ∘ Matrix.ProjGenLinGroup.mk)
  lc : ∀ p : ↥S, IsLocallyConstant (padic p ∘ Matrix.ProjGenLinGroup.mk)
  compact : CompactImage real
  finiteCompact : ∀ p : ↥S, CompactImage (padic p)

variable {V : Finset (Place ℚ)} {U : System.{u} ℚ V} {P : U.Parameters} {i : U.Inner}
  {x : (P.data i.val).Param} (D : P.CentralizerData i x) (m : ProductMeasures S)

/-- The raw coefficient and test conventions of the two systems. The
matching of descended tests is supplied separately by `D.matching`. -/
structure Readout where
  tests : Tensor S → (U.input i.val).ordinary.Test
  param : D.group.stable.Index → Chart S
  tends : Tendsto param D.rows.near (𝓝 0)
  punctured : ∀ᶠ j in D.rows.near, (param j).1 ≠ 0 ∧ ∀ p, (param j).2 p ≠ 0
  one : D.group.stable.Index
  continuous : ∀ u, Tendsto (fun j => D.group.stable.eval j u) D.rows.near
    (𝓝 (D.group.stable.eval one u))
  torus : ∀ u, (D.params.data D.index.val).coeff
    ⟨D.group.globalOrbit D.identity, Set.mem_range_self D.identity⟩ u =
      (D.model.central.tau : ℂ) * D.group.stable.eval one (D.group.stable.classOf u)
  rational : ∀ f : Tensor S, (P.data i.val).coeff
    ⟨(U.input i.val).globalOrbit D.epsilon, Set.mem_range_self D.epsilon⟩
      ((U.input i.val).ordinary.classOf (tests f)) =
    (Nat.card (DescentRationalXi.Rational (A := U.input i.val) D.epsilon) : ℂ)⁻¹ *
      ((D.model.central.tau : ℂ) *
        ((neutralRow m.real f.real * ∏ p, neutralRow (m.padic p) (f.padic p) : ℝ) : ℂ))
  regular : ∀ f : Tensor S, ∀ᶠ j in D.rows.near,
    (U.input i.val).stable.eval (D.rows.insert j)
      ((U.input i.val).stable.classOf ((U.input i.val).ordinary.classOf (tests f))) =
    ((regularRow m.real f.real (param j).1 *
      ∏ p, regularRow (m.padic p) (f.padic p) ((param j).2 p) : ℝ) : ℂ)

/-- Standard dual, level and matrix coordinates at one parameter. -/
def Standard (R : (P.data i.val).Outside) (S : Finset Primes) : Prop :=
  AtPoint (A := U.input i.val) D.epsilon ∧
  SplitDual (U.input i.val).X ∧ Nonempty (U.input i.val).X.base.WeilModel ∧
  TorusDual D.group.X ∧
  @AmbientCharacters _ D.model.ambient.add D.model.ambient.ρ ∧
  @TorusCharacters _ D.model.central.add D.model.central.ρ ∧
  Covers V S ∧ (⟨2, Nat.prime_two⟩ : Primes) ∈ S ∧ StandardOutside R x

end PGL2Involution

open PGL2Involution

/-- Compare the recursive stable distribution with the auxiliary definition
and the inverse-order expression, using only the rational coefficient inputs. -/
def PGL2CoefficientsStatement : Prop :=
  PGL2InvolutionStatement → PGL2QuotientStatement → PGL2CentralizerStatement →
  PGL2IndicesStatement → PGL2EndoscopyStatement → PGL2LevelsStatement →
  PGL2TamagawaStatement → PGL2ProductStatement →
  ∀ (h : PGL2GermStatement) {V : Finset (Place ℚ)} {U : System.{u} ℚ V}
    (P : U.Parameters) (i : U.Inner) (x : (P.data i.val).Param) (D : P.CentralizerData i x)
    (R : (P.data i.val).Outside) {S : Finset Primes} (m : ProductMeasures S),
    Standard D R S → ∀ r : Readout D m,
    D.model.Elliptic ∧ R.GoodLevel x ∧
    IsEmpty (U.family i.val).J ∧ IsEmpty (D.system.family D.index.val).J ∧
    ¬ DescentNeutral.Test (A := U.input i.val) D.epsilon ∧
    P.SA i x = (P.data i.val).invariant x ∧
    ∃ f : Tensor S, f.real = (tests h.1.2 m.real).2.1 ∧
      (∀ p : ↥S, f.padic p = (tests (h.2 p.val.val).2 (m.padic p)).2.1) ∧
      let a := (U.input i.val).ordinary.classOf (r.tests f)
      let J : ℂ := orbital h m
      J ≠ 0 ∧ (P.data i.val).invariant x a = J ∧ P.SA i x a = J ∧
      D.group.stable.eval r.one (D.descent ((U.input i.val).stable.classOf a)) = J ∧
      D.stableUnipotent (D.descent ((U.input i.val).stable.classOf a)) = 2 * J ∧
      DescentXi.base D a = 2 * J ∧ D.auxiliary R a = 4 * J ∧
      P.SA i x ≠ D.auxiliary R ∧
      ∀ (R' : P.Places) (D' : P.Centralizers), R' i.val = R → D' i x = D →
        DescentReciprocal.components P D' i x = 2 ∧
        DescentReciprocal.value P R' D' i x a = J ∧
        ¬ DescentNeutral.OnSupport P R' D' ∧ ¬ P.VII32Statement R' D'

end Langlands.Stabilization.Descent
