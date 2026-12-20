import Langlands.Endoscopy.Weighted.StandardLocal
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Weighted.PairedStableNormalization
import Langlands.Endoscopy.Weighted.PairedRegularIdentity
import Langlands.Endoscopy.Weighted.StableMeasureProof
import Langlands.Ngo.Nonstandard.PadicComparison
import Langlands.Ngo.Nonstandard.DenominatorProof

/-! # The nonstandard weighted fundamental lemma for Lie algebras -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection
open Langlands.Ngo.Nonstandard
open scoped TensorProduct NNReal

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

section Parameters

variable {A B : BasedDatum} {ψ : Isogeny A B} {K : Type*} [Field K]

/-- The graph of the rational pullback on integral characters determines
the Lie comparison, including for tori in characteristic two. -/
def PairedPoint (ψ : Isogeny A B) (X : ToralPoint A K) (Y : ToralPoint B K) : Prop :=
  ∀ x y, ψ.pull (ratMap B.X x) = ratMap A.X y → Y x = X y

theorem PairedPoint.transport (h : ToralUnits ψ K) (X : ToralPoint A K) :
    PairedPoint ψ X (toralTransport ψ K h X) :=
  fun _ _ hxy => toralTransport_eval h X hxy

theorem PairedPoint.existsUnique (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : ψ.LatticeCompatible p) (X : ToralPoint A K) : ∃! Y, PairedPoint ψ X Y := by
  have hp := (padicComparison ψ p).mpr h
  have hu (n : ℕ) (hn : ¬p ∣ n) : IsUnit (n : K) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff K p]
    exact hn
  obtain ⟨d, hd, -⟩ := characterComparison ψ K (hu _ hp.2.1) (hu _ hp.2.2)
  let Y : ToralPoint B K := (LinearMap.liftBaseChangeEquiv K).symm
    ((X.liftBaseChange K).comp d.toLinearMap)
  have hY : PairedPoint ψ X Y := by
    intro x y hxy
    change X.liftBaseChange K (d (1 ⊗ₜ[ℤ] x)) = _
    rw [hd x y hxy, LinearMap.liftBaseChange_one_tmul]
  refine ⟨Y, hY, fun Z hZ => ?_⟩
  obtain ⟨n, f, _, hn, hf, -⟩ := denominator ψ p hp
  ext x
  have hx : ψ.pull (ratMap B.X (n • x)) = ratMap A.X (f x) := by
    rw [map_nsmul, map_nsmul, hf]
  have he := (hZ _ _ hx).trans (hY _ _ hx).symm
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (hu _ hn).ne_zero he

end Parameters

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {σ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace RootInduction

variable (h : IsLevi D σ S)

omit [Finite Γ] in
theorem trivial_node :
    ((trivial h).node (trivial h).parameters.base).val = Set.univ := by
  rw [(trivial h).node_of_mk _ 1 rfl]
  exact Set.eq_univ_of_forall fun _ => rfl

/-- The full ambient root system belongs to the trivial induction. -/
def full : (trivial h).Row := by
  have hh : (trivial h).lifts.induced (trivial h).parameters.base =
      (trivial h).parameters.fixedG := by
    change (originalSystem D σ).center ((trivial h).node (trivial h).parameters.base).val =
      (originalSystem D σ).center Set.univ
    rw [trivial_node]
  exact (trivial h).entry ((trivial h).lifts.trivialLift hh)

omit [Finite Γ] in
theorem full_val : (full h).val.val = Set.univ := trivial_node h

end RootInduction

open RootInduction

/-- One local family for each root subsystem entering the stable integral.
The centralizer measures may vary with the parameter. -/
structure StableLieFamily (h : IsLevi D σ S) (π : UnramifiedQuotient F Γ)
    (e : V ≃ₗ[ℝ] RealCocharacters D) where
  A : InducedDiagram (trivial h)
  Ci : ∀ i : (trivial h).Row, LocalLevi π (A i).η (A i).T
  Ui : ∀ i : (trivial h).Row, LocalLieFamily (Ci i) ((A i).frame e)

namespace StableLieFamily

variable {h : IsLevi D σ S} (L : StableLieFamily h π e)

def Unramified : Prop := ∀ i, (L.Ui i).Integral ∧
  IsQuasiSplit (L.Ci i).G ∧ IsQuasiSplit (L.Ci i).M

def parameter (b : RegularParameter π σ S) (i : (trivial h).Row) :=
  (L.A i).restrict.map b

def data (b : RegularParameter π σ S) (i : (trivial h).Row) :=
  (L.Ui i).family.data (L.parameter b i)

def measures (b : RegularParameter π σ S) (i : (trivial h).Row) : (L.data b i).Measures :=
  (L.Ui i).family.measures (L.parameter b i)

def stable (b : RegularParameter π σ S) : ℂ :=
  LieSumData.stableValue (trivial h).tower (L.data b) (L.measures b) (full h)

theorem stable_zero (ht : ToralIntegralStatement.{u}) {b : RegularParameter π σ S}
    (hb : ¬b.Integral) : L.stable b = 0 := by
  apply StableTower.stable_zero
  intro i
  exact (L.Ui i).family.value_eq_zero ((L.Ui i).supported ht)
    (mt ((L.A i).restrict.integral_iff b).mp hb) _

theorem stable_scale (b : RegularParameter π σ S) (m : ∀ i, (L.data b i).Measures)
    {a : ℝ≥0} (ha : 0 < a) (hm : ∀ i c, (m i).dt c = a • (L.measures b i).dt c) :
    LieSumData.stableValue (trivial h).tower (L.data b) m (full h) =
      (a : ℂ)⁻¹ * L.stable b :=
  (trivial h).tower.stable_scale
    (fun i => (L.data b i).value_scale (L.measures b i) (m i) ha (hm i) (fun _ => 1)) _

abbrev Chart (b : RegularParameter π σ S) (X : ToralPoint D (SeparableClosure F)) :=
  (L.Ui (full h)).OrdinaryChart (L.parameter b (full h))
    (X.comp (L.A (full h)).restrict.e.toLinearMap)

def coordinates {b : RegularParameter π σ S} {X : ToralPoint D (SeparableClosure F)}
    (R : L.Chart b X) : D.X ≃ₗ[ℤ] geometricCharacters R.T :=
  (L.A (full h)).restrict.e.symm.trans R.characters

/-- Use the same centralizer Haar measure at every node and rational class. -/
def Uses {b : RegularParameter π σ S} {X : ToralPoint D (SeparableClosure F)}
    (R : L.Chart b X) (dt : pointMeasure R.T) : Prop :=
  ∀ i, ∃ f : (L.data b i).TorusIdentifications R.T,
    LieSumData.InducedByTorus f dt (L.measures b i)

end StableLieFamily

variable {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}

/-- Both systems use compatible measures in the centralizer charts
over corresponding toral representatives. -/
def PairedAt (M : LeviPair ρ) {e : V ≃ₗ[ℝ] RealCocharacters A} (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (b : RegularParameter π ρ.first M.first) (c : RegularParameter π ρ.second M.second) : Prop :=
  ∃ X Y, toralOrbit M.first X = b.val ∧ toralOrbit M.second Y = c.val ∧ PairedPoint ψ X Y ∧
    ∃ (R : L.Chart b X) (Q : N.Chart c Y) (dt : pointMeasure R.T) (du : pointMeasure Q.T),
      PairedHaar ψ (L.coordinates R) (N.coordinates Q) dt du ∧ L.Uses R dt ∧ N.Uses Q du

/-- Halleck-Dubé, Theorem 17.9, with compatible centralizer measures. -/
def PairedLocalIdentity {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {π : UnramifiedQuotient F Γ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
    (L : StableLieFamily M.levi₁ π e) (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (p : ℕ) [Fact p.Prime] [CharP F p] : Prop :=
  ρ.GoodAt p → InvariantFrame ρ.first e → L.Unramified → N.Unramified →
    ∀ (b : IntegralRegularParameter π ρ.first M.first)
      (c : IntegralRegularParameter π ρ.second M.second), PairedAt M L N b.val c.val →
      L.stable b.val = (ρ.coefficient M : ℂ) * N.stable c.val

/-- Apply the integral equation to a comparison of all regular parameters. -/
theorem PairedLocalIdentity.regular {M : LeviPair ρ} {e : V ≃ₗ[ℝ] RealCocharacters A}
    {L : StableLieFamily M.levi₁ π e} {N : StableLieFamily M.levi₂ π (e.trans (realPush ψ))}
    {p : ℕ} [Fact p.Prime] [CharP F p] (H : PairedLocalIdentity M L N p)
    (hp : ρ.GoodAt p) (he : InvariantFrame ρ.first e) (hL : L.Unramified) (hN : N.Unramified)
    (ht : ToralIntegralStatement.{u})
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (hj : ∀ b, b.Integral ↔ (j b).Integral)
    (hc : ∀ b : IntegralRegularParameter π ρ.first M.first, PairedAt M L N b.val (j b.val)) :
    PairedRegularIdentity M π j L.stable N.stable := by
  apply (PairedRegularIdentity.iff_integral hj (fun _ => L.stable_zero ht)
    (fun _ => N.stable_zero ht)).mpr
  exact fun b => H hp he hL hN b ⟨_, (hj b.val).mp b.property⟩ (hc b)

end Langlands.Endoscopy.Weighted
