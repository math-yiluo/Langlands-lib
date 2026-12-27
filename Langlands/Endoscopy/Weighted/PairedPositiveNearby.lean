import Langlands.Endoscopy.Weighted.ToralEquation
import Langlands.Endoscopy.Weighted.PositiveFaceMass
import Langlands.Endoscopy.Weighted.ScalarPositiveRows

/-! # Uniform local constancy of the positive rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration ActionOrbital
open Nonstandard RootInduction GeometricLie PrimeDescent LocalField Filter
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie GroupScheme.Lie.FieldLie

universe u v w a b c i j k l r s x
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

theorem LieSumData.positive_mass_of_equiv {D : LieSumData.{u,a,b,i,j,k} F}
    {E : LieSumData.{u,c,l,r,s,x} F} [T2Space E.G] [SecondCountableTopology E.G]
    {c : D.C} {d : E.C} (f : stabilizer D.G (D.point c) ≃ₜ* stabilizer E.G (E.point d))
    {m : D.Measures} {n : E.Measures} (hm : m.Standard) (hn : n.Standard) :
    n.dt d (E.positiveSet d) = m.dt c (D.positiveSet c) := by
  let H := stabilizer E.G (E.point d)
  let : LocallyCompactSpace H := (E.closed d).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H :=
    (E.closed d).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hp := measurePreserving_of_largestCompact f (m.dt c) (n.dt d) (hm c) (hn d)
  exact powerLimitSet_mass (ringChar 𝓀[F]) f hp.map_eq

variable {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {D : BasedDatum} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {b : RegularParameter π ρ S}
  {X : ToralPoint D (SeparableClosure F)}

namespace LocalLieFamily
variable {C : LocalLevi π ρ S} {U : LocalLieFamily C e}
  {b' : RegularParameter π ρ S} {Y : ToralPoint D (SeparableClosure F)}

/-- A change of representative after simultaneous diagonalization conjugates
stabilizers, preserving their normalized positive masses. -/
theorem ClassMatch.positiveCoeff_eq {c : LeviClasses (U.y b)} {d : LeviClasses (U.y b')}
    (h : U.ClassMatch b b' X Y c d) (hu : U.Standard) : U.positiveCoeff b c = U.positiveCoeff b' d := by
  obtain ⟨z, hz, n, hn⟩ := h
  have hr : (show RationalLie.Space C.G from (U.family.data b').point d) =
      rationalPoints.map C.i n • Lie.targetMapLinear C.i F z := by
    change Lie.targetMapLinear C.i F (U.leviPoint b' d) = _
    rw [hn, target_smul]
  have : T2Space (U.family.data b').G := rationalPoint_t2Space F C.G
  have : SecondCountableTopology (U.family.data b').G := rationalPoint_secondCountableTopology F C.G
  have : IsTopologicalGroup (rationalPoints C.G) := (U.family.data b').topGrp
  let f : stabilizer (U.family.data b).G ((U.family.data b).point c) ≃ₜ*
      stabilizer (U.family.data b').G ((U.family.data b').point d) := by
    change stabilizer (rationalPoints C.G) (Lie.targetMapLinear C.i F (U.leviPoint b c)) ≃ₜ* _
    rw [hz.stabilizer_eq]
    exact stabilizerConj hr
  have he := LieSumData.positive_mass_of_equiv (D := U.family.data b) (E := U.family.data b')
    (c := c) (d := d) (m := U.measures b) (n := U.measures b') f (hu b) (hu b')
  exact congrArg (fun z : ENNReal => (z.toNNReal : ℂ)) he.symm

theorem TermMatch.positive_eq (h : U.TermMatch b b' X Y) (hu : U.Standard) :
    U.family.value b (U.positiveCoeff b) = U.family.value b' (U.positiveCoeff b') :=
  h.value_eq (fun _ _ hc => hc.positiveCoeff_eq hu)

end LocalLieFamily

namespace StableLieFamily
variable {h : IsLevi D ρ S} (L : StableLieFamily h π e)

/-- One depth for the parameter jet and all the standardized induced families. -/
structure PositiveDepth (b : RegularParameter π ρ S) (X : ToralPoint D (SeparableClosure F))
    (n : ℕ) : Prop where
  jet : LeviJetDepth S (algebraicExtensionAddValuation F (SeparableClosure F)) X n
  induced (i : (trivial h).Row) : (L.Ui i).standardize.NearbyDepth (L.parameter b i)
    (X.comp (L.A i).restrict.e.toLinearMap) n

theorem eventually_positiveDepth (hx : toralOrbit S X = b.val) :
    ∀ᶠ n in atTop, L.PositiveDepth b X n := by
  have hr : ∀ᶠ n in atTop, ∀ i : (trivial h).Row, (L.Ui i).standardize.NearbyDepth
      (L.parameter b i) (X.comp (L.A i).restrict.e.toLinearMap) n :=
    eventually_all.mpr fun i => (L.Ui i).standardize.eventually_nearbyDepth _
      ((L.A i).restrict.map_rep hx)
  filter_upwards [LeviJetDepth.eventually S (algebraicExtensionAddValuation F (SeparableClosure F))
    (toralRegular_of_toralOrbit b hx), hr] with n hj hi
  exact ⟨hj, hi⟩

variable {L} {P : UnramifiedStage F} [Algebra F (SeparableClosure P.K)]
  [IsScalarTower F P.K (SeparableClosure P.K)] {hn : Module.finrank F P.K ≡ 1 [MOD Nat.card Γ]}
  (R : L.ScalarRows b P (P.parameter hn b))
  {b' : RegularParameter (P.quotient π hn) ρ S} {Y : ToralPoint D (SeparableClosure P.K)}

/-- The depth is chosen before the unramified stage. -/
theorem ScalarRows.positiveRow_eq (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hx : toralOrbit S X = b.val)
    {n : ℕ} (hd : L.PositiveDepth b X n) (hy : toralOrbit S Y = b'.val) (hm : P.ToralMatch n X Y) :
    R.upper.positiveRow (P.parameter hn b) = R.upper.positiveRow b' := by
  let : CharP (SeparableClosure F) p := charP_of_injective_algebraMap
    (algebraMap F (SeparableClosure F)).injective p
  let := ZMod.algebra (SeparableClosure F) p
  have hu : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (SeparableClosure F) p]
  funext i
  have ht := LocalLieFamily.NearbyDepth.termMatch (hd.induced i) le_rfl
    (fun d hdiv => RootJetDepth.weyl_orders (ZMod p) hu d
      (hdiv.trans ((trivial h).weyl_dvd L.A i)))
    (fun _ => rfl) (R.row i) ((L.A i).restrict.map_rep (P.parameter_rep hn hx))
    ((L.A i).restrict.map_rep hy) (hm.restrict (L.A i).restrict)
  exact ht.positive_eq (R.row i).normalized.standard

end StableLieFamily
end Langlands.Endoscopy.Weighted
