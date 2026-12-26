import Langlands.Endoscopy.Nonstandard.FullLeviClassSum
import Langlands.Endoscopy.Nonstandard.FullLeviClassPoints
import Langlands.Endoscopy.Nonstandard.FullLeviDiagram
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Endoscopy.Weighted.LeviHeightProof

/-! # The hyperspecial stable Lie family at the full Levi subset -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.FullLevi

open Nonstandard Nonstandard.PrescribedDiagrams.Realization RationalLie GeometricLie
open SplittingFieldLift RootInduction
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

attribute [local instance] Nonstandard.pointTopology Nonstandard.pointMeasurable
attribute [local instance high] Nonstandard.quotientMeasurable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {Γ : Type} [Group Γ] [Finite Γ]

local notation "Ω" => SeparableClosure F

local instance fullLeviFlatMeasurable {D : BasedDatum} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} : MeasurableSpace (relativeFlat e ρ S Set.univ) := borel _

local instance fullLeviFlatBorel {D : BasedDatum} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} : BorelSpace (relativeFlat e ρ S Set.univ) := ⟨rfl⟩

/-- **The positive value of the full Levi family.** For the local family at the full Levi
subset built from a hyperspecial model, the positive value at a regular parameter containing the
moved values of `X` is, for every choice of centralizer measures, the positive sum of the orbital
integrals of the lattice indicator over any family of representatives of the stable class, for
the ambient Haar measure giving mass one to the integral points. -/
theorem positiveValue_family [CharZero F] [IsAlgClosure F K] (A : DiagramPinned F K)
    {π : UnramifiedQuotient F Γ} {σ : Γ →* A.datum.datum.Aut} (hG : IsConnectedReductive A.group)
    (M₁ : IntegralModel ↥𝒪[F] F A.group) (hM₁ : IsReductive M₁.group)
    (charts : LocalParabolics M₁ (𝟙 A.group)) (Q : GaloisPinningData F Ω A.group)
    [IsAffineHom Q.torus.toGrp.X.hom]
    (E : RootPairing.Equiv A.datum.datum Q.toSplitPinning.rootDatum)
    (hQ : RationalKostant.Compatible π σ Q (leviCoordinates Q.toSplitPinning E))
    (φ : Ω ≃ₐ[F] K)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).X)
    (t : (sepPin φ A.pin).toSplitPinning.torus ≅ Q.toSplitPinning.torus)
    (hg : (sepPin φ A.pin).toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F Ω)).obj A.group).innerIso g).hom =
      CommGroupScheme.groupHom t.hom ≫ Q.toSplitPinning.inclusion)
    (ht : ∀ χ, E.weightMap χ = characterLattice.congr t ((sepDatum φ A.pin).weightMap χ))
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A.datum}
    (U : LocalLieFamily (localLevi A hG M₁ hM₁ charts Q E hQ) e)
    (b : RegularParameter π σ Set.univ) (X : ToralPoint A.datum K)
    (hx : toralOrbit Set.univ (pointTransport φ X) = b.val)
    (hne : (stableToralClass A.pin X).Nonempty)
    (dg : AmbientHaar A) (hdg : dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1)
    (D : StableFamily dg X) (f : LieTest A) (hf : f.val = (hyperspecialLattice M₁).indicator 1)
    (mm : (U.family.data b).Measures) :
    (U.family.data b).positiveValue mm = positiveSum D f := by
  have := (U.orbit b).finite
  have : Smooth A.group.X.hom := hG.smooth
  let C := localLevi A hG M₁ hM₁ charts Q E hQ
  let pr := LeviHeight.project C.P C.L σ e U.height
  let point : LeviClasses (U.y b) → A.lie := GeometricLie.point Ω C.M C.i (U.y b) (U.orbit b).A
  have closed : ∀ c, IsClosed (MulAction.stabilizer (rationalPoints A.group) (point c) :
      Set (rationalPoints A.group)) := (U.orbit b).closed
  let Y := fun c => charts.vertices pr _ ((U.orbit b).inside c)
  let mm' : (RationalLie.ofModel M₁ point closed volume Y).Measures := mm
  have hw : ∀ c q, arthurWeight volume (Y c q) = 1 := arthurWeight_eq_one U b
  have hr : LieOrbitRepresentatives (rationalPoints A.group) (stableToralClass A.pin X) point :=
    representatives_family A hG M₁ hM₁ charts Q E hQ φ g t hg ht U b X hx hne
  exact positiveValue_ofModel A M₁ dg hdg point closed volume Y hw D hr mm' f hf

/-- **Hyperspecial stable Lie families at the full Levi subset.** A quasi-split pinned group
with rational chamber and a reductive integral model carries an unramified stable Lie family at
the full Levi subset whose positive stable values are the positive sums of the orbital integrals
of the lattice indicator, with the bound `N = 0`. -/
theorem _root_.Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.hyperspecialFamily :
    HyperspecialFamilyStatement := by
  intro n
  refine ⟨0, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A Γ _ _ π σ S h φ hS _ _ _ hqs hc hr M₁ hM₁ dg hdg f hf V _ _ _ e
  subst hS
  have hG := hqs.isConnectedReductive
  obtain ⟨charts, Q, _, E, hQ, hint, g, t, hg, ht⟩ := exists_localLevi A π φ hqs hc hr M₁ hM₁
  let C := localLevi A hG M₁ hM₁ charts Q E hQ
  have hU (i : (trivial h).Row) :
      ∃ U : LocalLieFamily C ((fullDiagram h i).frame e), U.Integral ∧ U.Standard :=
    (localLieFamily C _).unit C _ (rationalPinned π σ Set.univ C.M C.P C.L)
      (leviHeightStatement π σ Set.univ C.M C.P C.L _) hint
  choose U hUi _ using hU
  refine ⟨⟨fullDiagram h, fun _ => C, U⟩, fun i => ⟨hUi i, hqs, hqs⟩, ?_⟩
  intro m b X hx hne D
  rw [positiveStable_eq_row]
  have hx' : toralOrbit Set.univ (pointTransport φ X) =
      ((identityRestriction σ Set.univ).map b).val := by
    rw [identityRestriction_map]
    exact hx
  exact positiveValue_family A hG M₁ hM₁ charts Q E hQ φ g t hg ht _ _ X hx' hne dg hdg D f hf _

end Langlands.Endoscopy.Weighted.FullLevi
