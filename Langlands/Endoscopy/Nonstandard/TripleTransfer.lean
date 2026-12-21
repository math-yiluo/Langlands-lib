import Langlands.Endoscopy.Nonstandard.TripleClasses
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits
import Langlands.Endoscopy.ActionOrbital

/-! # Nonstandard transfer with Lie-normalized centralizer measures -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A B : DiagramPinned F K}

/-- The rational Lie centralizer inside the ambient tangent space. -/
def centralizerLie (A : DiagramPinned F K) (Y : A.lie) : Submodule F A.lie :=
  LinearMap.ker (LieModule.toEnd F A.lie A.lie Y)

/-- Conjugation into the pinned torus in geometric tangent coordinates. -/
def AtTorus (A : DiagramPinned F K) (g : Lie.AffinePoints A.group K) (V : A.lie)
    (X : ToralPoint A.datum K) : Prop :=
  adjoint A.group K g (lieKernelMapLinear A.group (Algebra.ofId F K) V) =
    DiagramLieCoverTorus.vec A.pin X

/-- Use the very same two conjugators for the regular points and all
centralizer directions. -/
def LeviTriple.IdentifiesCentralizers [CharZero K] (T : LeviTriple A B)
    (X : ToralPoint A.datum K) (Y : A.lie) (Z : B.lie)
    (e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z) : Prop :=
  ∃ (g : Lie.AffinePoints A.group K) (h : Lie.AffinePoints B.group K),
    AtTorus A g Y X ∧ AtTorus B h Z (T.lieMap X) ∧
    ∀ V, ∃ U, AtTorus A g V.val U ∧ AtTorus B h (e V).val (T.lieMap U)

variable [TopologicalSpace F]

local instance lieTopology (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    TopologicalSpace (Additive (lieKernel G F)) := moduleTopology F _

local instance pointTopology (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    TopologicalSpace (rationalPoints G) :=
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rationalPointTopology F G.X

local instance pointMeasurable (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    MeasurableSpace (rationalPoints G) := borel _

local instance pointBorel (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    BorelSpace (rationalPoints G) := ⟨rfl⟩

local instance lieMeasurable (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    MeasurableSpace (Additive (lieKernel G F)) := borel _

local instance (priority := high) quotientMeasurable {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) : MeasurableSpace (LeftQuotient H) := borel _

local instance quotientBorel {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

/-- Compactly supported locally constant complex functions. -/
def LieTest (A : DiagramPinned F K) :=
  {f : A.lie → ℂ // IsLocallyConstant f ∧ HasCompactSupport f}

/-- A fixed ambient Haar measure. -/
def AmbientHaar (A : DiagramPinned F K) :=
  {dg : Measure (rationalPoints A.group) // dg.IsHaarMeasure}

/-- The Haar measures give equal mass to every sufficiently small open
neighborhood of zero and its exponential image. -/
def ExponentialMeasures (A : DiagramPinned F K) (Y : A.lie)
    (dV : Measure (centralizerLie A Y))
    (dt : Measure (stabilizer (rationalPoints A.group) Y)) : Prop :=
  ∃ U : Set (centralizerLie A Y), IsOpen U ∧ 0 ∈ U ∧
    (∀ V ∈ U, ∃! t : stabilizer (rationalPoints A.group) Y, IsLieExponential A.group V.val t.val) ∧
    ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      dV W = dt {t | ∃ V ∈ W, IsLieExponential A.group V.val t.val}

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

local instance pointTopGroup (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rationalPoint_isTopologicalGroup F G

/-- Centralizer Lie, torus and quotient measures for one rational orbit. -/
structure OrbitMeasures (dg : AmbientHaar A) (Y : A.lie) where
  dV : Measure (centralizerLie A Y)
  additive : dV.IsAddHaarMeasure
  dt : Measure (stabilizer (rationalPoints A.group) Y)
  haar : dt.IsHaarMeasure
  [right : dt.IsMulRightInvariant]
  exponential : ExponentialMeasures A Y dV dt
  dq : Measure (LeftQuotient (stabilizer (rationalPoints A.group) Y))
  quotient : IsCompatible (stabilizer (rationalPoints A.group) Y) dg.val dt dq

/-- A finite family of measures covering the rational orbits exactly once. -/
structure StableFamily (dg : AmbientHaar A) (X : ToralPoint A.datum K) where
  n : ℕ
  point : Fin n → A.lie
  reps : LieOrbitRepresentatives (rationalPoints A.group) (stableToralClass A.pin X) point
  measures : ∀ i, OrbitMeasures dg (point i)

variable {dg : AmbientHaar A} {dh : AmbientHaar B} {X : ToralPoint A.datum K}

/-- Absolute integrability on each rational orbit. -/
def StableFamily.Converges (D : StableFamily dg X) (f : LieTest A) : Prop :=
  ∀ i, Integrable (ActionOrbital.orbitFunction (rationalPoints A.group) (D.point i) f.val)
    (D.measures i).dq

/-- Sum of ordinary quotient orbital integrals, with no discriminant. -/
def StableFamily.sum (D : StableFamily dg X) (f : LieTest A) : ℂ :=
  ∑ i, ActionOrbital.orbitalIntegral (rationalPoints A.group) (D.point i) (D.measures i).dq f.val

/-- Pushforward of centralizer Lie measures for every pair of representatives. -/
def LeviTriple.MatchedMeasures [CharZero K] (T : LeviTriple A B)
    (D : StableFamily dg X) (E : StableFamily dh (T.lieMap X)) : Prop :=
  ∀ i j, ∃ e, T.IdentifiesCentralizers X (D.point i) (E.point j) e ∧
    (D.measures i).dV.map e = (E.measures j).dV

/-- Matching includes existence of the normalized sums at every corresponding
regular pair and tests equality for all normalized choices. -/
def LeviTriple.Matches [CharZero K] (T : LeviTriple A B) (dg : AmbientHaar A) (dh : AmbientHaar B)
    (f : LieTest A) (h : LieTest B) : Prop :=
  ∀ X, ToralRegular X → (stableToralClass A.pin X).Nonempty →
    (stableToralClass B.pin (T.lieMap X)).Nonempty →
    (∃ (D : StableFamily dg X) (E : StableFamily dh (T.lieMap X)), T.MatchedMeasures D E) ∧
    ∀ (D : StableFamily dg X) (E : StableFamily dh (T.lieMap X)), T.MatchedMeasures D E →
      D.Converges f ∧ E.Converges h ∧ D.sum f = E.sum h

/-- Nonstandard transfer in both directions, with fixed ambient measures. -/
def Triple.Transfer [CharZero K] (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B) : Prop :=
  (∀ f, ∃ h, T.toLeviTriple.Matches dg dh f h) ∧
  (∀ h, ∃ f, T.toLeviTriple.Matches dg dh f h)

/-- The nonstandard transfer conjecture of Waldspurger §1.7. -/
def TripleTransferStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B),
    T.Transfer dg dh

end Langlands.Endoscopy.Nonstandard
