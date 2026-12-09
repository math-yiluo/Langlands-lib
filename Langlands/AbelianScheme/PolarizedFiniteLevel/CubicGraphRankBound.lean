import Langlands.AbelianScheme.AmpleSectionIsogenyDegree
import Langlands.AbelianScheme.IntegralOrderIsogenyFactor
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPowerFibreCohomology
import Langlands.AbelianScheme.PolarizedFiniteLevel.GraphBundleMumford
import Langlands.AlgebraicGeometry.Picard.AmpleMumfordMapIsogeny

/-! # Uniform rank bounds for powers of cubic endomorphism graph bundles -/

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Rosati.MumfordTraceReduction

variable {P : Prerequisites.{u}} {g d n : ℕ}

/-- The graph bundle formed from the `k`-th power of the cubic bundle of the datum. -/
def Datum.cubicGraphPowerBundle {S : Scheme.{u}} (a : Datum P S g d n)
    (f : a.abelian ⟶ a.abelian) (k : ℕ) : LineBundle a.abelian.X.left :=
  LineBundle.graphBundle (hom f) (a.cubicPowerBundle k)

/-- The graph of the cubic power bundle carries the corresponding power of the cubic
graph bundle. -/
def Datum.cubicGraphPowerBundleIso {S : Scheme.{u}} (a : Datum P S g d n)
    (f : a.abelian ⟶ a.abelian) (k : ℕ) :
    (a.cubicGraphPowerBundle f k).obj ≅
      tensorPow (LineBundle.graphBundle (hom f) a.cubicBundle).obj k :=
  (tensorFunctor a.abelian.X.left).mapIso
      (((Scheme.Modules.pullback (hom f)).mapIso (a.cubicPowerBundleIso k)).prod
        (a.cubicPowerBundleIso k)) ≪≫
    LineBundle.graphBundleTensorPowIso (hom f) a.cubicBundle k

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3200000 in
/-- The square of the section rank of a positive power of a cubic graph bundle is bounded
uniformly for actual order actions satisfying the Rosati equation for the chosen element.
The field may have any characteristic. -/
theorem Datum.cubicGraphPowerBundle_finrank_sq_le
    {K : Type u} [Field K] [IsAlgClosed K] (a : Datum P (Spec (CommRingCat.of K)) g d n)
    {O : Type v} [Ring O] [Module.Finite ℤ O] (ρ : O →+* End a.abelian)
    (b bStar : O)
    (hRosati : (ρ bStar).asHom ≫ a.polarization =
      a.polarization ≫ a.dualWitness.map P a.dualWitness (ρ b).asHom)
    (k : ℕ) (hk : 0 < k) :
    Module.finrank K ((relativeGlobalSections a.abelian.X.hom).obj
      (a.cubicGraphPowerBundle (ρ b).asHom k).obj) ^ 2 ≤
      integralOrderIsogenyMultiplier (1 + bStar * b) ^ (2 * g) *
        ((6 * k) ^ (2 * g) * d ^ 2) := by
  let A := a.abelian
  let W := a.dualWitness
  let f : A ⟶ A := (ρ b).asHom
  let v : A ⟶ A := (ρ (1 + bStar * b)).asHom
  let lam : A ⟶ W.dual P := (6 * k) • a.polarization
  let ψ := graphMumfordHom P W lam f
  let L := a.cubicGraphPowerBundle f k
  have hRosatiLam : (ρ bStar).asHom ≫ lam = lam ≫ W.map P W f := by
    dsimp only [lam, W, f]
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, hRosati]
  have hψ : ψ = v ≫ lam := by
    change lam + f ≫ lam ≫ W.map P W f = (ρ (1 + bStar * b)).asHom ≫ lam
    rw [← hRosatiLam, ρ.map_add, ρ.map_one, ρ.map_mul]
    change lam + f ≫ ((ρ bStar).asHom ≫ lam) =
      (𝟙 A + (f ≫ (ρ bStar).asHom)) ≫ lam
    rw [Preadditive.add_comp, Category.id_comp, Category.assoc]
  have hL : L.IsAmple :=
    LineBundle.graphBundle_isAmple (hom f) (a.cubicPowerBundle_isAmple k hk)
  obtain ⟨B, evB, M, ev, hmap⟩ := a.cubicPowerBundleMumford k
  obtain ⟨B', evB', M', ev', hmap'⟩ :=
    graphMumfordHom_mumfordPresentation P W lam f (a.cubicPowerBundle k) B evB M ev hmap.symm
  let PR : Rosati.Prerequisites := ⟨P.preservation, P.composition, P.unitCoherence,
    P.associativity, P.comparison, P.symmetry, P.stability, P.square, P.universality⟩
  let WR : Rosati.DualData A := ⟨W.hasDual, W.geometry, W.inverseBundle, W.evaluation⟩
  have hiso : IsIsogeny ψ :=
    AmpleMumfordIsogeny.isIsogeny PR K A WR ψ L B' evB' M' ev' hL hmap'
  obtain ⟨hFinLam, hFlatLam, hDegLam⟩ := a.multiplePolarization_degree k hk
  let : IsFinite (hom lam) := hFinLam
  let : Flat (hom lam) := hFlatLam
  let : IsFinite (hom v ≫ hom lam) := by
    rw [← hom_comp, ← hψ]
    exact hiso.1
  have hFinV : IsFinite (hom v) := IsFinite.of_comp (hom v) (hom lam)
  have hv : IsIsogeny v :=
    GroupScheme.fieldFiniteKernelIsogeny K A.toGrp (groupHom v)
      inferInstance inferInstance inferInstance
      (MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom v)) hFinV)
  let x := unitSection A (IsLocalRing.closedPoint K)
  let y := hom lam x
  have hcoh : HasFiniteCohomology A.X.hom L.obj :=
    Langlands.AlgebraicGeometry.Modules.smoothProperLineBundleFiniteCohomology K A.X.left
      A.X.hom inferInstance inferInstance L
  have heuler := algClosedFieldAmpleMumfordEulerSquare P.preservation P.square K A W.hasDual
    L hL hcoh B' evB' M' ev' (groupHom ψ).hom.hom hmap' hiso.1 hiso.2.1 y
  rw [eulerCharacteristic_eq_finrank_ample A L hL hcoh] at heuler
  have hsq : Module.finrank K ((relativeGlobalSections A.X.hom).obj L.obj) ^ 2 =
      (hom ψ).finrank y := by exact_mod_cast heuler
  have hvBound := finrank_le_integralOrderIsogenyMultiplier (1 + bStar * b) A a.dimension
    a.cubicBundle a.cubicBundle_isAmple ρ hv x
  let : IsFinite (hom v) := hv.1
  let : Flat (hom v) := hv.2.1
  let : IsLocallyNoetherian (W.dual P).X.left :=
    LocallyOfFiniteType.isLocallyNoetherian (W.dual P).X.hom
  have hdeg := Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition
    A.X.left A.X.left (W.dual P).X.left (hom v) (hom lam) ((hom v).finrank x)
    ((6 * k) ^ (2 * g) * d ^ 2) (fun z => finrank_eq_of_isIsogeny v hv z x) hDegLam y
  change Module.finrank K ((relativeGlobalSections A.X.hom).obj L.obj) ^ 2 ≤ _
  rw [hsq, hψ, hom_comp, hdeg]
  exact Nat.mul_le_mul_right _ hvBound

#print axioms Datum.cubicGraphPowerBundle_finrank_sq_le

end Langlands.AbelianScheme.PolarizedFiniteLevel
