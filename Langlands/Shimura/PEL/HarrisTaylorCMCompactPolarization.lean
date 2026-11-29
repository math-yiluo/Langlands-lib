import Langlands.Shimura.PEL.HarrisTaylorCMCompactCocycle
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimitivePolarizationFactor

/-! # Exact polarizations on compact Tate-normalized Harris CM representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "Rep" => CompactTateCMRepresentative D C P compatibility h htor
local notation "Witness" => CompactTateCMWitness D C P compatibility h htor
local notation "ab" x:max => letI := auxiliaryStarRing D C; (x).data.1.actionObj.abelianScheme
local notation "dual" x:max => letI := auxiliaryStarRing D C
  PolarizedWeilLevel.PolarizedAction.dualWitness P (x).data.1
local notation "pol" x:max => letI := auxiliaryStarRing D C; (x).data.1.polarization
local notation "isPol" x:max => letI := auxiliaryStarRing D C; (x).data.1.isPolarization
local notation "dim" => Module.finrank ℚ E * n ^ 2

include D in
omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ F A] in
private theorem relativeDimension_pos : 0 < dim :=
  Nat.mul_pos Module.finrank_pos (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)

/-- A representative's actual primitive dual-valued map, with a positive
integer multiple equal to its given polarization. -/
def CompactTateCMRepresentative.primitivePolarization
    {S : Bases} {U : HarrisLevel D} {a : HarrisGeometricPoint S.obj.left} (x : Rep S a U) :
    {mu : ab x ⟶ (dual x).dual P // Tate.IsPrimitiveHom mu ∧ ∃ k : ℕ, 0 < k ∧ k • mu = pol x} :=
  (dual x).primitivePolarizationFactor P (pol x) (isPol x) dim
    (relativeDimension_pos D) x.numerical.1 S.property.torsionUnits a.hom

local notation "primitive" => CompactTateCMRepresentative.primitivePolarization D C P compatibility h htor

/-- Doubling the primitive factor gives a polarization on the same abelian scheme. -/
def CompactTateCMRepresentative.doubledPrimitivePolarization
    {S : Bases} {U : HarrisLevel D} {a : HarrisGeometricPoint S.obj.left} (x : Rep S a U) :
    ab x ⟶ (dual x).dual P :=
  2 • (primitive x).val

local notation "doubled" => CompactTateCMRepresentative.doubledPrimitivePolarization D C P compatibility h htor

/-- The doubled primitive factor satisfies the geometric polarization condition. -/
theorem CompactTateCMRepresentative.isPolarization_doubledPrimitivePolarization
    {S : Bases} {U : HarrisLevel D} {a : HarrisGeometricPoint S.obj.left} (x : Rep S a U) :
    (dual x).IsPolarization P (doubled x) :=
  (dual x).isPolarization_double_of_primitiveFactor P (pol x) (isPol x) (primitive x)

/-- The doubled primitive factor is a positive rational rescaling of the
original polarization after rationalization. -/
theorem CompactTateCMRepresentative.exists_doubledPrimitivePolarization_multiple
    {S : Bases} {U : HarrisLevel D} {a : HarrisGeometricPoint S.obj.left} (x : Rep S a U) :
    ∃ q : ℚˣ, 0 < (q : ℚ) ∧
      Rationalization.ofHom (doubled x) = (q : ℚ) • Rationalization.ofHom (pol x) := by
  obtain ⟨k, hk, he⟩ := (primitive x).property.2
  have hkQ : 0 < (k : ℚ) := Nat.cast_pos.mpr hk
  have hq : 0 < (2 : ℚ) / k := div_pos (by norm_num) hkQ
  refine ⟨Units.mk0 _ hq.ne', hq, ?_⟩
  let mu : ab x ⟶ (dual x).dual P := (primitive x).val
  let rat : (ab x ⟶ (dual x).dual P) →ₗ[ℤ] Rationalization.Hom (ab x) ((dual x).dual P) :=
    Rationalization.ofHom
  have hmul (l : ℕ) : rat (l • mu) = (l : ℚ) • rat mu :=
    (map_nsmul rat l mu).trans (Nat.cast_smul_eq_nsmul ℚ l (rat mu)).symm
  calc
    rat (2 • mu) = (2 : ℚ) • rat mu := by simpa only [Nat.cast_ofNat] using hmul 2
    _ = ((2 : ℚ) / k) • rat (k • mu) := by
      rw [hmul, smul_smul, div_mul_cancel₀ _ hkQ.ne']
    _ = ((2 : ℚ) / k) • rat (pol x) :=
      congrArg (fun f : ab x ⟶ (dual x).dual P => ((2 : ℚ) / k) • rat f) he

set_option maxHeartbeats 3000000 in
/-- The integral lifting isomorphism satisfies the polarized multiple equation
with the original multiplier, expressed as an integer cross-multiple. -/
theorem CompactTateCMWitness.integralPolarizationMultiple
    {R : Bases} {U : HarrisLevel D} {z : HarrisGeometricPoint R.obj.left}
    {x y : Rep R z U} (e : Witness z x y) :
    Nonempty (Rationalization.IntegralMultipleData
      (DualWitness.transportMap P e.integralIso (dual x) (dual y) (pol y))
      (pol x) (e.multiplier : ℚ)) := by
  let := auxiliaryStarRing D C
  apply (Rationalization.ofHom_eq_smul_iff_nonempty_integralMultipleData _ _ _).mp
  change homToHom0 (integralDualPullbackHom P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability x.data.1.hasDual y.data.1.hasDual
    x.data.1.geometry y.data.1.geometry x.data.1.inversePoincare x.data.1.evaluation
    y.data.1.inversePoincare y.data.1.evaluation e.integralIso.hom y.data.1.polarization) =
      (e.multiplier : ℚ) • homToHom0 x.data.1.polarization
  rw [← rationalDualPullbackHom0_homToHom0 P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability x.data.1.hasDual y.data.1.hasDual
    x.data.1.geometry y.data.1.geometry x.data.1.inversePoincare x.data.1.evaluation
    y.data.1.inversePoincare y.data.1.evaluation (R.property.pairAdditivity x.data.1 y.data.1)]
  have he : homToHom0 e.integralIso.hom = (RationalAlgebraAction.underlyingIso e.rationalIso).hom :=
    e.hom_eq
  rw [he]
  exact e.polarization

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
set_option maxHeartbeats 4000000 in
/-- On any common connected test, the integral lifting isomorphism carries
one pulled-back doubled primitive polarization to the other exactly. -/
theorem CompactTateCMWitness.preserves_doubledPrimitivePolarization
    {R S T : Bases} {U : HarrisLevel D}
    {a : HarrisGeometricPoint S.obj.left} {b : HarrisGeometricPoint T.obj.left}
    (f : R ⟶ S) (g : R ⟶ T) (z : HarrisGeometricPoint R.obj.left)
    (x : Rep S a U) (y : Rep T b U) (e : Witness z (pullAt f z x) (pullAt g z y)) :
    DualWitness.transportMap P e.integralIso (dual (pullAt f z x)) (dual (pullAt g z y))
      ((dual y).pullbackMap P g.hom.left (dual (pullAt g z y)) (doubled y)) =
        (dual x).pullbackMap P f.hom.left (dual (pullAt f z x)) (doubled x) := by
  let x' := pullAt f z x
  let y' := pullAt g z y
  let mu := (dual x).pullbackPrimitiveRepresentative P f.hom.left htor S.property.torsionUnits
    R.property.torsionUnits z.hom (dual x') (pol x) (primitive x)
  let nu := (dual y).pullbackPrimitiveRepresentative P g.hom.left htor T.property.torsionUnits
    R.property.torsionUnits z.hom (dual y') (pol y) (primitive y)
  obtain ⟨d⟩ := CompactTateCMWitness.integralPolarizationMultiple D C P compatibility h htor e
  have he := DualWitness.double_primitiveFactor_transport P htor R.property.torsionUnits z.hom
    e.integralIso (dual x') (dual y') dim (relativeDimension_pos D) x'.numerical.1
    (isPol x') (isPol y') d.left_ne_zero d.equation mu nu
  change DualWitness.transportMap P e.integralIso (dual x') (dual y')
      ((dual y).pullbackMap P g.hom.left (dual y') (2 • (primitive y).val)) =
        (dual x).pullbackMap P f.hom.left (dual x') (2 • (primitive x).val)
  simpa only [mu, nu, DualWitness.pullbackPrimitiveRepresentative, DualWitness.pullbackMap,
    Functor.map_nsmul, Preadditive.nsmul_comp] using he

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
