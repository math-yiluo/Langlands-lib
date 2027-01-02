import Langlands.Endoscopy.Weighted.PinnedFrameFactors
import Langlands.Endoscopy.Weighted.DiagramShiftSigns

/-! # Inertia reversals in the explicit product of a pinned frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison CharZeroLocalField Nonstandard
open LocalGalois LocalGalois.Separable Geometry.Building LieTorusTwist
open Langlands.Endoscopy.Weighted.Unramified
attribute [local instance] diagramTopology twistedLeviTopology DiagramFrame.affineH DiagramFrame.affineU
  PinnedField.topology
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {N : Type} [NormedField N] [Algebra F N] [Algebra N (SeparableClosure F)]
  [IsScalarTower F N (SeparableClosure F)] [IsGalois F N]
local notation "Ω" => SeparableClosure F

namespace DiagramFrame.PinTorus.OrbitMatch
universe v
variable {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M a h b g : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {L : DiagramLieData M a h b g} {V : P.PinTorus I M k} (Q : V.OrbitMatch E L)
  {J : PinnedField T} (C : PinnedLevi.Correction J) (hγ : C.Z.RationalH gamma)
  {R : DiagramRootChart L.C (SeparableClosure F) P.U}
  {hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj P.U).toGrp}
  {A : P.Logarithm I} (d : Evaluations V A R hS) (hc : R.coord = V.coord)

include Q C hγ in
theorem fixed_norm (σ : Gal(Ω/F)) {α : L.D.I} {χ : M.datum.X} (hn : IsDiagramNorm L.T α χ) :
    V.evaluate (σ • V.t) χ = V.evaluate V.t χ := by
  have ht : C.Z.RationalH (affinePointsTarget P.U.toGrp P.b (CommAlgCat.of F Ω) V.t) := by
    rw [V.image]
    intro τ
    have hε : I.ε = I.unipotent⁻¹ * gamma := eq_inv_mul_iff_mul_eq.mpr I.product.symm
    have he := Subgroup.mem_center_iff.mp (C.Z.centerH τ) I.unipotent⁻¹
    rw [hε, smul_mul', smul_inv', I.rational τ, hγ τ, ← mul_assoc, ← mul_assoc, he]
  have hd := Q.transport (σ • V.t * V.t⁻¹)
  rw [discrepancy C ht σ] at hd
  have hval : ((V.evaluate (σ • V.t * V.t⁻¹) χ).toMul : Ω) = 1 := by
    rw [← hd]
    exact C.norm_cocycle Q.coord σ hn
  rw [V.evaluate_value, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hval
  apply Additive.toMul.injective
  apply Units.ext
  rw [V.evaluate_value, V.evaluate_value]
  exact (mul_inv_eq_one₀ (Units.ne_zero _)).mp hval

namespace Evaluations
include Q C hγ hc

theorem reverse (i : (R.descend hS).Index) (σ : Gal(Ω/F))
    (hi : (R.descend hS).Reverses i (σ.restrictNormal N)) :
    σ (algebraMap N Ω (d.torsion.value i : N)) =
      (algebraMap N Ω (d.torsion.value i : N))⁻¹ := by
  let o := (R.descend hS).orbit i
  have ht := congrArg (DiagramRootChart.extendCharacters Ω hS) hi.character
  change DiagramRootChart.extendCharacters Ω hS
    (characterLattice.galoisRepresentation F N P.U (galoisMap F N Ω σ)
      ((R.descend hS).coord o.χ)) =
        DiagramRootChart.extendCharacters Ω hS (-((R.descend hS).coord o.χ)) at ht
  rw [DiagramRootChart.extendCharacters_galois, map_neg, R.descend_coord, hc, ← map_neg] at ht
  rw [d.torsion.image, ← V.evaluate_t, V.evaluate_value, ← TorsionCoordinatesAxis.value_action,
    ht, ← V.evaluate_value, map_neg, Q.fixed_norm C hγ σ o.norm, toMul_neg,
    Units.val_inv_eq_inv_val, V.evaluate_value]

theorem sign (i : (R.descend hS).Index) (hi : (R.descend hS).InertiaSymmetric i) :
    d.torsion.value i = 1 ∨ d.torsion.value i = -1 := by
  obtain ⟨σ, hσ, hr⟩ := hi
  let j := (algebraMap N Ω).comp ((R.descend hS).rootField i).val.toRingHom
  have hj : j (d.torsion.value i) ≠ 0 := by
    change algebraMap N Ω (d.torsion.value i : N) ≠ 0
    rw [d.torsion.image]
    exact Units.ne_zero _
  obtain ⟨n, -, hp, he⟩ := d.order
  have hfix : j (d.torsion.value i) ∈ inertiaFixedField F := by
    apply mem_inertiaFixedField_of_pow_eq_one_of_isUnit F
      (isUnit_natCast_sepClosureIntegers F ((residueChar_prime F).coprime_iff_not_dvd.mp hp))
    rw [← map_pow, he, map_one]
  have hinv : (j (d.torsion.value i))⁻¹ = j (d.torsion.value i) :=
    (d.reverse Q C hγ hc i σ hr).symm.trans ((mem_inertiaFixedField_iff F _).mp hfix σ hσ)
  rw [← sq_eq_one_iff]
  apply j.injective
  rw [map_pow, map_one, pow_two]
  exact (mul_eq_one_iff_inv_eq₀ hj).mpr hinv

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
variable [CharZero N] [FiniteDimensional F N] [IsUltrametricDist N]
  {γ₀ : M.datum.X →+ Additive Nˣ} (hr : DiagramGroupRegular L.C γ₀)
  (hN : ∀ z : N, ‖z‖ = spectralNorm F N z) (ho : 2 < residueChar F)
  (s : L.D.Y →+ Additive ℂˣ)

/-- The scalar retained at the inertia-symmetric representatives. -/
def inertiaProduct : ℂ :=
  ∏ i ∈ (R.descend hS).inertiaIndices, ((d.shift hc).signed hr hN ho s).χ i
    ((((R.descend hS).orbit i).kind s).adaptedArgument
      ((R.descend hS).signedDenominator hr hN i) (d.torsion.value i))

theorem inertiaProduct_eq :
    let q := (d.shift hc).signed hr hN ho s
    d.inertiaProduct hc hr hN ho s = ((d.shift hc).leading q : ℂ) * typeThreeCorrection q.factor := by
  classical
  dsimp only
  rw [(d.shift hc).residual hr hN ho s]
  symm
  apply Finset.prod_congr rfl
  intro i hi
  have h := d.sign Q C hγ hc i (Finset.mem_filter.mp hi).2
  exact congrArg (((d.shift hc).signed hr hN ho s).χ i)
    (RestrictedRootCase.residual_adjusted _ _ _ _ h)

variable [CompleteSpace N] (hb : L.T.θ.indexEquiv '' L.D.simple = L.D.simple)
  (lift : E.Lift) (hs : DiagramTwistedSupportStatement) (hreg : E.AmbientRegular gamma)
  (hcont : Continuous (algebraMap F N)) (hH : WaldspurgerGroupBound F D.H)
  (ha : ∀ σ α, ∃ β, ∀ y, diagramRestriction L.C α (R.act σ y) = diagramRestriction L.C β y)

local instance (q : DiagramTransferRoots (R.descend hS)) : Fintype q.LieIndex := Fintype.ofFinite _

include hb lift hs hreg hcont hH ha in
theorem explicit_eq :
    let q := (d.shift hc).signed hr hN ho s
    mwDeltaII q.factor d.group.value = d.inertiaProduct hc hr hN ho s *
      ∏ j : q.LieIndex, q.χ (q.index j)
        ((d.shift hc).lieValue A.Y (q.index j) / (q.b (q.index j)).val) := by
  let q := (d.shift hc).signed hr hN ho s
  have hn : typeThreeCorrection q.factor ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (q.factor i).correction_ne_zero
  have he := d.corrected Q hb hc lift hs q hreg hcont hH ho ha
    ((d.shift hc).tame hr hN ho s) ((d.shift hc).asymmetric hr hN ho s)
  rw [correctedDeltaII_eq] at he
  dsimp only
  rw [(div_eq_iff hn).mp he, d.inertiaProduct_eq Q C hγ hc hr hN ho s, mul_right_comm]

end Evaluations
end DiagramFrame.PinTorus.OrbitMatch
end Langlands.Endoscopy.Weighted
