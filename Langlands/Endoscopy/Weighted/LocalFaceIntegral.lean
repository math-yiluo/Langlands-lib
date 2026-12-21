import Langlands.Endoscopy.Weighted.LocalChamberEquiv
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.Endoscopy.Weighted.FacetHeightMass
import Langlands.Endoscopy.Weighted.LocalFamilyCosets

/-! # Rational face weights on local Lie orbits -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open GroupScheme Nonstandard InvariantCut GMFamily MeasureTheory MulAction
open StableOrbit QuotientIntegration ActionOrbital Plancherel
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped ValuativeRel RealInnerProductSpace RationalLie CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (ν : cocharacterLattice C.P.torus)

private theorem projected_translate (W : Submodule ℝ V) {I : Type*} [Finite I]
    (b : V) (y : I → V) :
    pairedProjectedWeight W (fun i => b + y i) = pairedProjectedWeight W y := by
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  unfold pairedProjectedWeight
  simp only [map_add]
  exact arthurWeight_add_const _ _ _

theorem faceWeight_levi_mul (m : rationalPoints C.M) (g : rationalPoints C.G) :
    U.faceWeight ν (rationalPoints.map C.i m * g) = U.faceWeight ν g := by
  let b := LeviHeight.lift C.P C.L ρ e U.height (-valuationHeight C.M m)
  unfold faceWeight
  conv => rhs; rw [← projected_translate _ b.val]
  congr 1
  funext a
  rw [LocalParabolic.height_mul, neg_add, map_add, Submodule.coe_add]

theorem faceWeight_mul_integral (g k : rationalPoints C.G) (hk : k ∈ C.B.integralPoints) :
    U.faceWeight ν (g * k) = U.faceWeight ν g := by
  simp only [faceWeight, LocalParabolic.height_mul_of_mem_integralPoints _ g hk]

variable (x : RegularParameter π ρ S) (χ : LeviClasses (U.y x) → ℂ)
local notation "X" => U.family.data x
local notation "R" => InvariantCut.relativeRoots e ρ Set.univ
local notation "A" => inside e ρ S
local notation "Q" => Direction.positive e (C.direction ν) Set.univ

/-- The projected weight on the orbit, using the actual stabilizer of the class. -/
def orbitFaceWeight (c : (X).C) : LeftQuotient (stabilizer (X).G ((X).point c)) → ℝ :=
  descend _ (U.faceWeight ν) (by
    intro t g
    obtain ⟨m, hm⟩ := (U.orbit x).inside c t.property
    rw [← hm, U.faceWeight_levi_mul])

theorem orbitFaceWeight_mk (c : (X).C) (g : rationalPoints C.G) :
    U.orbitFaceWeight ν x c (Quotient.mk _ g) = U.faceWeight ν g := rfl

theorem locallyConstant_orbitFaceWeight (c : (X).C) :
    IsLocallyConstant (U.orbitFaceWeight ν x c) := by
  apply locallyConstant_of_open_right _ (K := C.B.integralPoints) C.B.isOpen_integralPoints_localField
  exact U.faceWeight_mul_integral ν

/-- The face contribution keeps the same class character, quotient measure,
ambient discriminant and lattice as the full weight. -/
def faceIntegrand (c : (X).C) (t : LeftQuotient (stabilizer (X).G ((X).point c))) : ℂ :=
  (U.orbitFaceWeight ν x c t : ℂ) * (χ c * ((lieDiscriminantFactor F ((X).point c) : ℂ) *
    orbitFunction (X).G ((X).point c) (unitTest (X).U) t))

def faceIntegral : ℂ :=
  let := Fintype.ofFinite (X).C
  ∑ c : (X).C, ∫ t, U.faceIntegrand ν x χ c t ∂(U.measures x).ν c

theorem localBlock_faceTerm (c : (X).C) (t : LeftQuotient (stabilizer (X).G ((X).point c))) :
    (U.localBlock x χ).faceTerm R (inside e ρ (C.direction ν).zeros) Q c t =
      U.faceIntegrand ν x χ c t := by
  have hw : U.faceWeight ν t.out = U.orbitFaceWeight ν x c t :=
    (U.orbitFaceWeight_mk ν x c t.out).symm.trans (congrArg _ (Quotient.out_eq t))
  unfold HeightBlock.faceTerm faceIntegrand
  congr 2
  exact (U.leviFaceWeight_eq ν t.out).trans hw

theorem localBlock_faceValue :
    (U.localBlock x χ).faceValue R (inside e ρ (C.direction ν).zeros) Q =
      U.faceIntegral ν x χ := by
  unfold HeightBlock.faceValue faceIntegral
  refine Finset.sum_congr rfl fun c _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (U.localBlock_faceTerm ν x χ c))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem quotient_sfinite {B : LieSumData F} [SecondCountableTopology B.G]
    (m : B.Measures) (c : B.C) : SFinite (m.ν c) := by
  have := _root_.Topology.IsOpenQuotientMap.secondCountableTopology
    (leftQuotient_isOpenQuotientMap (stabilizer B.G (B.point c)))
  have := leftQuotient_locallyCompactSpace (stabilizer B.G (B.point c))
  have := (m.compatible c).regular
  infer_instance

theorem local_sfinite (c : (X).C) : SFinite ((U.measures x).ν c) := by
  have : SecondCountableTopology (X).G := rationalPoint_secondCountableTopology F C.G
  exact quotient_sfinite (B := X) (U.measures x) c

theorem locallyConstant_faceIntegrand (c : (X).C) :
    IsLocallyConstant (U.faceIntegrand ν x χ c) := by
  apply locallyConstant_of_open_right _ (K := C.B.integralPoints) C.B.isOpen_integralPoints_localField
  intro g k hk
  unfold faceIntegrand
  rw [orbitFaceWeight_mk, orbitFaceWeight_mk, faceWeight_mul_integral _ _ g k hk]
  refine congrArg (fun z : ℂ => _ * (χ c * (_ * z))) ?_
  let y : RationalLie.Space C.G := (X).point c
  change (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ)) ((g * k)⁻¹ • y) =
    (RationalLie.lattice C.B).indicator (fun _ => (1 : ℂ)) (g⁻¹ • y)
  classical
  rw [mul_inv_rev, mul_smul, Set.indicator_apply, Set.indicator_apply,
    RationalLie.smul_mem_lattice C.B (C.B.integralPoints.inv_mem hk)]

theorem compactSupport_faceIntegrand (c : (X).C) :
    HasCompactSupport (U.faceIntegrand ν x χ c) := by
  let y : RationalLie.Space C.G := (X).point c
  have : T2Space (rationalPoints C.G) := rationalPoint_t2Space F C.G
  have := leftQuotient_t2Space (stabilizer (rationalPoints C.G) y) ((X).closed c)
  have h := RationalLie.compact_orbit_lattice C.B C.smooth y (U.closedOrbit x c)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  intro t ht
  induction t using Quotient.inductionOn with | h g =>
  let a : rationalPoints C.G := g
  change a⁻¹ • y ∈ RationalLie.lattice C.B
  by_contra hn
  apply ht
  unfold faceIntegrand
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  exact Set.indicator_of_notMem hn (fun _ => (1 : ℂ))

theorem integrable_faceIntegrand (c : (X).C) :
    Integrable (U.faceIntegrand ν x χ c) ((U.measures x).ν c) := by
  have := leftQuotient_locallyCompactSpace (stabilizer (X).G ((X).point c))
  have := ((U.measures x).compatible c).regular
  exact (U.locallyConstant_faceIntegrand ν x χ c).continuous.integrable_of_hasCompactSupport
    (U.compactSupport_faceIntegrand ν x χ c)

theorem localBlock_integrable (hr : IsRootSet R)
    (P : Finset (InvariantCut.ambient e ρ)) (hP : P ∈ faces R A) (c : (X).C) :
    Integrable ((U.localBlock x χ).faceTerm R (faceSpace R A P) P c) ((U.measures x).ν c) := by
  obtain ⟨τ, hm, rfl⟩ := C.exists_face_vector e P hP
  rw [(C.direction τ).faceSpace_eq e C.invariantCut hm (Set.subset_univ S) hr, Set.univ_inter]
  exact (U.integrable_faceIntegrand τ x χ c).congr
    (Filter.Eventually.of_forall fun t => (U.localBlock_faceTerm τ x χ c t).symm)

theorem localBlock_admissible (hr : IsRootSet R)
    (hp : ∀ g, IsPositiveOrthogonalSet R A (-(U.chamberHeight (C.chamberEquiv e) g))) :
    (U.localBlock x χ).Admissible R where
  sfinite := U.local_sfinite x
  positive _ t _ := hp t.out
  integrable := U.localBlock_integrable x χ hr

end Langlands.Endoscopy.Weighted.LocalLieFamily
