import Langlands.Geometry.Building.ChevalleyRootFieldValues
import Langlands.Geometry.Building.IntegerRootReflections
import Langlands.Geometry.Building.QuasiSplitValuedRankOneCoordinates
import Langlands.Geometry.Building.UnitaryDoubleAffineRootJumps
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics

/-! # Affine jumps in normalized Chevalley root coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.FieldTheory

namespace Langlands.Geometry.Building

/-- The adjusted doubled-root jump set for a unitary quadratic root-field tower. -/
def unitaryDoubleJumpLattice (rootStep baseStep : ℝ) : Set ℝ :=
  if baseStep = rootStep then valueLattice rootStep
  else Set.range (fun n : ℤ => (2 * n + 1) * rootStep)

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)

/-- In a prescribed relative root direction, extended roots are exactly the attained
finite depths of the root group at the chosen point. -/
theorem mem_extendedAffineRoots_iff_exists_value (x : B.Apartment) (a : relativeRoots B.i)
    {ψ : B.Apartment →ᵃ[ℝ] ℝ} (hlin : ψ.linear = rootForm B.i a) :
    ψ ∈ B.apartment.extendedAffineRoots ↔
      ∃ g ∈ B.rootGroup a, x.val a g = (ψ x : WithTop ℝ) := by
  have hinj := Langlands.BruhatTits.SpecialCompact.rootForm_injective_of_split
    B.isMaximalSplitTorus.1.1 B.i
  constructor
  · intro hψ
    rw [← B.reflectionAffineRoots_eq] at hψ
    obtain ⟨b, g, hg, hg1, rfl⟩ := hψ
    have hba := hinj ((B.reflectionFunctional_linear b g).symm.trans hlin)
    subst b
    exact ⟨g, hg, (B.coe_reflectionFunctional_apply hg hg1 x).symm⟩
  · rintro ⟨g, hg, hval⟩
    have hg1 : g ≠ 1 := by
      rintro rfl
      rw [B.val_apply_one] at hval
      exact WithTop.top_ne_coe hval
    have heq : ψ = B.reflectionFunctional a g :=
      AffineMap.ext_linear (hlin.trans rfl)
        ((WithTop.coe_injective ((B.coe_reflectionFunctional_apply hg hg1 x).trans hval)).symm)
    rw [heq, ← B.reflectionAffineRoots_eq]
    exact ⟨a, g, hg, hg1, rfl⟩

variable {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : T.toGrp ⟶ G}
  {s : B.S.toGrp ⟶ T.toGrp}
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)

/-- A normalized root-field chart in a nonmultipliable direction gives the same
value lattice for ordinary and extended affine roots. -/
theorem rootFieldAffineJumps {L : Type u} [Field L] [Algebra k L] [FiniteDimensional k L]
    [Algebra.IsSeparable k L] (a : relativeRoots B.i)
    (R : RootFieldCoordinatesOn B.i j s a L)
    (hNo2 : 2 • (a : characterLattice B.S) ∉ relativeRoots B.i) (x : B.Apartment)
    (hdepth : ∀ t : L, x.val a (R.equiv (Multiplicative.ofAdd t)) =
      henselianSeparableAddValuation v hH L t)
    {ψ : B.Apartment →ᵃ[ℝ] ℝ} (hlin : ψ.linear = rootForm B.i a) :
    (ψ ∈ B.apartment.extendedAffineRoots ↔ ψ x ∈ valueLattice (henselianValueStep hv hH L)) ∧
    (ψ ∈ B.affineRoots ↔ ψ x ∈ valueLattice (henselianValueStep hv hH L)) := by
  rw [← (henselianValueStep_spec hv hH L).2]
  have hext : ψ ∈ B.apartment.extendedAffineRoots ↔
      ψ x ∈ realValueSet (henselianSeparableAddValuation v hH L) := by
    rw [B.mem_extendedAffineRoots_iff_exists_value x a hlin]
    constructor
    · rintro ⟨g, hg, hval⟩
      obtain ⟨t, ht⟩ := R.equiv.surjective ⟨g, hg⟩
      refine ⟨t.toAdd, ?_⟩
      rw [← hdepth]
      change x.val a (R.equiv t) = _
      rw [ht]
      exact hval
    · rintro ⟨t, ht⟩
      exact ⟨R.equiv (Multiplicative.ofAdd t), (R.equiv _).property, (hdepth t).trans ht⟩
  refine ⟨hext, ?_⟩
  rw [RootFieldCoordinates.mem_affineRoots_iff_exists_valuation B.apartment
    B.isMaximalSplitTorus.1.1 a R.toRootFieldCoordinates hNo2 _ x hdepth hlin]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, fun h => WithTop.top_ne_coe (by simpa only [h, AddValuation.map_zero] using ht), ht⟩

variable {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

local notation "bK" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) T
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange bK) G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) j
local notation "Φ" => roots (T := T_K) (G := G_K) j_K
local notation "F" => rootOrbitField k K j

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

/-- With normalized unitary depths in the actual quadratic root fields, the
trace-one shift gives the three Chevalley jump sets. -/
theorem unitaryRootAffineJumps (beta gamma : Φ)
    [Algebra (F gamma) (F beta)] [IsScalarTower (F gamma) (F beta) K] [IsScalarTower k (F gamma) (F beta)]
    [Algebra.IsQuadraticExtension (F gamma) (F beta)] [Algebra.IsSeparable (F gamma) (F beta)]
    (a : relativeRoots B.i) (h2a : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i)
    (R : RootUnitaryCoordinatesOn B.i j s a (F gamma) (F beta)) (x : B.Apartment)
    (hdepth : ∀ p, x.val a (R.equiv p) =
      SU3Root.Parameters.depthA (henselianSeparableAddValuation v hH (F beta)) p) :
    (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i a →
      (ψ ∈ B.apartment.extendedAffineRoots ↔
        ψ x - rootFieldMu j hH beta gamma / 2 ∈ valueLattice (henselianValueStep hv hH (F beta) / 2)) ∧
      (ψ ∈ B.affineRoots ↔
        ψ x - rootFieldMu j hH beta gamma / 2 ∈ valueLattice (henselianValueStep hv hH (F beta)))) ∧
    (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i ⟨2 • a.val, h2a⟩ →
      (ψ ∈ B.affineRoots ↔ ψ x - rootFieldMu j hH beta gamma ∈
        unitaryDoubleJumpLattice
          (henselianValueStep hv hH (F beta)) (henselianValueStep hv hH (F gamma)))) := by
  let R' := R.toRootUnitaryCoordinates
  let w := henselianSeparableAddValuation v hH (F beta)
  let m := SU3Root.mu (F gamma) (F beta) w
  obtain ⟨hext, hquot, hdbl⟩ := quadraticChevalleyJumps_rootOrbitFields j hH hv beta gamma
  have hno4 : 2 • (2 • (a : characterLattice B.S)) ∉ relativeRoots B.i := by
    intro h4
    rw [← mul_smul] at h4
    have hR := ArthurRelative.hasRelativeRootSystem B.isConnectedReductive B.isMaximalSplitTorus
    rcases hR.eq_one_or_two_of_nsmul_mem a.property h4 with h | h <;> omega
  rw [rootFieldMu_eq_quadraticMu j hH beta gamma]
  constructor
  · intro ψ hlin
    have hcancel : ψ x - m / 2 + m / 2 = ψ x := sub_add_cancel _ _
    rw [← hext, ← hquot]
    refine ⟨?_, ?_⟩
    · rw [B.mem_extendedAffineRoots_iff_exists_value x a hlin]
      change (∃ g ∈ B.rootGroup a, x.val a g = (ψ x : WithTop ℝ)) ↔
        ∃ p : SU3Root.rationalParameters (F gamma) (F beta),
          SU3Root.Parameters.depthA w p = ((ψ x - m / 2 + m / 2 : ℝ) : WithTop ℝ)
      rw [hcancel]
      constructor
      · rintro ⟨g, hg, hval⟩
        obtain ⟨p, hp⟩ := R.equiv.surjective ⟨g, hg⟩
        exact ⟨p, (hdepth p).symm.trans (by rwa [hp])⟩
      · rintro ⟨p, hp⟩
        exact ⟨R.equiv p, (R.equiv p).property, (hdepth p).trans hp⟩
    · rw [RootUnitaryCoordinates.mem_affineRoots_iff_coordinateDepthJump B.apartment
        B.isMaximalSplitTorus.1.1 a R' h2a w x hdepth hlin]
      change _ ↔ ψ x - m / 2 + m / 2 ∈ SU3Root.Parameters.quotientJumpValues w
      rw [hcancel]
      rfl
  · intro ψ hlin
    unfold unitaryDoubleJumpLattice
    rw [RootUnitaryCoordinates.mem_affineRoots_double_iff_centralDepthJump B.apartment
      B.isMaximalSplitTorus.1.1 a R' h2a hno4 w x hdepth hlin, ← hdbl]
    change ψ x ∈ SU3Root.Parameters.centralJumpValues w ↔
      ψ x - m + m ∈ SU3Root.Parameters.centralJumpValues w
    rw [sub_add_cancel]

end Langlands.Geometry.Building.IntegerValuationBuildingData
