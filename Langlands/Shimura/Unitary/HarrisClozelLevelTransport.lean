import Langlands.Shimura.Unitary.HarrisClozelLevelAction
import Langlands.Representation.CuspidalSupport.GroupTransport

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal LevelHecke

variable {G H : Type*} [Group G] [Group H] {K : Subgroup G} {L : Subgroup H}
  (e : G ≃* H) (he : ∀ g, g ∈ K ↔ e g ∈ L)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ H V} {τ : Representation ℂ G W} (f : Representation.Equiv (π.comp e.toMonoidHom) τ)

include he in
theorem levelFixed_eq (π : Representation ℂ H V) :
    fixedVectors (π.comp e.toMonoidHom) K = fixedVectors π L := by
  rw [fixedVectors_comp_mulEquiv]
  have h : K.comap e.symm.toMonoidHom = L := by
    ext x
    change e.symm x ∈ K ↔ _
    rw [he, e.apply_symm_apply]
  rw [h]

/-- Fixed-space equivalence in the direction from a chart model to the original group. -/
def levelFixedEquiv : fixedVectors π L ≃ₗ[ℂ] fixedVectors τ K :=
  (LinearEquiv.ofEq _ _ (levelFixed_eq e he π).symm).trans (fixedVectorsEquiv f K)

include f he in
theorem levelFixed_ne_bot_iff : fixedVectors τ K ≠ ⊥ ↔ fixedVectors π L ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (levelFixedEquiv e he f).symm.toEquiv.nontrivial_congr

private def levelCosets : G ⧸ K ≃ H ⧸ L :=
  Quotient.congr e.toEquiv fun g h => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, he, map_mul, map_inv]
    rfl

private theorem smul_val {M : Type*} [Group M] {J : Subgroup M}
    {ρ : Representation ℂ M V} (a : LevelHeckeAlgebra ℂ J) (v : fixedVectors ρ J) :
    (↑(a • v) : V) = a.1.sum (fun q b => b • cosetVector ρ v q) := by
  change Finsupp.linearCombination ℂ (cosetVector ρ v) a.1 = _
  rw [Finsupp.linearCombination_apply]

/-- Pointwise agreement of the two rational tests in the chart gives equality of
the corresponding actions after identifying the fixed spaces. -/
theorem levelFixedEquiv_action (a : LevelHeckeAlgebra ℚ K) (b : LevelHeckeAlgebra ℚ L)
    (hab : ∀ g, complexHeckeFunction a g = complexHeckeFunction b (e g))
    (v : fixedVectors π L) :
    changeCoefficientRing K (algebraMap ℚ ℂ) a • levelFixedEquiv e he f v =
      levelFixedEquiv e he f (changeCoefficientRing L (algebraMap ℚ ℂ) b • v) := by
  let A := changeCoefficientRing K (algebraMap ℚ ℂ) a
  let B := changeCoefficientRing L (algebraMap ℚ ℂ) b
  let d := levelCosets e he
  have hd (q : G ⧸ K) : A.1 q = B.1 (d q) := by
    induction q using QuotientGroup.induction_on with
    | H g => exact hab g
  apply Subtype.ext
  change (↑(A • levelFixedEquiv e he f v) : W) = f.toLinearEquiv (↑(B • v) : V)
  rw [smul_val, smul_val, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_equiv d ?_ ?_
  · intro q
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hd]
  · intro q _
    rw [map_smul, hd]
    apply congrArg (fun w : W => B.1 (d q) • w)
    induction q using QuotientGroup.induction_on with
    | H g => exact (LinearMap.congr_fun (f.toIntertwiningMap.isIntertwining' g) v).symm

include f he in
theorem levelScalar_iff (a : LevelHeckeAlgebra ℚ K) (b : LevelHeckeAlgebra ℚ L)
    (hab : ∀ g, complexHeckeFunction a g = complexHeckeFunction b (e g)) (z : ℂ) :
    (∀ v : fixedVectors τ K, changeCoefficientRing K (algebraMap ℚ ℂ) a • v = z • v) ↔
    (∀ v : fixedVectors π L, changeCoefficientRing L (algebraMap ℚ ℂ) b • v = z • v) := by
  constructor
  · intro h v
    apply (levelFixedEquiv e he f).injective
    rw [← levelFixedEquiv_action e he f a b hab, h, map_smul]
  · intro h v
    obtain ⟨x, rfl⟩ := (levelFixedEquiv e he f).surjective v
    rw [levelFixedEquiv_action e he f a b hab, h, map_smul]

open Langlands.Automorphic Langlands.Correspondence Langlands.Global
open UnitaryFundamentalLemma

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable {F : Type} [Field F] [NumberField F] {w : Global.FinitePlace F} {r : ℕ}
  (S : LocalRealization F (r + 1) w)

local notation "P" => CompletionPadic.padicField w

/-- The standard scalar criterion in any splitting chart matching the levels and
carrying the given representation to the local automorphic realization. -/
theorem levelScalar_iff_standard (s : G ≃* FiniteLocalGL F (r + 1) w)
    (hs : ∀ g, g ∈ K ↔ s g ∈ sphericalSubgroup P r)
    (u : Representation.Equiv (S.representation.comp s.toMonoidHom) τ)
    (a : LevelHeckeAlgebra ℚ K) (i : Fin (r + 2))
    (ha : ∀ g, complexHeckeFunction a g = Unramified.standardHeckeElement P r i (s g)) (z : ℂ) :
    (∀ v : fixedVectors τ K, changeCoefficientRing K (algebraMap ℚ ℂ) a • v = z • v) ↔
    (∀ v : S.SphericalVectors, S.standardHeckeOperator i v = z • v) := by
  have hab (g : G) : complexHeckeFunction a g =
      complexHeckeFunction (rationalStandardHecke P r i) (s g) :=
    (ha g).trans (rationalStandardHecke_apply P r i (s g)).symm
  refine (levelScalar_iff s hs u a _ hab z).trans (forall_congr' fun v => ?_)
  exact iff_of_eq (congrArg (fun y : S.SphericalVectors => y = z • v)
    (standardHeckeOperator_eq_level S i v).symm)

end Langlands.Shimura.HarrisClozel
