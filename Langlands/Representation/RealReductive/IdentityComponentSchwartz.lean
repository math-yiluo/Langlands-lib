import Langlands.Representation.RealReductive.IdentityComponentSpherical
import Langlands.Representation.RealReductive.IdentityComponentParabolic
import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup
open scoped ContDiff
open private isClosed_zeroToUnits_range from Langlands.Representation.RealReductive.Schwartz

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => RealReductiveGroup.identityComponent R

/-- For an inner type group equal to its norm-one subgroup the identity component
also equals its own norm-one subgroup. -/
theorem identityComponent_zeroGroup_eq_top (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) :
    (S).zeroGroup = ⊤ := by
  have hs : (S).lieSplitComponent = ⊥ := by
    apply eq_bot_iff.mpr
    intro X hX
    apply (Submodule.mem_bot ℝ).mpr
    apply R.identityComponentLieEquiv.injective
    rw [map_zero]
    apply R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hI _ (by rw [h₀]; trivial)
    rw [mem_lieSplitComponent, R.identityComponentLieEquiv_mem_center_iff]
    exact ((S).mem_lieSplitComponent).mp hX
  refine eq_top_iff.mpr fun g _ =>
    (S).connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot hs ?_
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  change g ∈ connectedComponent (1 : H)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

variable (h₀ : R.zeroGroup = ⊤)

/-- Inclusion of the norm-one group of the identity component in the full group. -/
def identityComponentZeroInclusion (h₀ : R.zeroGroup = ⊤) : (S).zeroGroup →* R.zeroGroup where
  toFun g := ⟨((g : H) : G), by rw [h₀]; trivial⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Inclusion in exponential coordinates. -/
def identityComponentZeroLieInclusion (h₀ : R.zeroGroup = ⊤) : (S).zeroGroupLieAlgebra →ₗ[ℝ] R.zeroGroupLieAlgebra :=
  Submodule.inclusion fun X hX => (mem_lieSubmodule (isClosed_zeroToUnits_range R)).mpr fun t => by
    obtain ⟨g, hg⟩ := (mem_lieSubmodule (isClosed_zeroToUnits_range (S))).mp hX t
    exact ⟨R.identityComponentZeroInclusion h₀ g, hg⟩

local notation "ι" => identityComponentZeroInclusion R h₀
local notation "E" => identityComponentZeroLieInclusion R h₀

theorem identityComponentZeroInclusion_exp (X : (S).zeroGroupLieAlgebra) :
    ι ((S).zeroGroupExp X) = R.zeroGroupExp (E X) := by
  apply Subtype.ext
  apply R.toUnits_injective
  change (S).toUnits ((S).zeroGroupExp X : H) = R.toUnits (R.zeroGroupExp (E X) : G)
  exact (congrArg Subtype.val ((S).zeroRangeEquiv_zeroGroupExp X)).trans
    (congrArg Subtype.val (R.zeroRangeEquiv_zeroGroupExp (E X))).symm

theorem mixedInvariantDerivative_identityComponent (f : R.zeroGroup → ℂ)
    (l r : List (S).zeroGroupLieAlgebra) :
    (S).mixedInvariantDerivative l r (fun x => f (ι x)) =
      fun x => R.mixedInvariantDerivative (l.map E) (r.map E) f (ι x) := by
  unfold mixedInvariantDerivative
  induction l with
  | cons X l ih =>
    funext x
    simp only [List.foldr_cons, List.map_cons, ih, leftInvariantDerivative,
      map_mul, identityComponentZeroInclusion_exp, map_smul]
  | nil =>
    simp only [List.foldr_nil, List.map_nil]
    induction r with
    | nil => rfl
    | cons X r ih =>
      funext x
      simp only [List.foldr_cons, List.map_cons, ih, rightInvariantDerivative,
        map_mul, identityComponentZeroInclusion_exp, map_smul]

variable {R} in
theorem schwartzSpace.identityComponent {d : R.IwasawaCoordinates} {f : R.zeroGroup → ℂ}
    (hf : schwartzSpace d f) (e : (S).IwasawaCoordinates) :
    schwartzSpace e (fun x => f (ι x)) := by
  refine ⟨fun g => ?_, fun l r s hs => ?_⟩
  · have hc : ContDiffAt ℝ ∞ (E) 0 := (E).toContinuousLinearMap.contDiff.contDiffAt
    have he := hf.1 (ι g)
    rw [← map_zero (E)] at he
    simpa only [Function.comp_def, map_mul, identityComponentZeroInclusion_exp] using
      he.comp (0 : (S).zeroGroupLieAlgebra) hc
  refine lt_of_le_of_lt ?_ (hf.2 (l.map E) (r.map E) s hs)
  rw [schwartzDerivativeSeminorm, mixedInvariantDerivative_identityComponent]
  apply iSup_le
  intro x
  refine le_trans ?_ (HarishChandraSchwartz.enorm_mul_weight_le_nu
    (Ξ := fun g : R.zeroGroup => sphericalXi d (g : G))
    (σ := fun g : R.zeroGroup => R.cartanLength (g : G)) (r := s)
    (R.mixedInvariantDerivative (l.map E) (r.map E) f) (ι x))
  dsimp only [HarishChandraSchwartz.weight]
  rw [← R.sphericalXi_identityComponent d e, ← R.cartanLength_identityComponent]
  exact le_rfl

variable {R} in
/-- Restrict a full group cusp form to the identity component. -/
theorem IsFullGroupCuspForm.identityComponent {f : G → ℂ} (hf : R.IsFullGroupCuspForm f)
    (hI : R.IsInnerType) : (S).IsFullGroupCuspForm (fun g => f (g : G)) := by
  obtain ⟨d, hd⟩ := hf.2.1
  obtain ⟨e⟩ := (S).nonempty_iwasawaCoordinates
  exact ⟨R.identityComponent_zeroGroup_eq_top hI hf.1, ⟨e, hd.identityComponent hf.1 e⟩,
    fun P => hf.identityComponent_constantTerm P⟩

end Langlands.RealReductive.RealReductiveGroup
