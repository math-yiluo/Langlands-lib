import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelGaloisTower
import Langlands.Shimura.RestrictedLevelNormalInvariants
import Langlands.Shimura.ContinuousOrbitGaloisAction

/-! # Admissibility and continuity of towers over sufficiently small levels

For a level-trivial presheaf `F` of modules with an action of `Γ` on the sufficiently small
levels of an algebra with involution, satisfying the fixed-vector comparison, the tower
`towerAction F hF` is admissible as soon as every level is a finite module over a noetherian
ring, and, for `Γ` an absolute Galois group and coefficients in a topological field, the Galois
action on the vectors fixed by any compact open subgroup has continuous orbits as soon as it has
at every level. See `HarrisTaylorCMSmallLevelTowerAdmissible.md`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.SmallLevelGaloisTower

open CompactOpenLevel RestrictedLevelColimit LevelHecke
open Langlands.Shimura.ContinuousGaloisAction (HasContinuousOrbits)

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}

/-- Every open subgroup of `G(A_f)` contains the ordinary level `inverseOpposite U` of some
sufficiently small level `U`. -/
theorem exists_inverseOpposite_le [Nonempty σ.SmallLevelCategory]
    (J : Subgroup σ.FiniteAdelicPoints) (hJ : IsOpen (J : Set σ.FiniteAdelicPoints)) :
    ∃ U : σ.SmallLevelCategory, (inverseOpposite U.obj).subgroup ≤ J := by
  let U₀ : σ.SmallLevelCategory := Classical.arbitrary _
  let e := inverseOppositeContinuousEquiv (G := σ.FiniteAdelicPoints)
  let J' : Subgroup σ.FiniteAdelicPointsᵐᵒᵖ := J.comap e.symm.toMulEquiv.toMonoidHom
  have hJ' : IsOpen (J' : Set σ.FiniteAdelicPointsᵐᵒᵖ) := hJ.preimage e.symm.continuous
  refine ⟨⟨U₀.obj.normalCoreIn J' hJ',
    IsDownwardClosed.of_le (U₀.obj.normalCoreIn_le_self hJ') U₀.property⟩, fun g hg => ?_⟩
  have h := U₀.obj.normalCoreIn_le hJ' ((mem_inverseOpposite _ g).mp hg)
  change e.symm (MulOpposite.op g⁻¹) ∈ J at h
  have he : e.symm (MulOpposite.op g⁻¹) = g := by
    change (MulEquiv.inv' σ.FiniteAdelicPoints).symm (MulOpposite.op g⁻¹) = g
    simp
  rwa [he] at h

/-- Vectors fixed by a subgroup are fixed by any smaller subgroup. -/
theorem fixedVectors_le_of_le {R V G : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (ρ : Representation R G V) {K J : Subgroup G} (hKJ : K ≤ J) :
    fixedVectors ρ J ≤ fixedVectors ρ K :=
  fun _ hv k => hv ⟨k, hKJ k.2⟩

variable {R : Type} [CommRing R] {Γ : Type} [Monoid Γ]
  (F : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} R) Γ) (hF : IsLevelTrivial F)

/-- Under the fixed-vector comparison, level `U` is linearly isomorphic to the vectors of the
tower fixed by the ordinary level `inverseOpposite U`; the map is `x ↦ ι U x`. -/
def towerFixedLegEquiv (hfix : TowerFixedVectorComparison F) (U : σ.SmallLevelCategory) :
    (F.obj (op U)).V ≃ₗ[R]
      fixedVectors (towerAction F hF).V.representation (inverseOpposite U.obj).subgroup :=
  ((Action.forget (ModuleCat.{0} R) Γ).mapIso (towerFixedLegIso F hF hfix U)).toLinearEquiv

@[simp] theorem towerFixedLegEquiv_apply_coe (hfix : TowerFixedVectorComparison F)
    (U : σ.SmallLevelCategory) (x : (F.obj (op U)).V) :
    (towerFixedLegEquiv F hF hfix U x : (towerAction F hF).V) =
      (ι (F ⋙ Action.forget (ModuleCat.{0} R) Γ) U).hom x := rfl

/-- Under the fixed-vector comparison, the tower is admissible when every level is a finite
module over a noetherian ring. -/
theorem isAdmissible_towerAction [IsNoetherianRing R] [Nonempty σ.SmallLevelCategory]
    (hfix : TowerFixedVectorComparison F) (hfin : ∀ U, Module.Finite R (F.obj (op U)).V) :
    Langlands.IsAdmissible (towerAction F hF).V.representation := by
  refine ⟨(towerAction F hF).V.isSmooth, fun J => ?_⟩
  obtain ⟨U, hU⟩ := exists_inverseOpposite_le J.toSubgroup J.isOpen
  have := hfin U
  have : Module.Finite R
      (fixedVectors (towerAction F hF).V.representation (inverseOpposite U.obj).subgroup) :=
    Module.Finite.equiv (towerFixedLegEquiv F hF hfix U)
  exact Module.Finite.of_injective
    (Submodule.inclusion (fixedVectors_le_of_le (towerAction F hF).V.representation hU))
    (Submodule.inclusion_injective _)

/-- Under the fixed-vector comparison, the Galois action on the vectors of the tower fixed by any
compact open subgroup has continuous orbits for the module topology, when it has at every
level. -/
theorem hasContinuousOrbits_towerCompactOpenFixedVectors {k : Type} [Field k] {L : Type} [Field L]
    [TopologicalSpace L] [Nonempty σ.SmallLevelCategory]
    (F : σ.SmallLevelCategoryᵒᵖ ⥤ Action (ModuleCat.{0} L) (Field.absoluteGaloisGroup k))
    (hF : IsLevelTrivial F) (hfix : TowerFixedVectorComparison F)
    (hcont : ∀ U, HasContinuousOrbits (F.obj (op U)))
    (J : CompactOpenLevel σ.FiniteAdelicPoints) :
    HasContinuousOrbits
      ((fixedVectorsActionFunctor L (Field.absoluteGaloisGroup k) J.subgroup).obj
        (towerAction F hF)) := by
  obtain ⟨U, hU⟩ := exists_inverseOpposite_le J.subgroup J.openSubgroup.isOpen
  let A := towerAction F hF
  let M := (fixedVectorsActionFunctor L (Field.absoluteGaloisGroup k) J.subgroup).obj A
  let i := Submodule.inclusion (fixedVectors_le_of_le A.V.representation hU)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective i
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let e := towerFixedLegEquiv F hF hfix U
  unfold HasContinuousOrbits
  intro x
  let _ : TopologicalSpace (F.obj (op U)).V := moduleTopology L _
  have : IsModuleTopology L (F.obj (op U)).V := ⟨rfl⟩
  let _ : TopologicalSpace M.V := moduleTopology L M.V
  have : IsModuleTopology L M.V := ⟨rfl⟩
  have : ContinuousAdd M.V := IsModuleTopology.toContinuousAdd L M.V
  let φ : (F.obj (op U)).V →ₗ[L] M.V := p.comp e.toLinearMap
  have key : ∀ γ : Field.absoluteGaloisGroup k,
      (M.ρ γ).asHom.hom x = φ (((F.obj (op U)).ρ γ).asHom.hom (e.symm (i x))) := by
    intro γ
    have h2 : i ((M.ρ γ).asHom.hom x) = e (((F.obj (op U)).ρ γ).asHom.hom (e.symm (i x))) := by
      apply Subtype.ext
      rw [towerFixedLegEquiv_apply_coe, ← towerAction_ρ_ι_apply, ← towerFixedLegEquiv_apply_coe F hF hfix,
        LinearEquiv.apply_symm_apply]
      rfl
    change _ = p (e _)
    rw [← h2]
    exact (LinearMap.congr_fun hp _).symm
  have hcU := hcont U (e.symm (i x))
  refine (continuous_congr key).mpr ?_
  exact (IsModuleTopology.continuous_of_linearMap φ).comp hcU

end Langlands.Shimura.SmallLevelGaloisTower
