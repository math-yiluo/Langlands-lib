import Langlands.Covering.CentralCoverPowerSplitting
import Langlands.Global.AdelicIntertwiningStabilizer
import Langlands.Global.AdelicParabolicModulus
import Langlands.Global.EisensteinConstantTerm.Points
import Langlands.GroupScheme.Rational.UnipotentPointPowers
import Langlands.GroupScheme.Rational.UnipotentPointsNilpotent

/-!
# Unipotent lifts through finite central coverings

On the adelic image of a closed unipotent subgroup, a finite central covering
has a unique continuous splitting. It agrees with any given rational splitting
on the intersection with the ambient rational subgroup.
-/

open AlgebraicGeometry CategoryTheory Filter NumberField Topology
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.KazhdanPatterson (PowerMapOpenAtOne)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G U P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}

/-- The lift of a represented closed unipotent subgroup through a finite central
covering, with compatibility on the ambient rational points. -/
def CoverUnipotentLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (U : GroupScheme (Spec (CommRingCat.of F))) (i : U ⟶ G),
    IsClosedSubgroup i → IsUnipotent U → LocallyOfFiniteType U.X.hom →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
      (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      ∃! j : (map F U G i).toMonoidHom.range →* E,
        IsUnipotentLift π σ (map F U G i).toMonoidHom.range j

theorem coverUnipotentLift : CoverUnipotentLiftStatement.{u, v} := by
  intro F _ _ G _ U i hi hU hft E _ _ _ π σ hπ hσ
  let : IsClosedImmersion i.hom.hom.left := hi
  let : IsAffine U.X.left := isAffine_left_of_isClosedSubgroup F i hi
  let hAff : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  let : LocallyOfFiniteType U.X.hom := hft
  let : Group.IsNilpotent (AdelicGroupPoints F U) := isNilpotent_points_of_isUnipotent hU _
  let m := (map F U G i).toMonoidHom
  let e := rangeEquiv F i (isClosedEmbedding_map F U G i).isEmbedding
  have hpow (n : ℕ) (hn : 0 < n) :
      ∃ p : AdelicGroupPoints F U ≃ₜ AdelicGroupPoints F U, ∀ x, p x = x ^ n :=
    hU.exists_powHomeomorph_affinePoints hAff hft (CommAlgCat.of F (AdeleRing (𝓞 F) F)) n hn
  have hbij (n : ℕ) (hn : 0 < n) :
      Function.Bijective (fun x : AdelicGroupPoints F U => x ^ n) := by
    obtain ⟨p, hp⟩ := hpow n hn
    rw [← funext hp]
    exact p.bijective
  have hopen (n : ℕ) (hn : 0 < n) : PowerMapOpenAtOne (AdelicGroupPoints F U) n := by
    obtain ⟨p, hp⟩ := hpow n hn
    simpa only [PowerMapOpenAtOne, funext hp, hp 1, one_pow] using p.map_nhds_eq 1
  obtain ⟨s, hs, huniq⟩ :=
    hπ.existsUnique_lift_of_powers m (map F U G i).continuous hbij hopen
  let j := s.comp e.symm.toMonoidHom
  let ρ := (m.comp (rational F U)).codRestrict (AdelicGroupPoints.rationalSubgroup F G)
    (fun y => ⟨_, (map_rational i y).symm⟩)
  have hF : s.comp (rational F U) = σ.comp ρ := by
    let n := Nat.card π.ker
    let : Finite π.ker := hπ.finite_ker.to_subtype
    have hn : 0 < n := Nat.card_pos
    have hker (z : E) (hz : z ∈ π.ker) : z ^ n = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (π.ker.orderOf_dvd_natCard hz)
    obtain ⟨q, hq⟩ := unipotentPointPowers F U hU hAff hft n hn
    apply MonoidHom.ext
    intro y
    have hy := (hq (CommAlgCat.of F F) y).1
    rw [← hy, map_pow, map_pow]
    exact pow_eq_of_map_eq_of_central_kernel n π hπ.ker_le_center hker
      ((hs.2 _).trans (hσ (ρ (y ≫ q))).symm)
  refine ⟨j, ⟨hs.1.comp e.symm.continuous, ?_, ?_⟩, ?_⟩
  · intro x
    exact (hs.2 _).trans (map_rangeEquiv_symm F i _ x)
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    have hy' : rational F G y ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range i) :=
      hy.symm ▸ x.property
    obtain ⟨z, hz⟩ := (rational_mem_adelicPoints_range_iff hi y).mp hy'
    have hz' : m (rational F U z) = x.val :=
      (map_rational i z).trans ((congrArg (rational F G) hz).trans hy)
    have he : e (rational F U z) = x := Subtype.ext hz'
    have hρ : ρ z = ⟨x, ⟨y, hy⟩⟩ := Subtype.ext hz'
    change s (e.symm x) = _
    rw [← hρ, ← he, e.symm_apply_apply]
    exact DFunLike.congr_fun hF z
  · intro t ht
    have ht' : Continuous (t.comp e.toMonoidHom) ∧ ∀ x, π ((t.comp e.toMonoidHom) x) = m x :=
      ⟨ht.continuous.comp e.continuous, fun x => ht.lift (e x)⟩
    have heq := huniq (t.comp e.toMonoidHom) ht'
    apply MonoidHom.ext
    intro x
    have h := DFunLike.congr_fun heq (e.symm x)
    change t (e (e.symm x)) = s (e.symm x) at h
    rw [e.apply_symm_apply] at h
    exact h

/-- The lift on the adelic image of a parabolic unipotent radical. -/
theorem IsFiniteCentralCovering.existsUnique_parabolicUnipotentLift
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    {p : P ⟶ G} (hp : IsParabolicSubgroup p)
    {i : U ⟶ P} (hi : LeviSubgroup.IsGeometricUnipotentRadical i) :
    ∃! j : parabolicUnipotentImage F p i →* E,
      IsUnipotentLift π σ (parabolicUnipotentImage F p i) j :=
  coverUnipotentLift F G U (i ≫ p) (hi.1.isClosedSubgroup.comp hp.isClosedSubgroup)
    hi.1.isUnipotent (by let := hi.1.smooth; infer_instance) E π σ hπ hσ

end Langlands.Covering.CentralCover
