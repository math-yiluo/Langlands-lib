import Langlands.Global.AdelicStandardNestedLeviParabolic

/-! # Iwasawa coverage in a nested target Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J) (K : Subgroup (AdelicGroupPoints F G))

local notation "M" => fam.M J
local notation "ι" => map F M G (fam.l J ≫ fam.p J)
local notation "KM" => K.comap (ContinuousMonoidHom.toMonoidHom (map F (fam.M J) G (fam.l J ≫ fam.p J)))

attribute [local instance] isClosedImmersion_p

/-- Ambient Iwasawa coverage by the smaller parabolic passes to the inner parabolic
of the target Levi if the inverse image of the compact in that Levi is maximal. -/
def NestedLeviIwasawaCompactStatement : Prop :=
  IsIwasawaCompact (fam.p L) K → IsMaximalCompactSubgroup F M KM →
    IsIwasawaCompact t.p KM

set_option maxHeartbeats 1100000 in
theorem nestedLeviIwasawaCompact : t.NestedLeviIwasawaCompactStatement K := by
  intro hKL hMax
  let outer := map F (fam.P J) G (fam.p J)
  let incl := map F (fam.P L) (fam.P J) t.inclusion
  let sec := map F M (fam.P J) (fam.l J)
  let pr := map F (fam.P J) M t.projection
  let KJ := K.comap outer.toMonoidHom
  let projK := KJ.map pr.toMonoidHom
  have hI (q : AdelicGroupPoints F (fam.P L)) : outer (incl q) = map F (fam.P L) G (fam.p L) q := by
    change map F (fam.P J) G (fam.p J) (map F _ _ t.inclusion q) = _
    rw [← map_comp_apply_of_hom, t.inclusion_comp]
  have hS (m : AdelicGroupPoints F M) : outer (sec m) = ι m := by
    exact (map_comp_apply_of_hom (fam.l J) m).symm
  have hPr (m : AdelicGroupPoints F M) : pr (sec m) = m := by
    change map F (fam.P J) M t.projection (map F _ _ (fam.l J) m) = m
    rw [← map_comp_apply_of_hom, t.section_projection]
    rfl
  have hC : IsCompact (KJ : Set (AdelicGroupPoints F (fam.P J))) :=
    (isClosedEmbedding_map F (fam.P J) G (fam.p J)).isCompact_preimage hKL.isCompact
  have hCPr : IsCompact (projK : Set (AdelicGroupPoints F M)) := hC.image pr.continuous
  have hLe : KM ≤ projK := by
    intro m hm
    refine ⟨sec m, ?_, hPr m⟩
    change outer (sec m) ∈ K
    rw [hS]
    exact hm
  have hPrEq : projK = KM := hMax.2 projK hCPr hLe
  refine ⟨hMax.1, Set.eq_univ_of_forall fun m => ?_⟩
  obtain ⟨q, k, hk, hqk⟩ := hKL.exists_eq (outer (sec m))
  let u := (incl q)⁻¹ * sec m
  have hu : u ∈ KJ := by
    change outer ((incl q)⁻¹ * sec m) ∈ K
    rw [map_mul, map_inv, hI, ← hqk, inv_mul_cancel_left]
    exact hk
  have hPrU : pr u ∈ KM := by
    rw [← hPrEq]
    exact ⟨u, hu, rfl⟩
  have hQ : incl q ∈ (SubgroupFunctor.range t.inclusion).carrier _ := ⟨q, rfl⟩
  rw [t.pullback_eq, SubgroupFunctor.mem_comap] at hQ
  obtain ⟨qM, hqM⟩ := SubgroupFunctor.mem_range.mp hQ
  have hqM' : map F t.P M t.p qM = pr (incl q) := hqM
  have hProd : incl q * u = sec m := mul_inv_cancel_left _ _
  refine ⟨_, ⟨qM, rfl⟩, pr u, hPrU, ?_⟩
  change map F t.P M t.p qM * pr u = m
  rw [hqM', ← map_mul, hProd, hPr]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
