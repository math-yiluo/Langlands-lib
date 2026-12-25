import Langlands.Stabilization.Geometric.CentralUnitWeight
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.GroupScheme.CorepresentedComultiplication

/-! # Invariant descent along a rational central section -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

open GroupScheme Global Global.AdelicGroupPoints Descent

theorem centralUnitWeight : CentralUnitWeightStatement.{u} := by
  intro F _ _ G hG Z i hi z
  let x := rationalPoints.map i z
  have htop : G.pointCentralizer x = ⊤ := by
    ext T y
    rw [G.mem_pointCentralizer]
    refine iff_of_true ?_ (Subgroup.mem_top _)
    change y * (toUnit T ≫ z ≫ i.hom.hom) = (toUnit T ≫ z ≫ i.hom.hom) * y
    rw [← Category.assoc]
    exact (commute_of_mem_center (hi T (toUnit T ≫ z)) y).symm.eq
  have hrep : (G.pointCentralizer x).IsRepresentedBy (𝟙 G) :=
    ⟨inferInstance, (SubgroupFunctor.range_id G).trans htop.symm⟩
  have hc := ConnectedCentralizer.reductive hG x hrep hG
  have hn := ConnectedCentralizer.neutral_represents hG x hc
  let e := hn.isoOfIsRepresentedBy hrep
  have he : e.hom = neutralι hG x := by
    simpa only [Category.comp_id] using hn.isoOfIsRepresentedBy_hom_comp hrep
  have hiso : IsIso (neutralι hG x) := he ▸ e.isIso_hom
  have hell : IsElliptic hG x := by
    intro ν hν
    rw [← he]
    exact hν.comp_iso e
  obtain ⟨hr, hs⟩ := ConnectedCentralizer.component_card hG x hc
  refine ⟨hrep, hiso, hell, hr, hs, ?_, ?_⟩
  · intro H
    have : Subsingleton (RationalComponents hG x) := (Nat.card_eq_one_iff_unique.mp hr).1
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  · intro S K
    have hconj (g : AdelicGroupPoints F G) : ConjugatesOutside S K x g ↔
        z ∈ centralUnits S i K := by
      have h (v : Place F) := Subgroup.mem_center_iff.mp (localSection_central hi z v)
        (atPlace F G v g)
      change (∀ v ∉ S, atPlace F G v g * localSection x v * (atPlace F G v g)⁻¹ ∈ K v) ↔
        ∀ v ∉ S, localSection x v ∈ K v
      simp only [x, h, mul_inv_cancel_right]
    have hiff : (IsElliptic hG x ∧ ∃ g, ConjugatesOutside S K x g) ↔
        z ∈ centralUnits S i K :=
      ⟨fun ⟨_, g, hg⟩ => (hconj g).mp hg, fun hz => ⟨hell, 1, (hconj 1).mpr hz⟩⟩
    change invariantWeight hG S K x = _
    simp only [invariantWeight, hiff]

end Langlands.Stabilization.Geometric
