import Langlands.Representation.CuspidalInduction.ResidueLimit
import Langlands.Group.SplitTitsSylow
import Langlands.GroupScheme.Rational.RelativeTitsSystemProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.QuasiSplitCentralizerTorus
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Rational.FiniteFieldQuasiSplit

/-! A normal p-subgroup is contained in each generic contracting group.
Use the two opposite choices for the same split torus. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.Residue
open Langlands Langlands.GroupScheme
universe u
variable {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (H : Subgroup (rationalPoints G)) [H.Normal] (pH : IsPGroup (ringChar k) H)

include hG pH
theorem normal_in_contracting {A : CommGroupScheme (Spec (CommRingCat.of k))}
    {a : A.toGrp ⟶ G} (ha : IsMaximalSplitTorus a)
    {C : GroupScheme (Spec (CommRingCat.of k))} {c : C ⟶ G}
    (hc : (torusCentralizer a).IsRepresentedBy c) (closed : IsClosedSubgroup c) (torus : IsTorus C)
    (v : cocharacterLattice A) (hv : haveI := hG.isAffineHom; IsGenericCocharacter a v) :
    H ≤ RationalPoint.unipotent (CommGroupScheme.groupHom v ≫ a) := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : Mono a.hom.hom.left := ha.isSplitSubtorus.mono
  let _ : Finite (rationalPoints G) := finite_points hG
  let _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let χ := CommGroupScheme.groupHom v ≫ a
  have z : Dynamic.centralizer χ = torusCentralizer a := genericCentralizer k G hG A a ha v hv
  have rep : (Dynamic.centralizer χ).IsRepresentedBy c := z.symm ▸ hc
  have b : standardParabolicPoints a v ∅ = RationalPoint.parabolic χ := by
    change (standardParabolic a v ∅).carrier _ = _
    rw [(standardParabolicEndpoints k G hG A a ha v hv).1]
  have tits := (relativeTitsSystem k G hG A a ha v hv).isTitsSystem
  rw [b] at tits
  have sub := RationalPoint.unipotent_le_parabolic χ
  have norm := (Subgroup.normal_subgroupOf_iff_le_normalizer sub).mp
    (RationalPoint.unipotent_normal χ)
  let split : ∀ x ∈ RationalPoint.parabolic χ, ∃ u ∈ RationalPoint.unipotent χ,
      ∃ t : normalizerPoints a,
        QuotientGroup.mk' ((centralizerPoints a).subgroupOf (normalizerPoints a)) t = 1 ∧
          x = u * t := by
    intro x hx
    obtain ⟨⟨u,m⟩,⟨hu,hm,eq⟩,_⟩ := RationalPoint.existsUnique_unipotent_mul_levi χ hx
    have mem : m ∈ centralizerPoints a := by
      rw [← torusCentralizer_carrier_base a,← z]
      exact hm
    let t : normalizerPoints a := ⟨m,centralizerPoints_le_normalizerPoints a mem⟩
    refine ⟨u,hu,t,?_,eq⟩
    change t ∈ (QuotientGroup.mk' ((centralizerPoints a).subgroupOf (normalizerPoints a))).ker
    rw [QuotientGroup.ker_mk']
    exact mem
  exact pH.le_sylow_of_normal (tits.sylowOfSplit sub norm split (contracting_pGroup χ _)
    (limit_trivial χ _ rep closed torus))

theorem normal_trivial : H = ⊥ := by
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨A,a,ha,C,c,hc,closed,torus⟩ :=
    (finiteFieldQuasiSplit k G hG).exists_maximalSplitTorus_with_torusCentralizer
      dynamicCentralizerReductive parabolicDynamic
  obtain ⟨v,hv⟩ := ha.isSplitSubtorus.1.exists_genericCocharacter a
  have neg : IsGenericCocharacter a (-v) :=
    fun b hb => by rw [map_neg]; exact neg_ne_zero.mpr (hv b hb)
  have up := normal_in_contracting hG H pH ha hc closed torus v hv
  have down := normal_in_contracting hG H pH ha hc closed torus (-v) neg
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at down
  exact eq_bot_iff.mpr fun _ hx =>
    Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic _ (down hx)
      (RationalPoint.unipotent_le_parabolic _ (up hx))

end CuspidalInduction.Residue
