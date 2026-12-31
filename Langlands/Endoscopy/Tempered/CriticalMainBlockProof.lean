import Langlands.Endoscopy.Tempered.CriticalMainBlockStatement
import Langlands.Stabilization.Global.HeckeJointCharacters

/-! # Transport of a single-block vector to arbitrary joint displays -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Analysis Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Spectral
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization.Global HeckeSpectrum

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n α β

/-- The displayed fixed vector and the block vector have the same local
eigenvalues off a finite set, via the Hecke character at a common refinement. -/
theorem BlockVectors.discreteBlocks
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {C : CuspidalData.{B}} {N : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} {H : HeckeLevi X A κ} {Φ : HeckeParameter X K C N}
    (hb : BlockVectors H Φ) {V : Finset (FinitePlace F)} (J : HeckeJoint X V) :
    H.DiscreteBlocks Φ J := by
  rintro a ⟨_, W, hw, _⟩
  obtain ⟨x, hx, hx0, hxK, -⟩ := hw.2.1
  obtain ⟨b, S, y, hdeg, hy, hy0, hyK, hpoly⟩ := hb W hw.1
  let L := AdelicLevels.ofOutside X.U.K X.U.compact J.K J.level
  obtain ⟨T, hT⟩ := OutsideAlgebra.exists_sphericalOff L H.inductionData.hG
  let D := (V ∪ S) ∪ T
  have i : V ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have j : S ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hc := OutsideAlgebra.commutative L D
    (OutsideAlgebra.SphericalOff.mono _ hT Finset.subset_union_right)
  have hiso : ∀ g x y, ⟪H.B.action g x, H.B.action g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    let U : _ →ₗᵢ[ℂ] _ := ⟨H.B.action g, H.B.norm_action g⟩
    exact U.inner_map_map x y
  have hclosed : IsClosed (awayPoints F X.G D : Set (AdelicGroupPoints F X.G)) := by
    rw [← awaySubgroup_eq_awayPoints]
    exact isClosed_awaySubgroup _ _ _
  let : LocallyCompactSpace (awayPoints F X.G D) := hclosed.locallyCompactSpace
  obtain ⟨χ, hχ⟩ := exists_awayCharacter (awayPoints F X.G D) Measure.haar (L.away D)
    H.B.action hiso (awayPoints_generates D) hc hw.1 (by
      rw [L.away_eq]
      exact ⟨x, hx, hx0, fun k hk => hxK k (outside_antitone X.U.K i hk)⟩)
  have hs := (hasSphericalCharacter_iff_away _ (L.away D) H.B.action χ W).mpr hχ
  rw [L.away_eq] at hs
  refine ⟨b, hdeg, ?_⟩
  have ho : ∀ᶠ p in cofinite, p ∉ D := D.finite_toSet.compl_mem_cofinite
  filter_upwards [hpoly, ho] with p hp hD
  intro hv w
  have good := fun h => hv ((J.family a).val.good h)
  obtain ⟨z, hz, hblock⟩ := hp good
  have he : (J.family a).val.value p hv = z := by
    apply X.U.separates p good
    funext g
    obtain ⟨s, ht⟩ := exists_isDoubleCosetTransversal (X.U.K p).toSubgroup ⊤ (X.U.K p).toSubgroup
      (X.U.compact p) (X.U.K p).isOpen (by rw [top_inf_eq]) (Subgroup.mem_top g)
    rw [← J.satake a p hv g, atOnePlace_eq_ofPlace]
    have h := hs _ (ofPlace_mem_away hD g) _ (X.U.transversal_ofPlace hD ht)
    exact (smul_left_injective ℂ hx0 ((hw.2.2.2 _ (ofPlace_mem_away hv g) _
      (X.U.transversal_ofPlace hv ht) x hx hxK).symm.trans
      (h x hx (fun k hk => hxK k (outside_antitone X.U.K i hk))))).trans
        (smul_left_injective ℂ hy0 ((h y hy (fun k hk => hyK k (outside_antitone X.U.K j hk))).symm.trans
          (hz g s ht)))
  exact ⟨(hblock w).1, fun z' hz' => (hblock w).2 z' (hz'.trans he)⟩

theorem criticalMainBlock :
    CriticalMainBlockStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,α,β} := by
  intro P E assembled deg X _ _ Φ A _ _ _ _ _ κ H hb hr φ V J
  have hn : 1 < φ.val.val.card := by
    change 1 < E.setting.seed.card
    rw [E.seed]
    obtain ⟨j, hj⟩ := E.L.repeated
    exact lt_of_lt_of_le (by rwa [assembled.mult]) (Multiset.count_le_card (E.simple.entry j) _)
  have hd := hb.discreteBlocks J
  exact ⟨hd, H.empty_of_nonsimple Φ J hr.separatesBlocks hd φ hn.ne',
    H.main_sum_zero Φ J hr.separatesBlocks hd φ hn.ne'⟩

end Langlands.Endoscopy.Tempered
