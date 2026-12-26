import Langlands.Stabilization.Local.WeightedCharacters.GlobalTransfer
import Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansionProof
import Langlands.Stabilization.Local.WeightedCharacters.LeviCoefficientProof
import Langlands.Stabilization.Local.WeightedCharacters.UnramifiedProof
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalTransferProof

/-! # Transfer through the global Levi expansion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter GlobalWeights Classical Finset
open TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open scoped _root_.Topology

universe u v w e x t r k b i a g c d y n p q

private lemma lower_weight {W : Type w} [Group W] [TopologicalSpace W]
    {M L : Elliptic W} {index : ℕ} (h : LowerCoordinates M L index) :
    L.weight M = (index : ℂ)⁻¹ := by
  obtain ⟨ι, hi, hc, hg, ho, hs, he⟩ := h
  have h' := (leviCoefficient L.D M.D ι hi hc L.elliptic M.elliptic hg ho hs).2.2.2
  unfold Elliptic.weight
  rw [h', he, Rat.cast_inv, Rat.cast_natCast]

private lemma upper_transfer {J : Type} [Fintype J] {A : Tests.{u,v}}
    {wt : J → ℂ} {row : A.Q → J → ℂ} {R : A.Q →ₗ[ℂ] ℂ}
    (U : UpperTransfer.{u,v,w,e,x,t,r,b,i,a,g,c,d,y,n,p,q} wt row R) (f : A.Q) :
    ∑ j, wt j * row f j = R f := by
  have h := (semiGlobalTransfer (σ := U.σ) (A := A) (S := U.regular)).2
    U.Q U.coeff U.unitary
  have he := (h.2.1 R).mpr U.ordinary f
  have ht := tendsto_finsetSum (univ : Finset J) fun j _ =>
    (U.stable f j).const_mul (wt j)
  have := mem_closure_iff_nhdsWithin_neBot.mp U.dense
  apply tendsto_nhds_unique ht
  refine he.congr' (Eventually.of_forall fun z => ?_)
  simp only [PlaceComparison.endoscopic, PlaceCharacter.endoscopic, CentreTranslates.sum, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  refine Fintype.sum_equiv (U.reindex m) _ _ fun j => ?_
  rw [U.weights m j, mul_left_comm]

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Λ : Type x} [Fintype Λ] {S : UnramifiedSystem T E Λ}
    {C C' : GlobalParameter.{w,e,x,t,r}}

private lemma transfer_weight (O : GlobalWeights.{w,e,x,t,r,k,b} C S)
    (B : StableWeights.{w,e,x,t,r,k,b} C' S O.I) (μ : ∀ l, Measure (Relative S l))
    (hs : S.Compatible) (hb : O.Matches B μ) (l : Λ) :
    ∀ᵐ h ∂μ l, O.weight l h = ∑ z : ↥(S.support l),
      (((S.A l).relIndex ((S.D l z.val).subgroupOf T) : ℂ)⁻¹) * B.weight O.tree l z h := by
  have hx := ((unramifiedDescent S hs).2 (ae (μ l))
    (fun h i m => (O.blocks i m).value (O.axis h.val)) (fun h => B.leaf h.val) (hb l)).1 O.tree
  filter_upwards [hx] with h he
  change S.ordinary (fun i m => (O.blocks i m).value (O.axis h.val)) O.tree l = _
  rw [congrFun he l]
  exact (sum_coe_sort (S.support l) (fun z =>
    (((S.A l).relIndex ((S.D l z).subgroupOf T) : ℂ)⁻¹) * S.stable (B.leaf h.val) O.tree l z)).symm

theorem globalTransfer : GlobalTransferStatement.{u,v,w,e,x,t,r,k,b,i,a,g,c,d,y,n,p,q} := by
  intro Z _ T E _ _ _ _ _ Λ _ C S P A D X O B μ R hs hb hc hL hU f
  obtain ⟨hint, he⟩ := (globalExpansion D B O.tree μ hc).2 f
  rw [he]
  unfold GlobalWeights.ordinary value
  refine sum_congr rfl fun l _ => ?_
  let F := fun (z : ↥(S.support l)) h => (D.L l z).weight P.M * D.term B O.tree l z f h
  have hF (z : ↥(S.support l)) (_ : z ∈ univ) : Integrable (F z) (μ l) :=
    (hint l z).const_mul _
  calc
    _ = ∫ h, ∑ z, F z h ∂μ l := by
      rw [integral_finsetSum univ hF]
      refine sum_congr rfl fun z _ => ?_
      exact (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [transfer_weight O B μ hs hb l, ae_all_iff.mpr (hU l)] with h hw hu
      rw [hw, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      obtain ⟨U⟩ := hu z
      have hu' : D.mid l z h f = (R l h).invariant f := by
        unfold GlobalExpansion.mid
        rw [← sum_coe_sort]
        exact upper_transfer U f
      dsimp only [F, GlobalExpansion.term]
      rw [hu', lower_weight (hL l z), mul_assoc]

end Langlands.Stabilization.Local.WeightedCharacters
