import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedSwap
import Langlands.Representation.RealReductive.HighestWeightTensorSeparation
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockOrbitKernel

/-! # A compact multiplicity bound for central subquotients -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open private compactSection from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedHead

variable {n : ℕ} {Y Z H : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
  {χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ}

/-- The action of a central element nonvanishing at the chosen character
factors linearly through a compact map to the comparison module. -/
def RealSegmentCompactBound (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (H Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair) : Prop :=
  ∃ (z : (glReal n).envelopingCenter) (f : H.Space →ₗ[ℂ] Y.Space), χ z = 1 ∧
    (∀ k x, f (H.groupAction k x) = Y.groupAction k (f x)) ∧
    LinearMap.ker f ≤ LinearMap.ker (lift ℂ H.lieAction z.val)

private theorem realize_subquotient (z : (glReal n).envelopingCenter) (hz : χ z = 1)
    (f : H.Space →ₗ[ℂ] Y.Space) (hf : ∀ k x, f (H.groupAction k x) = Y.groupAction k (f x))
    (hker : LinearMap.ker f ≤ LinearMap.ker (lift ℂ H.lieAction z.val))
    (hZ : RealSegmentCharacterSubquotient χ H Z)
    (hs : ∀ T : Z.Space →ₗ[ℂ] Y.Space, (∀ k x, T (Z.groupAction k x) = Y.groupAction k (T x)) →
      Function.Injective T → Function.Surjective T) :
    ∃ a : Z.Space ≃ₗ[ℂ] Y.Space, (∀ k x, a (Z.groupAction k x) = Y.groupAction k (a x)) ∧
      ∃ b : Z.Space →ₗ[ℂ] H.Space, (∀ x, f (b x) = a x) ∧
        (∀ x, lift ℂ H.lieAction z.val (b x) = 0 → x = 0) ∧
        ∀ l x, f (H.lieAction l (b x)) = a (Z.lieAction l x) := by
  obtain ⟨_,hχ,W,r,q,hr,inj,hq,surj⟩ := hZ
  have hzero (w : W.Space) (h : lift ℂ H.lieAction z.val (r w) = 0) : q w = 0 := by
    have hw : lift ℂ W.lieAction z.val w = 0 := by
      apply inj
      rw [lift_apply_map_of_intertwines W.lieAction H.lieAction r (fun X v => hr.2 X v),h,map_zero]
    have he := lift_apply_map_of_intertwines W.lieAction Z.lieAction q (fun X v => hq.2 X v) z.val w
    rw [hw,map_zero,hχ z,hz,map_one,Module.End.one_apply] at he
    exact he.symm
  obtain ⟨s,hsk,hsq⟩ := compactSection q hq surj
  let a := f.comp (r.comp s)
  have ha (k x) : a (Z.groupAction k x) = Y.groupAction k (a x) := by
    simp only [a,LinearMap.comp_apply,hsk,hr.1,hf,MonoidHom.id_apply]
  have hai : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    exact (hsq x).symm.trans (hzero (s x) (hker hx))
  have has := hs a ha hai
  have he (w : W.Space) : f (r w) = a (q w) := by
    obtain ⟨x,hx⟩ := has (f (r w))
    have hh := hzero (s x - w) (hker (by rw [LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero]; exact hx))
    rw [map_sub,hsq,sub_eq_zero] at hh
    exact hx.symm.trans (congrArg a hh)
  refine ⟨LinearEquiv.ofBijective a ⟨hai,has⟩,ha,r.comp s,fun _ => rfl,
    fun x h => (hsq x).symm.trans (hzero (s x) h),?_⟩
  intro l x
  change f (H.lieAction l (r (s x))) = a (Z.lieAction l x)
  exact (congrArg f (hr.2 l (s x)).symm).trans
    ((he _).trans (congrArg a ((hq.2 l _).trans (congrArg _ (hsq x)))))

/-- The compact bound identifies both subquotients with the same quotient
of the ambient module, through maps that preserve both actions. -/
theorem realSegmentCompactBound_swap (h : RealSegmentCompactBound χ H Y)
    (hy : RealSegmentCharacterSubquotient χ H Y) (hz : RealSegmentCharacterSubquotient χ H Z)
    (hd : IsAdmissibleGKModule Y.groupAction) (hd' : IsAdmissibleGKModule Z.groupAction)
    (u : Y.Space →ₗ[ℂ] Z.Space) (hu : ∀ k x, u (Y.groupAction k x) = Z.groupAction k (u x))
    (hi : Function.Injective u) :
    ∃ T : Z.Space →ₗ[ℂ] Y.Space, Z.Intertwines Y T ∧ Function.Bijective T := by
  obtain ⟨z,f,hχ,hf,hker⟩ := h
  obtain ⟨a,ha,b,hb,hb0,hbl⟩ := realize_subquotient z hχ f hf hker hy
    (fun T hT hTi => RealSwapSurjective.surjective_of_injective hd hd Y.isGKModule.1 Y.isGKModule.2.1
      T hT hTi LinearMap.id (fun _ _ => rfl) Function.injective_id)
  obtain ⟨c,hc,d,hd,_,hdl⟩ := realize_subquotient z hχ f hf hker hz
    (fun T hT hTi => RealSwapSurjective.surjective_of_injective hd' hd Y.isGKModule.1 Y.isGKModule.2.1
      T hT hTi u hu hi)
  have hr (x : H.Space) (hx : lift ℂ H.lieAction z.val x = 0) : f x = 0 := by
    obtain ⟨y,hy⟩ := a.surjective (f x)
    have hh := hker (show b y - x ∈ LinearMap.ker f by rw [LinearMap.mem_ker,map_sub,hb,hy,sub_self])
    rw [LinearMap.mem_ker,map_sub,hx,sub_zero] at hh
    rw [← hy,hb0 _ hh,map_zero]
  let T := c.trans a.symm
  have he (x) : a (T x) = c x := a.apply_symm_apply _
  refine ⟨T.toLinearMap,⟨?_,?_⟩,T.bijective⟩
  · intro k x
    change T (Z.groupAction k x) = Y.groupAction k (T x)
    apply a.injective
    rw [he,hc,ha,he]
  · intro l x
    change T (Z.lieAction l x) = Y.lieAction l (T x)
    apply a.injective
    rw [he,← hdl,← hbl,← sub_eq_zero,← map_sub,← map_sub]
    apply hr
    rw [lift_center_commutes_lie]
    have hh : d x - b (T x) ∈ LinearMap.ker f := by rw [LinearMap.mem_ker,map_sub,hd,hb,he,sub_self]
    rw [LinearMap.mem_ker.mp (hker hh),map_zero]

/-- A compact bound for one order suffices to compare the two induced modules. -/
def RealSegmentCompactBoundStatement : Prop :=
  ∀ (n : ℕ) (B : BlockShape n) (π : Blocks ℝ B), (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s t : Fin B.length → ℂ)
      (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ) (H : ModuleRep.{0,0,0} (glReal n).harishChandraPair),
    RealSegmentCompactBound χ H (realInducedPairModule π s) →
    RealSegmentCharacterSubquotient χ H (realInducedPairModule π s) →
    RealSegmentCharacterSubquotient χ H (realInducedPairModule (permutedBlocks σ π) t) →
    ∃ T : InducedMap (permutedBlocks σ π) t π s, Function.Bijective T.val

private theorem induced_adm (C : BlockShape n) (τ : Blocks ℝ C) (a : Fin C.length → ℂ)
      (hτ : ∀ i, (τ i).IsIrreducibleAdmissible) :
      IsAdmissibleGKModule (realInducedPairModule τ a).groupAction :=
    Block.isAdmissibleGKModule_comp (inducedRep τ a)
      (toUnitaryMatrix (glReal n) (glReal_mem_maximalCompact_iff n))
      (unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n))
      (continuous_unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n))
      (toUnitaryMatrix_unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n))
      (isAdmissibleGKModule_inducedRep (π := τ) a (fun i => (hτ i).2))

theorem realSegmentCompactBound : RealSegmentCompactBoundStatement := by
  intro n B π hπ σ s t χ H hc hy hz
  obtain ⟨u,hu⟩ := realInducedCompactPermutation n B π hπ σ s t
  have hk (k v) := LinearMap.congr_fun (u.isIntertwining' k) v
  obtain ⟨T,hT,hbij⟩ := realSegmentCompactBound_swap (Y := realInducedPairModule π s)
    (Z := realInducedPairModule (permutedBlocks σ π) t) (H := H) hc hy hz (induced_adm B π s hπ)
    (induced_adm _ (permutedBlocks σ π) t (fun i => hπ (σ⁻¹ i))) u.toLinearMap
    (fun k v => hk (toUnitaryMatrix (glReal n) (glReal_mem_maximalCompact_iff n) k) v) hu.1
  exact ⟨⟨T,(realInducedPairModule_intertwines (permutedBlocks σ π) t π s T).mp hT⟩,hbij⟩

#check RealSegmentCompactBoundStatement
end Langlands.NormalizedIntertwining.Archimedean
