import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCompactPermutation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedProjection
import Langlands.Representation.Archimedean.RealSwapSurjectiveProof

/-! # Transporting a simple head between the two induction orders -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic Langlands.Automorphic.ComplexPlaceParameter
open VoganThetaParabolic UniversalEnvelopingAlgebra
open scoped _root_.MonoidAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}
variable {Y L A H W : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
open private compactSection from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedHead

private theorem map_from_simple (i : L.Space →ₗ[ℂ] A.Space) (hi : L.Intertwines A i)
    (hirr : IsIrreducibleGKModule L.groupAction L.lieAction)
    (p : W.Space →ₗ[ℂ] A.Space) (q : W.Space →ₗ[ℂ] Y.Space)
    (hp : W.Intertwines A p) (hq : W.Intertwines Y q)
    (hker : LinearMap.ker p ≤ LinearMap.ker q)
    (w : W.Space) (hw : q w ≠ 0) (l : L.Space) (hl : i l = p w) :
    ∃ T : L.Space →ₗ[ℂ] Y.Space, L.Intertwines Y T ∧ Function.Injective T := by
  have he : (LinearMap.range p).comap i = ⊤ := by
    refine (hirr.2 _ ?_ ?_).resolve_left ?_
    · rintro k x ⟨v,hv⟩
      exact ⟨W.groupAction k v,by rw [hp.1,hv,hi.1]⟩
    · rintro X x ⟨v,hv⟩
      exact ⟨W.lieAction X v,by rw [hp.2,hv,hi.2]⟩
    · intro h
      have hm : l ∈ (LinearMap.range p).comap i := ⟨w,hl.symm⟩
      rw [h,Submodule.mem_bot] at hm
      exact hw (hker (by rw [LinearMap.mem_ker,← hl,hm,map_zero]))
  have he' (x : L.Space) : ∃ v, p v = i x := by
    change x ∈ (LinearMap.range p).comap i
    rw [he]; trivial
  choose a ha using he'
  have eq (x : L.Space) (v : W.Space) (hv : p v = i x) : q (a x) = q v := by
    rw [← sub_eq_zero,← map_sub]
    exact hker (by rw [LinearMap.mem_ker,map_sub,ha,hv,sub_self])
  let T : L.Space →ₗ[ℂ] Y.Space := {
    toFun := fun x => q (a x)
    map_add' := fun x y => (eq _ (a x + a y) (by rw [map_add,ha,ha,map_add])).trans (map_add q _ _)
    map_smul' := fun c x => (eq _ (c • a x) (by rw [map_smul,ha,map_smul])).trans (map_smul q _ _) }
  have ht : L.Intertwines Y T := by
    constructor
    · intro k x
      exact (eq _ (W.groupAction k (a x)) (by rw [hp.1,ha,hi.1])).trans (hq.1 k _)
    · intro X x
      exact (eq _ (W.lieAction X (a x)) (by rw [hp.2,ha,hi.2])).trans (hq.2 X _)
  refine ⟨T,ht,LinearMap.ker_eq_bot.mp ((hirr.2 (LinearMap.ker T) ?_ ?_).resolve_right ?_)⟩
  · intro k x hx
    rw [LinearMap.mem_ker,ht.1,LinearMap.mem_ker.mp hx,map_zero]
  · intro X x hx
    rw [LinearMap.mem_ker,ht.2,LinearMap.mem_ker.mp hx,map_zero]
  · intro h
    have hm : l ∈ LinearMap.ker T := by rw [h]; trivial
    exact hw ((eq l w hl.symm).symm.trans (LinearMap.mem_ker.mp hm))

/-- A compact injection of the simple module into the character subquotient
can be replaced by a map of Harish-Chandra modules. -/
theorem realSegmentProjectedEmbedding (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (hc : RealSegmentCentralProjection χ A H) (hy : RealSegmentCharacterSubquotient χ H Y)
    (hirr : IsIrreducibleGKModule L.groupAction L.lieAction)
    (i : L.Space →ₗ[ℂ] A.Space) (hi : L.Intertwines A i)
    (hw : RealSegmentIsotypicWitness (L := L) (A := A) i)
    (u : L.Space →ₗ[ℂ] Y.Space) (hu : ∀ k x, u (L.groupAction k x) = Y.groupAction k (u x))
    (hinj : Function.Injective u) :
    ∃ T : L.Space →ₗ[ℂ] Y.Space, L.Intertwines Y T ∧ Function.Injective T := by
  obtain ⟨z,a,b,hz,_,hb,_,hab,_⟩ := hc
  obtain ⟨_,hχ,W,r,q,hr,inj,hq,surj⟩ := hy
  obtain ⟨V,hV,mV,ρ,j,⟨v,hv⟩,hj,hall⟩ := hw
  obtain ⟨s,hsk,hsq⟩ := compactSection q hq surj
  let f := (b.comp r).comp (s.comp (u.comp j))
  have hf : LinearMap.range f ≤ LinearMap.range i := by
    apply hall
    intro k x
    simp only [f,LinearMap.comp_apply,hj,hu,hsk,hr.1,hb.1,MonoidHom.id_apply]
  obtain ⟨l,hl⟩ := hf (LinearMap.mem_range_self f v)
  refine map_from_simple i hi hirr (b.comp r) q (hb.comp hr) hq ?_ (s (u (j v))) ?_ l hl
  · intro w h
    change b (r w) = 0 at h
    have hzero : lift ℂ W.lieAction z.val w = 0 := by
      apply inj
      rw [lift_apply_map_of_intertwines W.lieAction H.lieAction r (fun X v => hr.2 X v),
        ← hab, LinearMap.comp_apply, h, map_zero, map_zero]
    have he := lift_apply_map_of_intertwines W.lieAction Y.lieAction q (fun X v => hq.2 X v) z.val w
    rw [hzero,map_zero,hχ z,hz,map_one,Module.End.one_apply] at he
    exact he.symm
  · rw [hsq]
    exact fun h => hv (hinj (h.trans (map_zero u).symm))

/-- The subquotient has a simple head realized in the central summand,
containing a full compact type there. -/
def RealSegmentRetainedHead (A Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair) : Prop :=
  ∃ (L : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (i : L.Space →ₗ[ℂ] A.Space)
    (π : Y.Space →ₗ[ℂ] L.Space), IsIrreducibleGKModule L.groupAction L.lieAction ∧
    L.Intertwines A i ∧ RealSegmentIsotypicWitness (L := L) (A := A) i ∧
    RealSegmentHeadMap (Y := Y) (L := L) π

private theorem head_injection {Z : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
    (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ)
    (hc : RealSegmentCentralProjection χ A H) (hy : RealSegmentCharacterSubquotient χ H Y)
    (hz : RealSegmentCharacterSubquotient χ H Z) (hhead : RealSegmentRetainedHead A Y)
    (u : Z.Space →ₗ[ℂ] Y.Space) (hu : ∀ k x, u (Z.groupAction k x) = Y.groupAction k (u x))
    (hbij : Function.Bijective u) :
    ∃ T : Y.Space →ₗ[ℂ] Z.Space, Y.Intertwines Z T ∧ Function.Injective T := by
  obtain ⟨L,i,π,hirr,hi,hw,hπ⟩ := hhead
  have hb := realSegmentProjectedHead n χ A H Y L hc hy hirr i hi hw π hπ
  obtain ⟨s,hsk,hs⟩ := compactSection π hπ.1 hπ.2.1
  let e := LinearEquiv.ofBijective u hbij
  have he (k x) : e.symm (Y.groupAction k x) = Z.groupAction k (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, show ∀ v, e (Z.groupAction k v) = Y.groupAction k (e v) from hu k,
      e.apply_symm_apply]
  obtain ⟨T,ht,hinj⟩ := realSegmentProjectedEmbedding χ hc hz hirr i hi hw (e.symm.toLinearMap.comp s)
    (by intro k x; exact (congrArg e.symm (hsk k x)).trans (he k _))
    (e.symm.injective.comp (show Function.LeftInverse π s from hs).injective)
  exact ⟨T.comp π,ht.comp hπ.1,hinj.comp hb.1⟩

/-- The permuted induction is isomorphic to the original if both are character
subquotients and the permuted one has the retained head property. -/
def RealSegmentProjectedSwapStatement : Prop :=
  ∀ (n : ℕ) (B : BlockShape n) (π : Blocks ℝ B), (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s t : Fin B.length → ℂ)
      (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ) (A H : ModuleRep.{0,0,0} (glReal n).harishChandraPair),
    RealSegmentCentralProjection χ A H → RealSegmentCharacterSubquotient χ H (realInducedPairModule π s) →
    RealSegmentCharacterSubquotient χ H (realInducedPairModule (permutedBlocks σ π) t) →
    RealSegmentRetainedHead A (realInducedPairModule (permutedBlocks σ π) t) →
    ∃ T : InducedMap (permutedBlocks σ π) t π s, Function.Bijective T.val

theorem realSegmentProjectedSwap : RealSegmentProjectedSwapStatement := by
  intro n B π hπ σ s t χ A H hc hz hy hhead
  obtain ⟨u,hu⟩ := realInducedCompactPermutation n B π hπ σ s t
  have hk (k v) := LinearMap.congr_fun (u.isIntertwining' k) v
  obtain ⟨T,hT,hinj⟩ := head_injection χ hc hy hz hhead u.toLinearMap
    (fun k v => hk (toUnitaryMatrix (glReal n) (glReal_mem_maximalCompact_iff n) k) v) hu
  have hf := (realInducedPairModule_intertwines (permutedBlocks σ π) t π s T).mp hT
  exact ⟨⟨T,hf⟩,hinj,RealSwapSurjective.surjective_of_injective
    (isAdmissibleGKModule_inducedRep (π := permutedBlocks σ π) t (fun i => (hπ (σ⁻¹ i)).2))
    (isAdmissibleGKModule_inducedRep s (fun i => (hπ i).2))
    (kFiniteRep_isFiniteVector _ _)
    (kFiniteRep_continuous (inducedSpace π s) (fun _ hf => hf.1) _)
    T (mem_coefficientIntertwiners.mp hf).1 hinj u.toLinearMap hk hu.1⟩

#check RealSegmentProjectedSwapStatement
end Langlands.NormalizedIntertwining.Archimedean
