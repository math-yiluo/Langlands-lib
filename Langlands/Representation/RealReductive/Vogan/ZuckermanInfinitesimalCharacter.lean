import Langlands.Representation.RealReductive.Vogan.CochainNullHomotopy
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionCharacter

/-! # Infinitesimal characters under the derived Zuckerman functor -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open private counit_comp_intertwines from Langlands.Representation.RealReductive.Vogan.CoinductionInStages

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v u' v' w w'

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}

namespace ModuleRep

theorem IsRightAdjointValue.lift_intertwiner {i : P.RelativePairHom Q}
    {I₀ I₁ : ModuleRep.{u, v, w} P} {J₀ J₁ : ModuleRep.{u', v', w} Q}
    {c₀ : J₀.Space →ₗ[ℂ] I₀.Space} {c₁ : J₁.Space →ₗ[ℂ] I₁.Space}
    (h₀ : IsRightAdjointValue i I₀ J₀ c₀) (h₁ : IsRightAdjointValue i I₁ J₁ c₁)
    {f : I₀.Space →ₗ[ℂ] I₁.Space} (hf : I₀.Intertwines I₁ f) :
    ∃ g : J₀.Space →ₗ[ℂ] J₁.Space, J₀.Intertwines J₁ g ∧ c₁.comp g = f.comp c₀ := by
  apply ExistsUnique.exists
  apply h₁.2.2.2
  · intro k x
    change f (c₀ (J₀.groupAction (i.groupHom k) x)) = I₁.groupAction k (f (c₀ x))
    rw [h₀.2.1]
    exact hf.1 k (c₀ x)
  · intro a x
    change f (c₀ (J₀.lieAction (i.lieHom a) x)) = I₁.lieAction a (f (c₀ x))
    rw [h₀.2.2.1]
    exact hf.2 a (c₀ x)

theorem IsRightAdjointValue.intertwiner_ext {i : P.RelativePairHom Q}
    {I : ModuleRep.{u, v, w} P} {J T : ModuleRep.{u', v', w} Q} {c : J.Space →ₗ[ℂ] I.Space}
    (h : IsRightAdjointValue i I J c) {f g : T.Space →ₗ[ℂ] J.Space}
    (hf : T.Intertwines J f) (hg : T.Intertwines J g) (he : c.comp f = c.comp g) : f = g := by
  have hInt := counit_comp_intertwines h hg
  obtain ⟨_, _, hUnique⟩ := h.2.2.2 T (c.comp g) hInt.1 hInt.2
  exact (hUnique _ ⟨hf, he⟩).trans (hUnique _ ⟨hg, rfl⟩).symm

end ModuleRep

namespace ModuleCochainComplex

theorem HasNullHomotopyInDegree.of_termwise_rightAdjoint
    {i : P.RelativePairHom Q} {I : ModuleCochainComplex.{u, v, w} P}
    {J : ModuleCochainComplex.{u', v', w} Q}
    (c : ∀ n, (J.term n).Space →ₗ[ℂ] (I.term n).Space)
    (hc : ∀ n, ModuleRep.IsRightAdjointValue i (I.term n) (J.term n) (c n))
    (hd : ∀ n, (c (n + 1)).comp (J.d n) = (I.d n).comp (c n))
    {f : ∀ n, (I.term n).Space →ₗ[ℂ] (I.term n).Space}
    {g : ∀ n, (J.term n).Space →ₗ[ℂ] (J.term n).Space}
    (hg : ∀ n, (J.term n).Intertwines (J.term n) (g n))
    (hfg : ∀ n, (c n).comp (g n) = (f n).comp (c n))
    {n : ℕ} (h : I.HasNullHomotopyInDegree f n) : J.HasNullHomotopyInDegree g n := by
  have hLiftBack {n : ℕ}
      {a : (I.term (n + 1)).Space →ₗ[ℂ] (I.term n).Space}
      {b : (J.term (n + 1)).Space →ₗ[ℂ] (J.term n).Space}
      (hab : (c n).comp b = a.comp (c (n + 1))) :
      (c n).comp (b.comp (J.d n)) = (a.comp (I.d n)).comp (c n) := by
    rw [← LinearMap.comp_assoc, hab, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc]
  cases n with
  | zero =>
    obtain ⟨a, ha, heq⟩ := h
    obtain ⟨b, hb, hab⟩ := (hc 1).lift_intertwiner (hc 0) ha
    refine ⟨b, hb, (hc 0).intertwiner_ext (hg 0) (hb.comp (J.d_intertwines 0)) ?_⟩
    rw [hfg, heq, hLiftBack hab]
  | succ n =>
    obtain ⟨a, b, ha, hb, heq⟩ := h
    obtain ⟨a', ha', haa⟩ := (hc (n + 1)).lift_intertwiner (hc n) ha
    obtain ⟨b', hb', hbb⟩ := (hc (n + 2)).lift_intertwiner (hc (n + 1)) hb
    have hda : (c (n + 1)).comp ((J.d n).comp a') =
        ((I.d n).comp a).comp (c (n + 1)) := by
      rw [← LinearMap.comp_assoc, hd, LinearMap.comp_assoc, haa, ← LinearMap.comp_assoc]
    refine ⟨a', b', ha', hb', (hc (n + 1)).intertwiner_ext (hg (n + 1))
      (((J.d_intertwines n).comp ha').add (hb'.comp (J.d_intertwines (n + 1)))) ?_⟩
    rw [hfg, heq, LinearMap.add_comp, LinearMap.comp_add, hda, hLiftBack hbb]

theorem HasNullHomotopyInDegree.maps_cycles_to_boundaries {I : ModuleCochainComplex.{u, v, w} P}
    {f : ∀ n, (I.term n).Space →ₗ[ℂ] (I.term n).Space} {n : ℕ}
    (h : I.HasNullHomotopyInDegree f n) (x : LinearMap.ker (I.d n)) :
    f n x ∈ I.boundaries n := by
  cases n with
  | zero =>
    obtain ⟨a, _, heq⟩ := h
    change f 0 x ∈ (⊥ : Submodule ℂ (I.term 0).Space)
    rw [heq, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨a, b, _, _, heq⟩ := h
    change f (n + 1) x ∈ LinearMap.range (I.d n)
    rw [heq, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.mp x.property, map_zero, add_zero]
    exact ⟨a x, rfl⟩

end ModuleCochainComplex
end Langlands.Archimedean.HarishChandraPair

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private def centerDifference {K : Type*} [Group K] [TopologicalSpace K]
    {P : HarishChandraPair K R.complexLieAlgebra} (X : ModuleRep P)
    (z : R.envelopingCenter) (a : ℂ) : X.Space →ₗ[ℂ] X.Space :=
  lift ℂ X.lieAction z.val - algebraMap ℂ (Module.End ℂ X.Space) a

private theorem centerDifference_natural {K₁ K₂ : Type*}
    [Group K₁] [TopologicalSpace K₁] [Group K₂] [TopologicalSpace K₂]
    {P₁ : HarishChandraPair K₁ R.complexLieAlgebra} {P₂ : HarishChandraPair K₂ R.complexLieAlgebra}
    {X : ModuleRep P₁} {Y : ModuleRep P₂} (f : X.Space →ₗ[ℂ] Y.Space)
    (hf : ∀ A x, f (X.lieAction A x) = Y.lieAction A (f x))
    (z : R.envelopingCenter) (a : ℂ) :
    f.comp (centerDifference X z a) = (centerDifference Y z a).comp f := by
  ext x
  simp only [centerDifference, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
    Module.algebraMap_end_apply, map_smul, lift_apply_map_of_intertwines _ _ f hf]

private theorem interp_centerDifference {K : Type*} [Group K] [TopologicalSpace K]
    {P : HarishChandraPair K R.complexLieAlgebra} (X : ModuleRep P)
    (hR : R.IsInnerType) (f : K → R.maximalCompact) (hf : ∀ k a, P.ad k a = R.pairAdjoint (f k) a)
    (z : R.envelopingCenter) (a : ℂ) : X.Intertwines X (centerDifference X z a) := by
  have hScalar : X.Intertwines X (algebraMap ℂ (Module.End ℂ X.Space) a) :=
    ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  exact (center_intertwines_of_restricted_adjoint X hR f hf z).sub hScalar

private theorem cohomology_centerDifference_eq_zero
    {J : ModuleCochainComplex.{v, u, w} R.harishChandraPair} {n : ℕ}
    {H : ModuleRep.{v, u, w'} R.harishChandraPair} (hH : J.IsCohomology n H)
    (z : R.envelopingCenter) (a : ℂ)
    (h : J.HasNullHomotopyInDegree (fun i => centerDifference (J.term i) z a) n) :
    centerDifference H z a = 0 := by
  obtain ⟨p, hpSurj, hpKer, _, hpLie⟩ := hH
  let Z := ModuleRep.kerModule (J.d_intertwines n)
  have hp (A : R.complexLieAlgebra) (x : Z.Space) : p (Z.lieAction A x) = H.lieAction A (p x) := by
    obtain ⟨_, heq⟩ := hpLie A x
    exact heq
  have hIncl := ModuleRep.kerModule_inclusion (J.d_intertwines n)
  ext x
  obtain ⟨y, rfl⟩ := hpSurj x
  let y' := centerDifference Z z a y
  have hBound : (y' : (J.term n).Space) ∈ J.boundaries n := by
    have hComp := centerDifference_natural (LinearMap.ker (J.d n)).subtype
      (fun A x => hIncl.2 A x) z a
    have he := LinearMap.congr_fun hComp y
    change (y' : (J.term n).Space) = centerDifference (J.term n) z a y at he
    rw [he]
    exact h.maps_cycles_to_boundaries y
  have hKer : y' ∈ LinearMap.ker p := hpKer.symm ▸ hBound
  have hComp := centerDifference_natural (X := Z) (Y := H) p hp z a
  exact (LinearMap.congr_fun hComp y).symm.trans (LinearMap.mem_ker.mp hKer)

namespace VoganThetaParabolic

/-- Every derived value of the Zuckerman functor has the specified
infinitesimal character of its input, when the ambient group is of inner type. -/
def ZuckermanInfinitesimalCharacterStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (Q : VoganThetaParabolic R) (n : ℕ)
      (C : ModuleRep.{v, u, w} Q.intermediatePair) (H : ModuleRep.{v, u, w'} R.harishChandraPair)
      (χ : R.envelopingCenter →ₐ[ℂ] ℂ),
      IsDerivedRightAdjointValue Q.zuckermanMap n C H →
      HasSpecifiedInfinitesimalCharacter R C.lieAction χ →
      HasSpecifiedInfinitesimalCharacter R H.lieAction χ

theorem zuckermanInfinitesimalCharacter : ZuckermanInfinitesimalCharacterStatement.{u, v, w, w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR Q n C H χ h hχ z
  obtain ⟨I, J, hI, ⟨c, hc, hd⟩, hH⟩ := h
  let f (i : ℕ) := centerDifference (I.term i) z (χ z)
  let g (i : ℕ) := centerDifference (J.term i) z (χ z)
  have hIntF (i : ℕ) : (I.term i).Intertwines (I.term i) (f i) :=
    interp_centerDifference (I.term i) hR Q.levi.compactInclusion (fun _ _ => rfl) z (χ z)
  have hIntG (i : ℕ) : (J.term i).Intertwines (J.term i) (g i) :=
    interp_centerDifference (J.term i) hR id (fun _ _ => rfl) z (χ z)
  have hComm (i : ℕ) : (f (i + 1)).comp (I.d i) = (I.d i).comp (f i) :=
    (centerDifference_natural (I.d i) (fun A x => (I.d_intertwines i).2 A x) z (χ z)).symm
  have hCenterCounit (i : ℕ) : (c i).comp (g i) = (f i).comp (c i) :=
    centerDifference_natural (c i) (fun A x => (hc i).2.2.1 A x) z (χ z)
  have hZero : LinearMap.ker (I.d 0) ≤ LinearMap.ker (f 0) := by
    obtain ⟨_, a, ha, _, hRange, _⟩ := hI
    rw [← hRange]
    rintro _ ⟨x, rfl⟩
    have hComp := LinearMap.congr_fun
      (centerDifference_natural a (fun A y => ha.2 A y) z (χ z)) x
    change a (centerDifference C z (χ z) x) = f 0 (a x) at hComp
    rw [LinearMap.mem_ker, ← hComp]
    have hcZero : centerDifference C z (χ z) = 0 := sub_eq_zero.mpr (hχ z)
    rw [hcZero, LinearMap.zero_apply, map_zero]
  have hNullI := ModuleCochainComplex.cochainNullHomotopy _ _ Q.intermediatePair
    I C f hI hIntF hComm hZero n
  have hNullJ := hNullI.of_termwise_rightAdjoint c hc hd hIntG hCenterCounit
  exact sub_eq_zero.mp (cohomology_centerDifference_eq_zero hH z (χ z) hNullJ)

#check ZuckermanInfinitesimalCharacterStatement

end VoganThetaParabolic
end Langlands.RealReductive
