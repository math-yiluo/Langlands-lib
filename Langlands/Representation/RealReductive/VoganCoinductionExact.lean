import Langlands.Representation.RealReductive.VoganCoinducedAdjunction
import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter
import Langlands.Representation.RealReductive.Vogan.CoinductionKernels

/-! # Exactness of coinduction for a theta-stable parabolic -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic

open Langlands.Archimedean HarishChandraPair Langlands.FiniteVectors
open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

namespace Coinduced

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "B" => Q.levi.group.maximalCompact

private theorem lift_intertwines {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (p : V →ₗ[ℂ] W) (hp : ∀ X x, p (π X x) = σ X (p x))
    (a : UniversalEnvelopingAlgebra ℂ L) (x : V) : p (lift ℂ π a x) = lift ℂ σ a (p x) := by
  induction a using envInduction generalizing x with
  | algebraMap c =>
    simp only [map_one, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul]
  | ι X => rw [lift_ι_apply, lift_ι_apply, hp]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    rw [map_mul (lift ℂ π), Module.End.mul_apply, ha, hb, map_mul (lift ℂ σ), Module.End.mul_apply]

variable {V W : ModuleRep.{v,u,max u w} Q.parabolicPair}
  {C D : ModuleRep.{v,u,max u w} Q.intermediatePair}
  {e : C.Space →ₗ[ℂ] V.Space} {d : D.Space →ₗ[ℂ] W.Space}

/-- Identify any right adjoint value with compact finite functions by means
of its counit and the action of the enveloping algebra. -/
def realization (h : ModuleRep.IsRightAdjointValue Q.coinductionMap V C e) :
    C.Space ≃ₗ[ℂ] space Q V := by
  let t := transpose Q V C e h.2.1 h.2.2.1
  have ht := transpose_intertwines Q V C e h.2.1 h.2.2.1
  have he := counit_transpose Q V C e h.2.1 h.2.2.1
  have hV := isRightAdjointValue Q V
  refine LinearEquiv.ofBijective t ?_
  obtain ⟨s, ⟨hs, hs'⟩, _⟩ := h.2.2.2 _ _ hV.2.1 hV.2.2.1
  have hst : s.comp t = LinearMap.id := by
    apply h.intertwiner_ext (hs.comp ht) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    rw [← LinearMap.comp_assoc, hs', LinearMap.comp_id]
    exact he
  have hts : t.comp s = LinearMap.id := by
    apply hV.intertwiner_ext (ht.comp hs) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    rw [← LinearMap.comp_assoc, LinearMap.comp_id]
    exact (congrArg (fun p => LinearMap.comp p s) he).trans hs'
  exact ⟨Function.LeftInverse.injective (g := s)
    (fun x => LinearMap.congr_fun hst x), fun y => ⟨s y, LinearMap.congr_fun hts y⟩⟩

theorem realization_apply (h : ModuleRep.IsRightAdjointValue Q.coinductionMap V C e)
    (x : C.Space) (a : U) : (realization Q h x).val a = e (lift ℂ C.lieAction a x) := rfl

variable (s : W.Space →ₗ[ℂ] V.Space)

/-- Apply a compact splitting in the coordinates from the opposite nilradical. -/
def oppositeLift : space Q W →ₗ[ℂ] algebraic Q V :=
  (complementLift Q.isCompl_oppositeNilradical (lift ℂ W.lieAction) (lift ℂ V.lieAction) s).comp
    (Submodule.inclusion (show space Q W ≤ algebraic Q W from inf_le_left))

theorem oppositeLift_apply (f : space Q W) (a : UniversalEnvelopingAlgebra ℂ Q.oppositeNilradical) :
    (oppositeLift Q s f).val (LieEnvelopingEquiv.map Q.oppositeNilradical.incl a) =
      s (f.val (LieEnvelopingEquiv.map Q.oppositeNilradical.incl a)) :=
  complementLift_apply Q.isCompl_oppositeNilradical (lift ℂ W.lieAction) (lift ℂ V.lieAction) s
    ⟨f.val, f.property.1⟩ a

set_option maxHeartbeats 1000000 in
private theorem oppositeLift_group
    (hs : ∀ k x, s (W.groupAction k x) = V.groupAction k (s x))
    (k : B) (f : space Q W) :
    (oppositeLift Q s (groupAction Q W k f)).val = ambientAction Q V k (oppositeLift Q s f).val := by
  let g : algebraic Q V := ⟨_, action_mem Q V k (oppositeLift Q s f).property⟩
  suffices h : oppositeLift Q s (groupAction Q W k f) = g from congrArg Subtype.val h
  apply (complementRestriction Q.isCompl_oppositeNilradical (lift ℂ V.lieAction)).injective
  ext a
  rw [complementRestriction_apply, complementRestriction_apply, oppositeLift_apply]
  let j := LieEnvelopingEquiv.map Q.oppositeNilradical.incl
  change s (W.groupAction k (f.val (adjoint Q k⁻¹ (j a)))) =
    V.groupAction k ((oppositeLift Q s f).val (adjoint Q k⁻¹ (j a)))
  unfold j
  rw [hs, adjoint_apply, Q.envelopingAdjoint_opposite, oppositeLift_apply]

private theorem oppositeLift_finite
    (hs : ∀ k x, s (W.groupAction k x) = V.groupAction k (s x)) (f : space Q W) :
    (oppositeLift Q s f).val ∈ space Q V := by
  let j := (algebraic Q V).subtype.comp (oppositeLift Q s)
  let t := j.intertwiningMap_of_isIntertwiningMap (groupAction Q W) (ambientAction Q V)
    (oppositeLift_group Q s hs)
  exact ⟨(oppositeLift Q s f).property, ((isGKModule Q W).1 f).map t⟩

private theorem compact_section (p : V.Space →ₗ[ℂ] W.Space) (hp : V.Intertwines W p)
    (hp' : Function.Surjective p) :
    ∃ s : W.Space →ₗ[ℂ] V.Space, (∀ k x, s (W.groupAction k x) = V.groupAction k (s x)) ∧
      ∀ x, p (s x) = x := by
  let pK := p.intertwiningMap_of_isIntertwiningMap V.groupAction W.groupAction hp.1
  let q := Representation.IntertwiningMap.equivLinearMapAsModule _ _ pK
  let : IsSemisimpleModule (_root_.MonoidAlgebra ℂ B) V.groupAction.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule V.isGKModule.1 V.isGKModule.2.1
  obtain ⟨r, hr⟩ := IsSemisimpleModule.lifting_property q
    (show Function.Surjective q from hp') LinearMap.id
  let t := (Representation.IntertwiningMap.equivLinearMapAsModule W.groupAction V.groupAction).symm r
  exact ⟨t.toLinearMap, fun k x => LinearMap.congr_fun (t.isIntertwining' k) x,
    fun x => LinearMap.congr_fun hr x⟩

set_option maxHeartbeats 1200000 in
theorem surjective (h : ModuleRep.IsRightAdjointValue Q.coinductionMap V C e)
    (h' : ModuleRep.IsRightAdjointValue Q.coinductionMap W D d)
    {p : V.Space →ₗ[ℂ] W.Space} {q : C.Space →ₗ[ℂ] D.Space}
    (hp : V.Intertwines W p) (hq : C.Intertwines D q) (he : d.comp q = p.comp e)
    (hs : Function.Surjective p) : Function.Surjective q := by
  obtain ⟨s, hk, hps⟩ := compact_section Q p hp hs
  intro y
  let f := realization Q h' y
  let z : space Q V := ⟨_, oppositeLift_finite Q s hk f⟩
  obtain ⟨x, hx⟩ := (realization Q h).surjective z
  refine ⟨x, (realization Q h').injective ?_⟩
  apply Subtype.ext
  ext a
  rw [realization_apply, ← lift_intertwines C.lieAction D.lieAction q hq.2]
  have he' (b : C.Space) : d (q b) = p (e b) := LinearMap.congr_fun he b
  rw [he', ← realization_apply Q h, hx]
  exact complementLift_section Q.isCompl_oppositeNilradical (lift ℂ W.lieAction)
    (lift ℂ V.lieAction) s p (lift_intertwines V.lieAction W.lieAction p hp.2) hps
      ⟨f.val, f.property.1⟩ a

end Coinduced

set_option maxHeartbeats 1200000 in
/-- At every positive degree where the coefficient complex is exact, the complex
obtained by theta-stable parabolic coinduction is exact as well. -/
theorem coinduction_exact
    {I : ModuleCochainComplex.{v,u,max u w} Q.parabolicPair}
    {J : ModuleCochainComplex.{v,u,max u w} Q.intermediatePair}
    (h : I.IsRightAdjointComplex Q.coinductionMap J) (n : ℕ)
    (hi : LinearMap.range (I.d n) = LinearMap.ker (I.d (n + 1))) :
    LinearMap.range (J.d n) = LinearMap.ker (J.d (n + 1)) := by
  obtain ⟨c, hc, he⟩ := h
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (J.d_comp_d n) x)
  let W := ModuleRep.kerModule (I.d_intertwines (n+1))
  let D := ModuleRep.kerModule (J.d_intertwines (n+1))
  have hD := coinductionKernels _ _ _ _ _ _ Q.coinductionMap _ _ _ _ _ _ _ _
    (I.d_intertwines (n+1)) (J.d_intertwines (n+1)) (he (n+1)) (hc (n+1)) (hc (n+2))
  let p : (I.term n).Space →ₗ[ℂ] W.Space := (I.d n).codRestrict _ fun x =>
    LinearMap.mem_ker.mpr (LinearMap.congr_fun (I.d_comp_d n) x)
  let q : (J.term n).Space →ₗ[ℂ] D.Space := (J.d n).codRestrict _ fun x =>
    LinearMap.mem_ker.mpr (LinearMap.congr_fun (J.d_comp_d n) x)
  have hp : (I.term n).Intertwines W p :=
    ⟨fun k x => Subtype.ext ((I.d_intertwines n).1 k x),
      fun X x => Subtype.ext ((I.d_intertwines n).2 X x)⟩
  have hq : (J.term n).Intertwines D q :=
    ⟨fun k x => Subtype.ext ((J.d_intertwines n).1 k x),
      fun X x => Subtype.ext ((J.d_intertwines n).2 X x)⟩
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (I.d n) from hi.symm ▸ y.property)
    exact ⟨x, Subtype.ext hx⟩
  have hs' := Coinduced.surjective Q (hc n) hD hp hq
    (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (he n) x)) hs
  intro y hy
  obtain ⟨x, hx⟩ := hs' ⟨y,hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

end Langlands.RealReductive.VoganThetaParabolic
