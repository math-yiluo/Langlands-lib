import Langlands.Representation.RealReductive.VoganMatchedLines

/-! # Paired normalizer orbits of fine compact labels -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Module
open private character_span from Langlands.Representation.RealReductive.VoganFineEigenspace
universe u v w w'

section
variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : K →* Module.End ℂ V) (σ : K →* Module.End ℂ W)

private theorem equiv_of_proper_orbit
    (hi : ∀ U : Submodule ℂ V, (∀ k : K, ∀ x ∈ U, ρ k x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hj : ∀ U : Submodule ℂ W, (∀ k : K, ∀ y ∈ U, σ k y ∈ U) → U = ⊥ ∨ U = ⊤)
    {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : Submodule.span ℂ (Set.range fun k : K => (ρ k x, σ k y)) ≠ ⊤) :
    ∃ e : V ≃ₗ[ℂ] W, e x = y ∧ ∀ k : K, ∀ z, e (ρ k z) = σ k (e z) := by
  let U := Submodule.span ℂ (Set.range fun k : K => (ρ k x, σ k y))
  have hxy : (x,y) ∈ U := Submodule.subset_span ⟨1,by simp⟩
  have hs (k : K) (z : V × W) (hz : z ∈ U) : (ρ k z.1,σ k z.2) ∈ U := by
    have hle : U ≤ U.comap ((ρ k).prodMap (σ k)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      change (ρ k (ρ j x),σ k (σ j y)) ∈ U
      exact Submodule.subset_span ⟨k*j,by simp only [map_mul,Module.End.mul_apply]⟩
    exact hle hz
  let p := (LinearMap.fst ℂ V W).comp U.subtype
  let q := (LinearMap.snd ℂ V W).comp U.subtype
  have hp' : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    refine (hi (LinearMap.range p) ?_).resolve_left ?_
    · rintro k _ ⟨z,rfl⟩
      exact ⟨⟨_,hs k z z.property⟩,rfl⟩
    · intro he
      have hm : x ∈ LinearMap.range p := ⟨⟨_,hxy⟩,rfl⟩
      rw [he] at hm
      exact hx hm
  have hker : U.comap (LinearMap.inr ℂ V W) = ⊥ := by
    refine (hj _ ?_).resolve_right ?_
    · intro k w hw
      have hmem := hs k (0,w) hw
      change (0,σ k w) ∈ U
      simpa only [map_zero] using hmem
    · intro he
      apply hp
      change U = ⊤
      refine top_unique ?_
      rintro ⟨v,w⟩ _
      obtain ⟨⟨⟨a,b⟩,hb⟩,ha⟩ := hp' v
      change a = v at ha
      subst a
      have hm : (0,w-b) ∈ U := show w-b ∈ U.comap (LinearMap.inr ℂ V W) by rw [he]; trivial
      simpa using U.add_mem hb hm
  have hin : Function.Injective p := by
    apply (injective_iff_map_eq_zero p).mpr
    rintro ⟨⟨a,b⟩,hab⟩ he
    change a = 0 at he
    subst a
    have hb : b ∈ U.comap (LinearMap.inr ℂ V W) := hab
    rw [hker,Submodule.mem_bot] at hb
    subst b
    rfl
  let E := LinearEquiv.ofBijective p ⟨hin,hp'⟩
  let f := q.comp E.symm.toLinearMap
  have hf (z : V × W) (hz : z ∈ U) : f z.1 = z.2 := by
    change q (E.symm (E ⟨z,hz⟩)) = z.2
    rw [LinearEquiv.symm_apply_apply]; rfl
  have hf' (v : V) : (v,f v) ∈ U := by
    have he : ((E.symm v).val).1 = v := E.apply_symm_apply v
    exact (show (v,f v) = (E.symm v).val from Prod.ext he.symm rfl).symm ▸ (E.symm v).property
  have hact (k : K) (z : V) : f (ρ k z) = σ k (f z) := hf _ (hs k _ (hf' z))
  have he : f x = y := hf _ hxy
  have hfi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (hi _ ?_).resolve_right ?_
    · intro k v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hact,hv,map_zero]
    · intro htop
      have hm : x ∈ LinearMap.ker f := by rw [htop]; trivial
      exact hy (he.symm.trans hm)
  have hfs : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    refine (hj _ ?_).resolve_left ?_
    · rintro k _ ⟨v,rfl⟩
      exact ⟨_,hact k v⟩
    · intro hbot
      have hm : y ∈ LinearMap.range f := ⟨_,he⟩
      rw [hbot] at hm
      exact hy hm
  exact ⟨LinearEquiv.ofBijective f ⟨hfi,hfs⟩,he,hact⟩

end
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
  {μ' : VoganCompactType.{u,v,w'} Q.levi.group} (h' : γ.IsFineCompactLabel Q P δ ν μ')
local notation "N" => P.compactWeylNormalizer
local notation "ρ" => μ.module.groupAction
local notation "σ" => μ'.module.groupAction
set_option quotPrecheck false in
local notation "hp" => h.1.1.isMinimal
set_option quotPrecheck false in
local notation "hL" => Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)

/-- Linear equivalence on the full compact normalizer after a split phase twist. -/
structure NormalizerComparison (h' : γ.IsFineCompactLabel Q P δ ν μ') where
  direction : P.IntegralDirection
  equiv : μ.module.Space ≃ₗ[ℂ] μ'.module.Space
  action : ∀ k : N, ∀ z, equiv (ρ k z) = σ (direction.normalizerTwist hL hp k) (equiv z)

namespace MatchedLines
variable {h h'} (D : h.MatchedLines h')
set_option quotPrecheck false in
local notation "t" => D.direction.normalizerTwist hL hp
set_option quotPrecheck false in
local notation "x" => D.first.val
set_option quotPrecheck false in
local notation "y" => D.second.val

set_option maxHeartbeats 1000000 in
private theorem paired_orbit_proper :
    Submodule.span ℂ (Set.range fun k : N => (ρ k x, σ (t k) y)) ≠ ⊤ := by
  intro htop
  let M := fun m => (ρ (P.zeroLeviToCompact hp m)).prodMap (σ (P.zeroLeviToCompact hp m))
  let f := fun k : N => (ρ k x, σ (t k) y)
  let χ := (Units.coeHom ℂ).comp δ
  let W := Submodule.span ℂ ({(x,y)} : Set (μ.module.Space × μ'.module.Space))
  have he (k : N) (m : P.zeroLeviSubgroup) :
      M m (f k) = P.normalizerCharacter δ k m • f k := by
    refine Prod.ext (P.action_normalizerCharacter hp δ μ D.first.property k m) ?_
    have hc : P.normalizerCharacter δ (t k) m = P.normalizerCharacter δ k m :=
      congrArg (fun j => (δ j : ℂ)) (D.direction.twist_conjugate hp hL k m)
    change σ (P.zeroLeviToCompact hp m) (σ (t k) y) = P.normalizerCharacter δ k m • σ (t k) y
    rw [P.action_normalizerCharacter hp δ μ' D.second.property,hc]
  have hw (k : N) (hk : P.normalizerCharacter δ k = χ) : f k ∈ W := by
    obtain ⟨c,_,hc,hd⟩ := D.matching ((P.mem_characterStabilizer δ).mpr hk)
    exact Submodule.mem_span_singleton.mpr ⟨c,Prod.ext hc.symm hd.symm⟩
  have hy (m : P.zeroLeviSubgroup) : M m (0,y) = χ m • (0,y) := by
    refine Prod.ext ?_ ((P.mem_inducingCharacterSpace hp δ μ').mp D.second.property m)
    change ρ (P.zeroLeviToCompact hp m) (0 : μ.module.Space) = χ m • (0 : μ.module.Space)
    rw [map_zero,smul_zero]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (character_span M f (P.normalizerCharacter δ) htop he χ W hw (0,y) hy)
  have hc0 : c • x = 0 := congrArg Prod.fst hc
  have hn : x ≠ 0 := fun hz => D.first_ne (Subtype.ext hz)
  have hz := (smul_eq_zero.mp hc0).resolve_right hn
  rw [hz,zero_smul] at hc
  exact D.second_ne (Subtype.ext (congrArg Prod.snd hc.symm))

set_option maxHeartbeats 800000 in
theorem comparison : ∃ C : h.NormalizerComparison h', C.direction = D.direction ∧ C.equiv x = y := by
  let π := (ρ).comp (N).subtype
  let τ := (σ).comp ((N).subtype.comp (t).toMonoidHom)
  have hi (U : Submodule ℂ μ.module.Space) (hu : ∀ k : N, ∀ z ∈ U, π k z ∈ U) :
      U = ⊥ ∨ U = ⊤ := h.1.normalizer_irreducible U fun k hk => hu ⟨k,hk⟩
  have hj (U : Submodule ℂ μ'.module.Space) (hu : ∀ k : N, ∀ z ∈ U, τ k z ∈ U) :
      U = ⊥ ∨ U = ⊤ := by
    apply h'.1.normalizer_irreducible U
    intro k hk
    obtain ⟨j,hj⟩ := (t).surjective ⟨k,hk⟩
    change ∀ z ∈ U, σ (⟨k,hk⟩ : N).val z ∈ U
    rw [← hj]
    exact hu j
  have hx : x ≠ 0 := fun hz => D.first_ne (Subtype.ext hz)
  have hy : y ≠ 0 := fun hz => D.second_ne (Subtype.ext hz)
  obtain ⟨e,he,ha⟩ := equiv_of_proper_orbit π τ hi hj hx hy D.paired_orbit_proper
  exact ⟨⟨D.direction,e,ha⟩,rfl,he⟩

end MatchedLines

theorem exists_normalizerComparison : Nonempty (h.NormalizerComparison h') := by
  obtain ⟨D⟩ := h.exists_matchedLines h'
  exact ⟨D.comparison.choose⟩

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
