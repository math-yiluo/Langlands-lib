import Langlands.Representation.RealReductive.VoganNormalizerFactor
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof

/-! # The inducing character space of a fine compact type -/

noncomputable section
namespace Langlands.RealReductive
open Module
universe u v w

/-- In a spanning family of character vectors, those of any fixed character
span its full character space. Test the claim on scalar matrix coefficients. -/
private theorem character_span {M V ι : Type*} [Group M] [AddCommGroup V] [Module ℂ V]
    (ρ : M → Module.End ℂ V) (x : ι → V) (c : ι → M →* ℂ)
    (hs : Submodule.span ℂ (Set.range x) = ⊤)
    (he : ∀ i m, ρ m (x i) = c i m • x i) (χ : M →* ℂ)
    (W : Submodule ℂ V) (hw : ∀ i, c i = χ → x i ∈ W)
    (y : V) (hy : ∀ m, ρ m y = χ m • y) : y ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro l hl
  let S := {f : M →* ℂ | f ≠ χ}
  let T := Submodule.span ℂ ((fun f : M →* ℂ => (f : M → ℂ)) '' S)
  let F : V →ₗ[ℂ] (M → ℂ) := LinearMap.pi fun m => l.comp (ρ m)
  have hf : Submodule.span ℂ (Set.range x) ≤ T.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hfi : F (x i) = l (x i) • (c i : M → ℂ) := by
      ext m
      change l (ρ m (x i)) = l (x i) * c i m
      rw [he,map_smul,smul_eq_mul,mul_comm]
    change F (x i) ∈ T
    rw [hfi]
    by_cases hh : c i = χ
    · rw [(W.mem_dualAnnihilator l).mp hl _ (hw i hh),zero_smul]; exact T.zero_mem
    · exact T.smul_mem _ (Submodule.subset_span ⟨c i,hh,rfl⟩)
  have hfy : F y = l y • (χ : M → ℂ) := by
    ext m
    change l (ρ m y) = l y * χ m
    rw [hy,map_smul,smul_eq_mul,mul_comm]
  by_contra hn
  apply (linearIndependent_monoidHom M ℂ).notMem_span_image (show χ ∉ S from fun h => h rfl)
  have hmem : F y ∈ T := hf (hs.ge (Submodule.mem_top (x := y)))
  rw [hfy] at hmem
  exact (T.smul_mem_iff hn).mp hmem

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) (hp : P.IsMinimal) (δ : P.zeroLeviSubgroup →* ℂˣ)

/-- The character of the zero Levi on the translate of a character vector. -/
def normalizerCharacter (k : P.compactWeylNormalizer) : P.zeroLeviSubgroup →* ℂ :=
  (Units.coeHom ℂ).comp (δ.comp (MonoidHom.mk' (fun m : P.zeroLeviSubgroup =>
    (⟨(k.val : G)⁻¹ * m * (k.val : G), P.conj_mem_zeroLeviSubgroup k.property m.property⟩ :
      P.zeroLeviSubgroup)) fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group)))

/-- The simultaneous character space for the restriction to the compact zero Levi. -/
def inducingCharacterSpace (μ : VoganCompactType.{u,v,w} R) : Submodule ℂ μ.module.Space :=
  ⨅ m : P.zeroLeviSubgroup, Module.End.eigenspace
    (μ.module.groupAction (P.zeroLeviToCompact hp m)) (δ m : ℂ)

theorem mem_inducingCharacterSpace (μ : VoganCompactType.{u,v,w} R) {x : μ.module.Space} :
    x ∈ P.inducingCharacterSpace hp δ μ ↔
      ∀ m : P.zeroLeviSubgroup, μ.module.groupAction (P.zeroLeviToCompact hp m) x = (δ m : ℂ) • x := by
  simp only [inducingCharacterSpace,Submodule.mem_iInf,Module.End.mem_eigenspace_iff]

theorem action_normalizerCharacter (μ : VoganCompactType.{u,v,w} R) {x : μ.module.Space}
    (hx : x ∈ P.inducingCharacterSpace hp δ μ) (k : P.compactWeylNormalizer) (m : P.zeroLeviSubgroup) :
    μ.module.groupAction (P.zeroLeviToCompact hp m) (μ.module.groupAction k x) =
      P.normalizerCharacter δ k m • μ.module.groupAction k x := by
  let b : P.zeroLeviSubgroup := ⟨(k.val : G)⁻¹ * m * (k.val : G),
    P.conj_mem_zeroLeviSubgroup k.property m.property⟩
  have he : P.zeroLeviToCompact hp m * k.val = k.val * P.zeroLeviToCompact hp b := by
    apply Subtype.ext
    change (m : G) * (k.val : G) = (k.val : G) * ((k.val : G)⁻¹ * m * (k.val : G))
    group
  rw [← Module.End.mul_apply,← map_mul,he,map_mul,Module.End.mul_apply,
    (P.mem_inducingCharacterSpace hp δ μ).mp hx b,map_smul]
  rfl

end ParabolicPair

namespace VoganCharacterData.IsFineCompactType
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactType Q P δ ν μ)
local notation "ρ" => μ.module.groupAction
set_option quotPrecheck false in
local notation "E" => P.inducingCharacterSpace h.1.isMinimal δ μ
local notation "χ" => MonoidHom.comp (Units.coeHom ℂ) δ

/-- Every nonzero vector in the inducing character space generates that space
under the stabilizer of the inducing character in the compact normalizer. -/
theorem character_cyclic {x : μ.module.Space} (hx : x ∈ E) (hn : x ≠ 0)
    (W : Submodule ℂ μ.module.Space)
    (hw : ∀ k : P.compactWeylNormalizer, P.normalizerCharacter δ k = χ → ρ k x ∈ W) : E ≤ W := by
  let f : P.compactWeylNormalizer → μ.module.Space := fun k => ρ k x
  let U := Submodule.span ℂ (Set.range f)
  have hu : U = ⊤ := by
    refine (h.normalizer_irreducible U ?_).resolve_left ?_
    · intro j hj y hy
      have hle : U ≤ U.comap (ρ j) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        change ρ j (ρ k x) ∈ U
        rw [← Module.End.mul_apply,← map_mul]
        exact Submodule.subset_span ⟨(⟨j,hj⟩ : P.compactWeylNormalizer) * k,rfl⟩
      exact hle hy
    · intro he
      have hmem : ρ 1 x ∈ U := Submodule.subset_span ⟨1,rfl⟩
      rw [map_one,Module.End.one_apply,he] at hmem
      exact hn hmem
  intro y hy
  exact character_span (fun m => ρ (P.zeroLeviToCompact h.1.isMinimal m)) f
    (P.normalizerCharacter δ) hu (P.action_normalizerCharacter h.1.isMinimal δ μ hx) χ W hw y
    ((P.mem_inducingCharacterSpace h.1.isMinimal δ μ).mp hy)

theorem character_stable (k : P.compactWeylNormalizer) (hk : P.normalizerCharacter δ k = χ)
    (x : μ.module.Space) (hx : x ∈ E) : ρ k x ∈ E := by
  apply (P.mem_inducingCharacterSpace h.1.isMinimal δ μ).mpr
  intro m
  rw [P.action_normalizerCharacter h.1.isMinimal δ μ hx k m,hk]
  rfl

set_option maxHeartbeats 600000 in
/-- Pairwise commutation on the inducing character space suffices for its
multiplicity to be one. Only commutation on this subspace is required. -/
theorem character_finrank_one {x : μ.module.Space} (hx : x ∈ E) (hn : x ≠ 0)
    (hc : ∀ k j : P.compactWeylNormalizer, P.normalizerCharacter δ k = χ →
      P.normalizerCharacter δ j = χ → ∀ y ∈ E, ρ k (ρ j y) = ρ j (ρ k y)) :
    finrank ℂ E = 1 := by
  let := μ.finite
  let v : E := ⟨x,hx⟩
  have hv : v ≠ 0 := fun he => hn (congrArg Subtype.val he)
  let : Nontrivial E := ⟨v,0,hv⟩
  have hspan : E ≤ Submodule.span ℂ {x} := by
    apply h.character_cyclic hx hn
    intro k hk
    let T : Module.End ℂ E := (ρ k).restrict (h.character_stable k hk)
    obtain ⟨c,hc'⟩ := Module.End.exists_eigenvalue T
    obtain ⟨y,hy⟩ := hc'.exists_hasEigenvector
    have he : ρ k y.val = c • y.val := congrArg Subtype.val hy.apply_eq_smul
    have hs : E ≤ Module.End.eigenspace (ρ k) c := by
      apply h.character_cyclic y.property (fun h0 => hy.2 (Subtype.ext h0))
      intro j hj
      rw [Module.End.mem_eigenspace_iff,hc k j hk hj y.val y.property,he,map_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c, (Module.End.mem_eigenspace_iff.mp (hs hx)).symm⟩
  refine finrank_eq_one_iff'.mpr ⟨v,hv,fun y => ?_⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hspan y.property)
  exact ⟨a,Subtype.ext ha⟩

end VoganCharacterData.IsFineCompactType

theorem VoganCharacterData.IsFineCompactLabel.inducingCharacterSpace_finrank
    {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
    {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
    {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
    (hc : ∀ k j : P.compactWeylNormalizer,
      P.normalizerCharacter δ k = (Units.coeHom ℂ).comp δ →
      P.normalizerCharacter δ j = (Units.coeHom ℂ).comp δ →
      ∀ y ∈ P.inducingCharacterSpace h.1.1.isMinimal δ μ,
        μ.module.groupAction k (μ.module.groupAction j y) = μ.module.groupAction j (μ.module.groupAction k y)) :
    finrank ℂ (P.inducingCharacterSpace h.1.1.isMinimal δ μ) = 1 := by
  obtain ⟨x,hx,he⟩ := h.2
  apply h.1.character_finrank_one _ hx hc
  exact (P.mem_inducingCharacterSpace _ _ _).mpr fun m => (he m).choose_spec

end Langlands.RealReductive
