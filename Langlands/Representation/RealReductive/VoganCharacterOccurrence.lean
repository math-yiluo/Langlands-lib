import Langlands.Representation.RealReductive.VoganInducingMultiplicity
import Langlands.Representation.KFiniteDual

/-! # Detecting the inducing character in compact types -/

set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair
open scoped _root_.MonoidAlgebra
universe u v w z i t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable {P : ParabolicPair R} {hp : P.IsMinimal} {δ : P.zeroLeviSubgroup →* ℂˣ}
  {W : ModuleRep.{v,u,z} R.harishChandraPair} (e : P.CharacterEvaluation hp δ W)
  {μ : VoganCompactType.{u,v,w} R}

/-- The action of the compact zero Levi on a compact type of the ambient group. -/
def compactTypeRestriction (P : ParabolicPair R) (hp : P.IsMinimal)
    (μ : VoganCompactType.{u,v,w} R) : Representation ℂ P.zeroLeviSubgroup μ.module.Space :=
  μ.module.groupAction.comp (P.zeroLeviToCompact hp)

theorem semisimple_compactTypeRestriction (P : ParabolicPair R) (hp : P.IsMinimal)
    (μ : VoganCompactType.{u,v,w} R) :
    IsSemisimpleModule ℂ[P.zeroLeviSubgroup] (P.compactTypeRestriction hp μ).asModule := by
  let := P.compactSpace_zeroLeviSubgroup hp
  let := μ.finite
  apply KFiniteDual.isSemisimpleModule
  · intro x
    unfold Langlands.FiniteVectors.IsFiniteVector
    infer_instance
  · intro x l
    exact (μ.module.isGKModule.2.1 x l).comp (P.continuous_zeroLeviToCompact hp)

include e in
/-- Evaluation on a nonzero intertwiner gives a surjection to the character line. -/
theorem CharacterEvaluation.surjective {f : μ.intertwiners W} (hf : f ≠ 0) :
    Function.Surjective (e.ev.comp f.toLinearMap) := by
  obtain ⟨x,hx⟩ : ∃ x, e.ev (f x) ≠ 0 := by
    by_contra! hz
    apply hf
    ext y
    apply e.separates
    intro k
    change e.ev (W.groupAction k (f y)) = 0
    rw [← f.isIntertwining]
    exact hz _
  intro z
  refine ⟨(z / e.ev (f x)) • x,?_⟩
  change e.ev (f (_ • x)) = z
  rw [map_smul,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]

include e in
/-- The inducing eigenspace maps onto the line under evaluation on any
nonzero compact intertwiner. -/
theorem CharacterEvaluation.exists_eigenvector (hδ : Continuous δ) {f : μ.intertwiners W}
    (hf : f ≠ 0) : ∃ x ∈ P.inducingCharacterSpace hp δ μ, e.ev (f x) = 1 := by
  let ρ := P.compactTypeRestriction hp μ
  let χ := (HilbertRepresentation.ofCharacter δ hδ).toFrechet.linearRepresentation
  let l := e.ev.comp f.toLinearMap
  have hl (m : P.zeroLeviSubgroup) (x : μ.module.Space) : l (ρ m x) = χ m (l x) := by
    change e.ev (f (μ.module.groupAction (P.zeroLeviToCompact hp m) x)) = _
    rw [f.isIntertwining]
    exact e.covariant m (f x)
  let q := Representation.IntertwiningMap.equivLinearMapAsModule ρ χ
    (l.intertwiningMap_of_isIntertwiningMap ρ χ hl)
  let := P.semisimple_compactTypeRestriction hp μ
  have hq : Function.Surjective q := e.surjective hf
  obtain ⟨s,hs⟩ := IsSemisimpleModule.lifting_property q hq
    (LinearMap.id : χ.asModule →ₗ[ℂ[P.zeroLeviSubgroup]] χ.asModule)
  let S := (Representation.IntertwiningMap.equivLinearMapAsModule χ ρ).symm s
  refine ⟨S (1 : ℂ),(P.mem_inducingCharacterSpace hp δ μ).mpr ?_,?_⟩
  · intro m
    refine (S.isIntertwining _ _ m (1 : ℂ)).symm.trans ?_
    exact map_smul S.toLinearMap (δ m : ℂ) (1 : ℂ)
  · exact LinearMap.congr_fun hs (χ.asModuleEquiv.symm (1 : ℂ))

end ParabolicPair

variable {ι : Type i} [Fintype ι]

theorem IsPairModuleDirectSum.occursIn_iff {X : ModuleRep.{v,u,w} R.harishChandraPair}
    {Y : ι → ModuleRep.{v,u,z} R.harishChandraPair} (h : IsPairModuleDirectSum X Y)
    (μ : VoganCompactType.{u,v,t} R) : μ.OccursIn X ↔ ∃ a, μ.OccursIn (Y a) := by
  classical
  refine ⟨h.exists_occursIn,?_⟩
  rintro ⟨a,f,hf⟩
  let e := h.compactIntertwinerEquiv μ
  refine ⟨e.symm (Pi.single a f),fun hz => hf ?_⟩
  have he : Pi.single a f = (0 : ∀ b, μ.intertwiners (Y b)) :=
    e.symm.injective (hz.trans (map_zero _).symm)
  have h0 := congrFun he a
  rw [Pi.single_eq_same] at h0
  exact h0

namespace VoganCharacterData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,t} Q.levi.group}
  {W : ModuleRep.{v,u,z} Q.levi.group.harishChandraPair}
  {Y : ι → ModuleRep.{v,u,z} Q.levi.group.harishChandraPair}

/-- Among fine types, occurrence in the inducing series detects exactly the
fine labels, equivalently the types containing the given character. -/
theorem IsFineCompactType.label_iff_occursIn (hm : γ.IsFineCompactType Q P δ ν μ)
    (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Y) :
    γ.IsFineCompactLabel Q P δ ν μ ↔ μ.OccursIn W := by
  refine ⟨fun h => (h.occursIn_inducing hi).1,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨_,hδ,_,π,_,_,_,_,_,hp,hW,_⟩ := hi
  obtain ⟨e⟩ := ParabolicPair.exists_characterEvaluation hm.1.isMinimal (π := π) hp hW
  obtain ⟨x,hx,he⟩ := e.exists_eigenvector hδ hf
  refine ⟨hm,x,?_,fun m => ⟨P.mem_maximalCompact_of_mem_zeroLeviSubgroup hm.1.isMinimal m.property,
    (P.mem_inducingCharacterSpace hm.1.isMinimal δ μ).mp hx m⟩⟩
  rintro rfl
  rw [map_zero,map_zero] at he
  exact zero_ne_one he

theorem IsFineCompactType.label_of_piece (hm : γ.IsFineCompactType Q P δ ν μ)
    (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Y)
    {a : ι} (ho : μ.OccursIn (Y a)) : γ.IsFineCompactLabel Q P δ ν μ := by
  apply (hm.label_iff_occursIn hi).mpr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hi
  exact (hs.occursIn_iff μ).mpr ⟨a,ho⟩

end VoganCharacterData
end Langlands.RealReductive
