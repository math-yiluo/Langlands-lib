import Langlands.Representation.RealReductive.CayleyWallConstituent

/-! # Recognition of finite-index induction by a smaller normal subgroup -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean ContinuousLinearMap
open scoped InnerProductSpace
namespace Langlands.RealReductive
universe v w i k l
set_option maxHeartbeats 1400000
variable {G : Type v} [Group G] {H V : Subgroup G} [H.Normal] [V.Normal]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Type i} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Disjointness of an action on a normal subgroup from its conjugates
by elements outside `V`. -/
def HasNoIntertwinersOutside (V : Subgroup G) (ρ : H →* (E →L[ℂ] E)) : Prop :=
  ∀ g ∉ V, ∀ T : E →L[ℂ] E,
    (∀ (h : H) x, T (ρ h x) = ρ (MulAut.conjNormal g h) (T x)) → T = 0

/-- In an irreducible action some translate gives a nonzero composite
between any two nonzero bounded maps. -/
theorem exists_nonzero_translated_composite
    {D : Type k} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {π : G →* (F →L[ℂ] F)} (hi : IsTopologicallyIrreducible π)
    (A : E →L[ℂ] F) (B : F →L[ℂ] D) (ha : A ≠ 0) (hb : B ≠ 0) :
    ∃ g, B.comp ((π g).comp A) ≠ 0 := by
  let U : Submodule ℂ F := ⨅ g, (B.comp (π g)).ker
  have hm (x : F) : x ∈ U ↔ ∀ g, B (π g x) = 0 := by
    unfold U
    rw [Submodule.mem_iInf]
    rfl
  have hc : IsClosed (U : Set F) := by
    unfold U
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun g => (B.comp (π g)).isClosed_ker
  have hv (g : G) (x : F) (hx : x ∈ U) : π g x ∈ U := by
    refine (hm _).mpr fun a => ?_
    rw [← mul_apply_eq_comp,← map_mul]
    exact (hm _).mp hx _
  have hU : U = ⊥ := (hi.2 U hc hv).resolve_right fun he => by
    apply hb
    ext x
    simpa using (hm x).mp (he ▸ Submodule.mem_top) 1
  by_contra! hz
  apply ha
  ext x
  have h : A x ∈ U := (hm _).mpr fun g => DFunLike.congr_fun (hz g) x
  exact (Submodule.mem_bot ℂ).mp (hU ▸ h)

variable [CompleteSpace E] [CompleteSpace F]
  {ρ : H →* (E →L[ℂ] E)} {π : V →* (F →L[ℂ] F)}

/-- A nonzero occurrence of a conjugate of the smaller action suffices
to rule out outside intertwiners for the larger irreducible action. -/
theorem HasNoIntertwinersOutside.of_occurrence (hd : HasNoIntertwinersOutside V ρ)
    (hle : H ≤ V) (hu : ∀ h x y, ⟪ρ h x,ρ h y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hi : IsTopologicallyIrreducible π) (hp : ∀ v x y, ⟪π v x,π v y⟫_ℂ = ⟪x,y⟫_ℂ)
    (x : G) (A : E →L[ℂ] F) (ha : A ≠ 0)
    (hA : ∀ (h : H) z, A (ρ h z) = π (Subgroup.inclusion hle (MulAut.conjNormal x h)) (A z)) :
    HasNoIntertwinersOutside V π := by
  intro g hg T hT
  by_contra ht
  let f := (Subgroup.inclusion hle).comp (MulAut.conjNormal x (H := H)).toMonoidHom
  have hB : ∀ (h : H) z, A.adjoint (π (f h) z) = ρ h (A.adjoint z) :=
    adjoint_mem_boundedIntertwiners ρ (π.comp f) hu (fun h => hp (f h)) ⟨A,hA⟩
  have hn : T.comp A ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_nonzero_translated_composite hi A T ha ht
    intro h
    apply hv
    ext z
    change T (π v (A z)) = 0
    rw [hT,show T (A z) = 0 from DFunLike.congr_fun h z,map_zero]
  have hb : A.adjoint ≠ 0 := fun h => ha (by simpa using congrArg ContinuousLinearMap.adjoint h)
  obtain ⟨v,hv⟩ := exists_nonzero_translated_composite hi (T.comp A) A.adjoint hn hb
  let a := x⁻¹ * ((v : G) * g) * x
  have ha' : a ∉ V := by
    intro h
    have h' : (v : G) * g ∈ V := by
      simpa only [a,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using
        (inferInstance : V.Normal).conj_mem _ h x
    exact hg (by simpa using V.mul_mem (V.inv_mem v.property) h')
  apply hv
  apply hd a ha'
  intro h z
  have he : v * MulAut.conjNormal g (f h) = f (MulAut.conjNormal a h) * v := by
    apply Subtype.ext
    change (v : G) * (g * (x * (h : G) * x⁻¹) * g⁻¹) = x * (a * (h : G) * a⁻¹) * x⁻¹ * v
    unfold a
    group
  change A.adjoint (π v (T (A (ρ h z)))) = ρ _ (A.adjoint (π v (T (A z))))
  rw [show A (ρ h z) = π (f h) (A z) from hA h z,hT,← mul_apply_eq_comp,← map_mul,he,
    map_mul,mul_apply_eq_comp,hB]

namespace HilbertRepresentation
variable [TopologicalSpace G] {δ : HilbertRepresentation.{v,k} G}

/-- Disjointness outside `V` transfers between two embedded actions,
without requiring the smaller embedding to land in the larger one. -/
theorem noIntertwinersOutside_of_embeddings (hi : δ.IsIrreducible) (hu : δ.IsUnitary)
    (hle : H ≤ V) (hd : HasNoIntertwinersOutside V ρ) (hr : Nontrivial E)
    (hp : IsTopologicallyIrreducible π) (i : F →ₗᵢ[ℂ] δ.Space) (j : E →ₗᵢ[ℂ] δ.Space)
    (hi' : ∀ (v : V) z, i (π v z) = δ.action v (i z))
    (hj : ∀ (h : H) z, j (ρ h z) = δ.action h (j z)) :
    HasNoIntertwinersOutside V π := by
  have hj₀ : j.toContinuousLinearMap ≠ 0 := by
    obtain ⟨z,hz⟩ := exists_ne (0 : E)
    exact fun h => hz (j.injective ((DFunLike.congr_fun h z).trans (map_zero j).symm))
  let : Nontrivial F := hp.1
  have hi₀ : i.toContinuousLinearMap.adjoint ≠ 0 := by
    obtain ⟨z,hz⟩ := exists_ne (0 : F)
    intro h
    apply hz
    have he : i.toContinuousLinearMap.adjoint (i z) = z := DFunLike.congr_fun i.adjoint_comp_self z
    rw [h] at he
    exact he.symm
  obtain ⟨x,hx⟩ := exists_nonzero_translated_composite hi j.toContinuousLinearMap
    i.toContinuousLinearMap.adjoint hj₀ hi₀
  have hu' (v : V) (y z : F) : ⟪π v y,π v z⟫_ℂ = ⟪y,z⟫_ℂ := by
    rw [← i.inner_map_map,hi',hi',hu,i.inner_map_map]
  have hadj : ∀ (v : V) z, i.toContinuousLinearMap.adjoint (δ.action v z) =
      π v (i.toContinuousLinearMap.adjoint z) :=
    adjoint_mem_boundedIntertwiners π (δ.action.comp V.subtype) hu' (fun v => hu v)
      ⟨i.toContinuousLinearMap,hi'⟩
  refine hd.of_occurrence hle ?_ hp hu' x _ hx ?_
  · intro h y z
    rw [← j.inner_map_map,hj,hj,hu,j.inner_map_map]
  · intro h z
    change i.toContinuousLinearMap.adjoint (δ.action x (j (ρ h z))) =
      π _ (i.toContinuousLinearMap.adjoint (δ.action x (j z)))
    rw [hj,← hadj,← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul]
    change i.toContinuousLinearMap.adjoint (δ.action (x * (h : G)) (j z)) =
      i.toContinuousLinearMap.adjoint (δ.action (x * (h : G) * x⁻¹ * x) (j z))
    rw [inv_mul_cancel_right]

/-- Suppose an embedded irreducible action extends to `V` by one scalar
coset. An embedded smaller action with no intertwiners outside `V`
then certifies that the full representation is induced from this extension. -/
theorem exists_scalarModel_of_embeddings [Fintype (G ⧸ V)]
    {K : Type l} [Group K] (f : K →* G) (hf : ∀ k, f k ∈ V) (c : V) (b : ℂ)
    (hgen : ∀ v : V, ∃ k, v.val = f k ∨ v.val = f k * c.val)
    (hi : δ.IsIrreducible) (hu : δ.IsUnitary) (hle : H ≤ V)
    (hd : HasNoIntertwinersOutside V ρ) (hr : Nontrivial E)
    {τ : K →* (F →L[ℂ] F)} (ht : IsTopologicallyIrreducible τ)
    (i : F →ₗᵢ[ℂ] δ.Space) (j : E →ₗᵢ[ℂ] δ.Space)
    (hi' : ∀ k z, i (τ k z) = δ.action (f k) (i z))
    (hj : ∀ (h : H) z, j (ρ h z) = δ.action h (j z))
    (hc : ∀ z, δ.action c (i z) = b • i z) :
    ∃ π : V →* (F →L[ℂ] F), (∀ k, π ⟨f k,hf k⟩ = τ k) ∧ (∀ z, π c z = b • z) ∧
      ∃ e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ V => F),
        ∀ g z, e (δ.action g z) = finiteIndexInducedAction V π g (e z) := by
  have he (v : V) : ∃ A : F →L[ℂ] F, ∀ z, i (A z) = δ.action v (i z) := by
    obtain ⟨k,h|h⟩ := hgen v
    · exact ⟨τ k, by rw [h]; exact hi' k⟩
    · exact ⟨b • τ k, fun z => by
        rw [h,map_mul,mul_apply_eq_comp,hc,map_smul,smul_apply,map_smul,hi']⟩
  choose A hA using he
  let π : V →* (F →L[ℂ] F) :=
    { toFun := A
      map_one' := by
        ext z
        apply i.injective
        rw [hA,Subgroup.coe_one,map_one,one_apply_eq_self,one_apply_eq_self]
      map_mul' := by
        intro x y
        ext z
        apply i.injective
        rw [hA,Subgroup.coe_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hA,hA] }
  have hπ (k : K) : π ⟨f k,hf k⟩ = τ k := by
    ext z
    exact i.injective ((hA _ z).trans (hi' k z).symm)
  have hp : IsTopologicallyIrreducible π := by
    refine ⟨ht.1,fun W hW hs => ht.2 W hW ?_⟩
    intro k z hz
    rw [← hπ]
    exact hs _ z hz
  have hu' (v : V) (y z : F) : ⟪π v y,π v z⟫_ℂ = ⟪y,z⟫_ℂ := by
    change ⟪A v y,A v z⟫_ℂ = _
    rw [← i.inner_map_map,hA,hA,hu,i.inner_map_map]
  have hdis := noIntertwinersOutside_of_embeddings hi hu hle hd hr hp i j hA hj
  refine ⟨π,hπ,fun z => i.injective ?_,exists_equiv_finiteIndexInducedAction_of_embedding V π δ hu'
    (isTopologicallyIrreducible_finiteIndexInducedAction V π hu' hp hdis) hi hu i hA⟩
  change i (A c z) = i (b • z)
  rw [hA,hc,map_smul]

end HilbertRepresentation
end Langlands.RealReductive
