import Langlands.Representation.RealReductive.CayleyWallLimitComparison
import Langlands.Representation.RealReductive.ComponentInductionSum

/-! # Orthogonal sums under induction of a scalar extension -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped InnerProductSpace Classical
namespace Langlands.RealReductive.HilbertRepresentation
universe v w i j k l m
variable {G : Type v} [Group G] [TopologicalSpace G] {ι : Type i} [Fintype ι]
  {δ : HilbertRepresentation.{v,w} G} {τ : ι → HilbertRepresentation.{v,j} G}
set_option maxHeartbeats 1000000

/-- Equivariant isometric embeddings with orthogonal images spanning the
whole space. The summands need not be irreducible. -/
def IsOrthogonalBlockSum (δ : HilbertRepresentation.{v,w} G)
    {ι : Type i} [Fintype ι] (τ : ι → HilbertRepresentation.{v,j} G) : Prop :=
  ∃ f : (a : ι) → (τ a).Space →ₗᵢ[ℂ] δ.Space,
    (∀ a g x, f a ((τ a).action g x) = δ.action g (f a x)) ∧
    (∀ a b, a ≠ b → ∀ x y, ⟪f a x, f b y⟫_ℂ = 0) ∧
    Function.Surjective (fun x : (a : ι) → (τ a).Space => ∑ a, f a (x a))

theorem IsOrthogonalSumOf.blocks (hs : δ.IsOrthogonalSumOf τ) : δ.IsOrthogonalBlockSum τ := by
  obtain ⟨j,hj,ho,h⟩ := hs
  exact ⟨j,fun a => (hj a).2,ho,h⟩

theorem IsOrthogonalBlockSum.refine_of_equiv (h : δ.IsOrthogonalBlockSum τ)
    {π : HilbertRepresentation.{v,k} G} {κ : ι → Type l} [∀ a, Fintype (κ a)]
    {ρ : (a : ι) → κ a → HilbertRepresentation.{v,m} G}
    (e : π.Space ≃ₗᵢ[ℂ] δ.Space) (he : ∀ g x, e (π.action g x) = δ.action g (e x))
    (hs : ∀ a, (τ a).IsOrthogonalSumOf (ρ a)) :
    π.IsOrthogonalSumOf (fun p : Sigma κ => ρ p.1 p.2) := by
  obtain ⟨j,hj,ho,h'⟩ := h
  exact isOrthogonalSumOf_sigma_of_equiv e he j hj ho h' hs

section Pointwise
variable {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private def pointwiseEmbedding (I : Type*) [Fintype I] (j : E →ₗᵢ[ℂ] F) :
    PiLp 2 (fun _ : I => E) →ₗᵢ[ℂ] PiLp 2 (fun _ : I => F) := by
  let f : PiLp 2 (fun _ : I => E) →ₗ[ℂ] PiLp 2 (fun _ : I => F) :=
    { toFun := fun x => WithLp.toLp 2 (fun q => j (x q))
      map_add' := fun x y => PiLp.ext fun q => map_add j (x q) (y q)
      map_smul' := fun r x => PiLp.ext fun q => map_smul j r (x q) }
  refine ⟨f,fun x => ?_⟩
  have h : ⟪f x,f x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun q _ => j.inner_map_map (x q) (x q)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [inner_self_eq_norm_sq] using congrArg (fun z : ℂ => RCLike.re z) h

private theorem pointwiseEmbedding_apply (j : E →ₗᵢ[ℂ] F) (x : PiLp 2 (fun _ : I => E)) (q : I) :
    pointwiseEmbedding I j x q = j (x q) := rfl
end Pointwise

variable {H U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
  {hU : H ≤ U} {c : U} {b : ℂ} {σ : HilbertRepresentation.{v,k} H}
  {ρ : ι → HilbertRepresentation.{v,l} H}

/-- Pass an orthogonal splitting through a common scalar extension and
finite-index induction, without assuming any irreducibility at the output. -/
theorem IsScalarExtensionInduction.orthogonalBlocks
    (h : IsScalarExtensionInduction hU c b σ δ)
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * c.val)
    (hs : σ.IsOrthogonalBlockSum ρ)
    (ht : ∀ a, IsScalarExtensionInduction hU c b (ρ a) (τ a)) : δ.IsOrthogonalBlockSum τ := by
  obtain ⟨π,hπ,hc,e,he⟩ := h
  choose r hr hrc d hd using ht
  obtain ⟨j,hj,ho,hsum⟩ := hs
  have hj' (a : ι) (g : U) (x : (ρ a).Space) : j a (r a g x) = π g (j a x) := by
    obtain ⟨y,hy|hy⟩ := hg g
    · rw [show g = Subgroup.inclusion hU y from Subtype.ext hy, hr, hπ, hj]
    · rw [show g = Subgroup.inclusion hU y * c from Subtype.ext hy, map_mul, map_mul, hr, hπ,
        mul_apply_eq_comp, mul_apply_eq_comp, hrc, hc, hj, map_smul (j a)]
  let J (a : ι) := e.symm.toLinearIsometry.comp
    ((pointwiseEmbedding (G ⧸ U) (j a)).comp (d a).toLinearIsometry)
  have hJ (a : ι) (x : (τ a).Space) (q : G ⧸ U) : e (J a x) q = j a (d a x q) := by
    change e (e.symm (pointwiseEmbedding (G ⧸ U) (j a) (d a x))) q = _
    rw [e.apply_symm_apply,pointwiseEmbedding_apply]
  refine ⟨J,?_,?_,?_⟩
  · intro a g x
    apply e.injective
    apply PiLp.ext
    intro q
    rw [hJ,hd,he,finiteIndexInducedAction_apply,finiteIndexInducedAction_apply,hJ,hj']
  · intro a a' haa x y
    rw [← e.inner_map_map,PiLp.inner_apply]
    exact Finset.sum_eq_zero fun q _ => by rw [hJ,hJ,ho a a' haa]
  · intro y
    choose x hx using fun q : G ⧸ U => hsum (e y q)
    let z (a : ι) : PiLp 2 (fun _ : G ⧸ U => (ρ a).Space) := WithLp.toLp 2 (fun q => x q a)
    refine ⟨fun a => (d a).symm (z a),?_⟩
    change ∑ a, J a ((d a).symm (z a)) = y
    apply e.injective
    rw [map_sum]
    apply PiLp.ext
    intro q
    let p : PiLp 2 (fun _ : G ⧸ U => σ.Space) →ₗ[ℂ] σ.Space := PiLp.projₗ 2 _ q
    change p (∑ a, e (J a ((d a).symm (z a)))) = e y q
    rw [map_sum]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (hx q)
    change e (J a ((d a).symm (z a))) q = j a (x q a)
    rw [hJ,(d a).apply_symm_apply]

/-- If the sign generator belongs to `H`, its prescribed scalar acts on
each subrepresentation of the inducing representation. -/
theorem IsScalarExtensionInduction.scalar_on_subrepresentation
    (h : IsScalarExtensionInduction hU c b σ δ) {π : HilbertRepresentation.{v,l} H}
    (j : π.Space →ₗᵢ[ℂ] σ.Space) (hj : ∀ g x, j (π.action g x) = σ.action g (j x))
    (hc : c.val ∈ H) (x : π.Space) : π.action ⟨c.val,hc⟩ x = b • x := by
  obtain ⟨r,hr,hb,_⟩ := h
  apply j.injective
  rw [hj,← hr,map_smul]
  exact hb _

end Langlands.RealReductive.HilbertRepresentation
