import Langlands.Covering.KazhdanPatterson.KPLeviScalarAveraging
import Langlands.Covering.KazhdanPatterson.KPLeviTensorEvaluation
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviTensorDecomposition
import Langlands.Representation.Clifford.CoinductionDescent

/-! # Spherical tensor evaluation from the common power subgroup -/
noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.Representation Langlands.Compact

namespace KPScalarGeneration

variable {H G L V W : Type*} [Group H] [Group G] [Group L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {α : H →* G} {β : H →* L} {τ : Representation ℂ G V} {ρ : Representation ℂ L W}

/-- Generation by the image and centralizer implies normality of the image. -/
theorem normal (ha : KPScalarGeneration α) : α.range.Normal := by
  constructor
  rintro _ ⟨h,rfl⟩ g
  obtain ⟨a,s,rfl,hs⟩ := ha g
  refine ⟨a * h * a⁻¹,?_⟩
  rw [map_mul,map_mul,map_inv,mul_inv_rev, mul_assoc (α a) s, (hs h).eq]
  group

/-- The restriction is semisimple if the image has finite index. -/
theorem semisimple (ha : KPScalarGeneration α) (hf : α.range.FiniteIndex)
    (hi : τ.IsIrreducible) : IsSemisimpleRepresentation (τ.comp α) := by
  have := ha.normal
  exact (Langlands.Clifford.isSemisimpleRepresentation_comp_iff α.rangeRestrict α.rangeRestrict_surjective
    (τ.comp α.range.subtype)).mpr
    (FiniteIndexRestriction.isSemisimpleRepresentation_comp τ α.range hi)

private theorem reverse_aux {σ : Representation ℂ H V} {θ : Representation ℂ H W}
    [σ.IsSemisimpleRepresentation] [θ.IsSemisimpleRepresentation]
    (f : IntertwiningMap θ σ) (hf : ∃ w, f w ≠ 0) :
    ∃ T : V →ₗ[ℂ] W, (∃ v, T v ≠ 0) ∧ ∀ h v, T (σ h v) = θ h (T v) := by
  obtain ⟨C,hC⟩ := exists_isCompl (IntertwiningMap.ker θ σ f)
  have hdis : Disjoint (LinearMap.ker f.toLinearMap) C.toSubmodule := by
    rw [disjoint_iff]
    exact congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
  let F : IntertwiningMap C.toRepresentation σ :=
    (f.toLinearMap.comp C.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap _ _
      (fun h w => IntertwiningMap.isIntertwining θ σ f h w.val)
  have hi : Function.Injective F := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hdis
    · rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact huv
    · exact C.toSubmodule.sub_mem u.property v.property
  obtain ⟨R,hR⟩ := TensorDecomposition.exists_intertwining_retraction F hi
  refine ⟨C.toSubmodule.subtype.comp R.toLinearMap,?_,fun h v => congrArg Subtype.val
    (IntertwiningMap.isIntertwining _ _ R h v)⟩
  obtain ⟨w,hw⟩ := hf
  have hsup : LinearMap.ker f.toLinearMap ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := w) :
    w ∈ LinearMap.ker f.toLinearMap ⊔ C.toSubmodule)
  refine ⟨F ⟨b,hb⟩,?_⟩
  change (R (F ⟨b,hb⟩)).val ≠ 0
  rw [hR]
  change b ≠ 0
  rintro rfl
  exact hw (by rw [add_zero]; exact ha)

/-- Nonvanishing in the opposite direction for restricted irreducibles. -/
theorem reverse (ha : KPScalarGeneration α) (hb : KPScalarGeneration β)
    (ha' : α.range.FiniteIndex) (hb' : β.range.FiniteIndex)
    (hi : τ.IsIrreducible) (hj : ρ.IsIrreducible) (f : W →ₗ[ℂ] V) (hf : ∃ w, f w ≠ 0)
    (he : ∀ h w, f (ρ (β h) w) = τ (α h) (f w)) :
    ∃ T : V →ₗ[ℂ] W, (∃ v, T v ≠ 0) ∧ ∀ h v, T (τ (α h) v) = ρ (β h) (T v) := by
  have := ha.semisimple ha' hi
  have := hb.semisimple hb' hj
  exact reverse_aux (f.intertwiningMap_of_isIntertwiningMap (ρ.comp β) (τ.comp α) he) hf

end KPScalarGeneration

namespace KPLeviPresentation

open FiniteTensor

variable {G P H L : Type} [Group G] [Group P] [Group H] [Group L]
  {k : ℕ} {B : Fin k → Type} [∀ i, Group (B i)] (D : KPLeviPresentation G B P)
  (q : P →* L) (α : H →* L) (β : H →* ∀ i, B i)
  (U : Subgroup L) (S : Subgroup (∀ i, B i))

/-- A common factorization of the two Levi projections through a power subgroup,
up to scalar translations in the two indicated subgroups. -/
def ScalarFactorization : Prop := ∀ p : P, ∃ (h : H) (u : U) (s : S),
  q p = α h * u.val ∧ (fun i => D.b i p) = β h * s.val

variable {D q α β U S}
  {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {W : Fin k → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {τ : Representation ℂ G V} {σ : Representation ℂ L X}
  {ρ : ∀ i, Representation ℂ (B i) (W i)}

/-- An inducing evaluation and an intertwiner from the tensor of block restrictions
suffice for weighted tensor evaluation under simultaneous scalar factorization. -/
theorem ScalarFactorization.hasTensorMap (hd : D.ScalarFactorization q α β U S)
    (ha : KPScalarGeneration α) (hb : KPScalarGeneration β)
    (ha' : α.range.FiniteIndex) (hb' : β.range.FiniteIndex)
    (hi : σ.IsIrreducible) (hj : IsIrreducible (external ρ))
    (hu : ∀ u : U, ∀ h, Commute u.val (α h)) (hs : ∀ s : S, ∀ h, Commute s.val (β h))
    (hU : ∀ v, Finite (orbit (σ.comp U.subtype) v))
    (hS : ∀ w, Finite (orbit ((external ρ).comp S.subtype) w))
    (hy : ∃ y, y ≠ 0 ∧ y ∈ fixedVectors (external ρ) S)
    (f : PiTensorProduct ℂ W →ₗ[ℂ] X) (hf : ∃ w, f w ≠ 0)
    (he : ∀ h w, f (external ρ (β h) w) = σ (α h) (f w))
    (E : V →ₗ[ℂ] X) (hE : ∀ p v, E (τ (D.j p) v) = (D.w p : ℂ) • σ (q p) (E v))
    (x : V) (hx : E x ≠ 0) (hxu : E x ∈ fixedVectors σ U) : D.HasTensorMap τ ρ x := by
  obtain ⟨T,ht,ht'⟩ := ha.reverse hb ha' hb' hi hj f hf he
  obtain ⟨Q,hQ,hQ',hQu,hQs⟩ := ha.exists_fixed_intertwiner hb hi hj U S hu hs hU hS
    (E x) hx hxu hy T ht ht'
  refine ⟨Q.comp E,hQ,?_⟩
  intro p v
  obtain ⟨h,u,s,h1,h2⟩ := hd p
  rw [LinearMap.comp_apply,hE,map_smul,LinearMap.comp_apply,h1,h2,map_mul,map_mul,
    Module.End.mul_apply,Module.End.mul_apply,hQ',hQu,hQs]

end KPLeviPresentation
end Langlands.KazhdanPatterson
