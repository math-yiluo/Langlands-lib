import Langlands.GroupTheory.CocycleExtension
import Langlands.Endoscopy.Rigid.DistinguishedCocycles
import Langlands.Endoscopy.Rigid.IsocrystalStatement

/-! # Existence of Kottwitz's distinguished extension of `Γ` by `𝔻`

The degree-indexed cocycles `c_n` of `Langlands.Endoscopy.Rigid.DistinguishedCocycles` assemble
into a `𝔻(K)`-valued normalized `2`-cocycle `ξ(σ, τ) = (c_{[Γ : N]}(σ, τ))_N`; the relations
`c_{rn}^r = c_n` are exactly the transition conditions of `𝔻`. The crossed product
`𝔻(K) ×_ξ Γ` (`Langlands.NormalizedTwoCocycle.Extension`) is then an extension of `Γ` by `𝔻(K)`
whose section `σ ↦ (1, σ)` has cocycle `ξ`, so its level-`N` projection has invariant
`1/[Γ : N]`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Distinguished

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

/-- The coefficient group of the extension defined by a normalized cocycle carries the subspace
topology. -/
theorem isEmbedding_inl {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] (c : NormalizedTwoCocycle G A) :
    Topology.IsEmbedding (NormalizedTwoCocycle.Extension.inl c) :=
  Topology.IsEmbedding.of_comp (NormalizedTwoCocycle.Extension.continuous_inl c)
    (NormalizedTwoCocycle.Extension.homeomorphProd c).continuous (isEmbedding_prodMkLeft (1 : G))

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- The Galois action `dAction` on `𝔻(K)` as a distributive action. -/
@[instance_reducible]
def dPointsAction : MulDistribMulAction (K ≃ₐ[F] K) (DPoints F K) where
  smul σ x := dAction σ x
  one_smul _ := Subtype.ext (funext fun _ => Units.ext rfl)
  mul_smul _ _ _ := Subtype.ext (funext fun _ => Units.ext rfl)
  smul_mul σ x y := map_mul (dAction σ) x y
  smul_one σ := map_one (dAction σ)

attribute [local instance] dPointsAction

omit [IsGalois F K] in
theorem smul_val_apply (σ : K ≃ₐ[F] K) (x : DPoints F K) (N : OpenNormalSubgroup (K ≃ₐ[F] K)) :
    (σ • x).val N = σ • x.val N :=
  Units.ext rfl

instance isTopologicalGroup_dPoints : IsTopologicalGroup (DPoints F K) := by
  let _ : TopologicalSpace Kˣ := ⊥
  have : DiscreteTopology Kˣ := ⟨rfl⟩
  exact inferInstance

instance continuousSMul_dPoints : ContinuousSMul (K ≃ₐ[F] K) (DPoints F K) := by
  let _ : TopologicalSpace Kˣ := ⊥
  have : DiscreteTopology Kˣ := ⟨rfl⟩
  refine ⟨continuous_induced_rng.2 (continuous_pi fun N => ?_)⟩
  have hb : IsLocallyConstant fun p : (K ≃ₐ[F] K) × DPoints F K => p.2.val N :=
    (IsLocallyConstant.iff_continuous _).2
      ((continuous_apply N).comp (continuous_subtype_val.comp continuous_snd))
  have h := isLocallyConstant_smul_units continuous_fst hb
  have he : (fun p : (K ≃ₐ[F] K) × DPoints F K => p.1 • p.2.val N) =
      fun p => (p.1 • p.2).val N :=
    funext fun p => (smul_val_apply p.1 p.2 N).symm
  rw [he] at h
  exact h.continuous

section Construction

variable (inv : cohomology (unitsModule F K) 2 ≃+ RationalModIntegers)
  (hdiv : ∀ n : ℕ, 0 < n → ∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a)

/-- The value `ξ(σ, τ) = (c_{[Γ : N]}(σ, τ))_N ∈ 𝔻(K)`. -/
def dCocycleFun (σ τ : K ≃ₐ[F] K) : DPoints F K :=
  ⟨fun N => degreeCocycle inv hdiv (N : Subgroup (K ≃ₐ[F] K)).index σ τ, fun N N' h => by
    have hrel := Subgroup.relIndex_mul_index h
    have hN := Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N)
    have hN' := index_ne_zero_of_openNormal N'
    rw [← hrel] at hN'
    have hr := Nat.pos_of_ne_zero (left_ne_zero_of_mul hN')
    change degreeCocycle inv hdiv (N' : Subgroup (K ≃ₐ[F] K)).index σ τ ^ _ = _
    rw [← hrel]
    exact degreeCocycle_pow inv hdiv hN hr σ τ⟩

theorem dCocycleFun_val (σ τ : K ≃ₐ[F] K) (N : OpenNormalSubgroup (K ≃ₐ[F] K)) :
    (dCocycleFun inv hdiv σ τ).val N =
      degreeCocycle inv hdiv (N : Subgroup (K ≃ₐ[F] K)).index σ τ :=
  rfl

/-- The `𝔻(K)`-valued normalized `2`-cocycle `ξ`. -/
def dCocycle : NormalizedTwoCocycle (K ≃ₐ[F] K) (DPoints F K) where
  toFun p := dCocycleFun inv hdiv p.1 p.2
  cocycle σ τ ρ := Subtype.ext (funext fun N => by
    simp only [Subgroup.coe_mul, Pi.mul_apply, smul_val_apply, dCocycleFun_val]
    rw [mul_comm]
    exact ((isTwoCocycle_degreeCocycle inv hdiv _).2 σ τ ρ).symm)
  normalized := Subtype.ext (funext fun N => degreeCocycle_one_left inv hdiv _ 1)

theorem continuous_dCocycle : Continuous (dCocycle inv hdiv) := by
  let _ : TopologicalSpace Kˣ := ⊥
  refine continuous_induced_rng.2 (continuous_pi fun N => ?_)
  exact (isTwoCocycle_degreeCocycle inv hdiv (N : Subgroup (K ≃ₐ[F] K)).index).1.continuous

/-- The extension `𝔻(K) ×_ξ Γ` of `Γ` by `𝔻(K)` defined by `ξ`. -/
def dExtension : DExtension F K where
  carrier := (dCocycle inv hdiv).Extension
  isTopologicalGroup :=
    NormalizedTwoCocycle.Extension.topologicalGroup _ (continuous_dCocycle inv hdiv)
  incl := NormalizedTwoCocycle.Extension.inl _
  continuous_incl := NormalizedTwoCocycle.Extension.continuous_inl _
  injective_incl := NormalizedTwoCocycle.Extension.inl_injective _
  isEmbedding_incl := isEmbedding_inl _
  proj := NormalizedTwoCocycle.Extension.projection _
  continuous_proj := NormalizedTwoCocycle.Extension.continuous_projection _
  surjective_proj := NormalizedTwoCocycle.Extension.projection_surjective _
  range_incl := NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection _
  conj_incl := NormalizedTwoCocycle.Extension.conjugate_inl _

theorem isDistinguished_dExtension : (dExtension inv hdiv).IsDistinguished inv := by
  refine ⟨NormalizedTwoCocycle.Extension.sectionMap (dCocycle inv hdiv), dCocycleFun inv hdiv,
    NormalizedTwoCocycle.Extension.continuous_sectionMap _,
    NormalizedTwoCocycle.Extension.projection_sectionMap _,
    fun σ τ => (NormalizedTwoCocycle.Extension.sectionMap_factorSet _ σ τ).symm, fun N => ?_⟩
  have hpos := Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N)
  have hc := isTwoCocycle_degreeCocycle inv hdiv (N : Subgroup (K ≃ₐ[F] K)).index
  refine (hasInvariant_iff inv hc _).2 ?_
  rw [← unitsClass_of hc]
  exact inv_unitsClass_degreeCocycle inv hdiv hpos

end Construction

/-- For an isomorphism `inv : H²(Γ, Kˣ) ≅ ℚ/ℤ` and a divisible `Kˣ`, there is an extension of `Γ`
by `𝔻(K)` whose level-`N` cocycles have invariant `1/[Γ : N]`. -/
theorem exists_isDistinguished (inv : cohomology (unitsModule F K) 2 ≃+ RationalModIntegers)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a) :
    ∃ E : DExtension F K, E.IsDistinguished inv :=
  ⟨dExtension inv hdiv, isDistinguished_dExtension inv hdiv⟩

end Langlands.Endoscopy.Rigid.Distinguished

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local Distinguished

/-- Kottwitz's distinguished extension of `Γ` by `𝔻` exists over every `p`-adic field. -/
theorem distinguishedExtensionExistence : DistinguishedExtensionExistenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed (k := F)
  refine exists_isDistinguished (Local.invariant F K) fun n hn a => ?_
  have : NeZero (n : K) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨b, hb⟩ := IsSepClosed.exists_pow_nat_eq (a : K) n
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hb
    exact a.ne_zero hb.symm
  exact ⟨Units.mk0 b hb0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hb])⟩

end Langlands.Endoscopy.Rigid
