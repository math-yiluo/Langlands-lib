import Langlands.Covering.KazhdanPatterson.KPRegularUniformInduction
import Langlands.Covering.KazhdanPatterson.RefinedCoveredInnerScalar
import Langlands.Covering.KazhdanPatterson.KPShapeLeviTransport

/-! # Regular central characters from distinct block-scalar eigenvalues -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

/-- Every element of the group of `n`-th roots of unity has `n`-th power one. -/
theorem rootsOfUnity_pow_self {F : Type u} [Field F] {n : ℕ} (z : rootsOfUnity n F) :
    z ^ n = 1 :=
  Subtype.ext z.property

section Uniform

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- The `n`-th power of the lifted scalar `a` in block `i` of the uniform covered Levi, as an
element of the center of `M̃_I`. -/
def kpUniformBlockScalarCenter (i : Fin m) (a : Fˣ) : Subgroup.center (kpStandardLevi σ I) :=
  ⟨⟨((coveredLeviBlockScalarPower B σ κ H c mB n i a : leviPreimage B σ) : σ.Extension), by
      rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
      exact (coveredLeviBlockScalarPower B σ κ H c mB n i a).property⟩, by
    refine Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_
    have hmem : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I → x ∈ leviPreimage B σ := by
      intro x hx
      rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv] at hx
      exact hx
    have hy : (y : σ.Extension) ∈ leviPreimage B σ := hmem _ y.property
    have hc := congrArg (fun t : leviPreimage B σ => (t : σ.Extension))
      (Subgroup.mem_center_iff.mp
        (coveredLeviBlockScalarPower_mem_center B σ κ H c mB n rootsOfUnity_pow_self i a)
        ⟨_, hy⟩)
    exact hc⟩

@[simp]
theorem coe_kpUniformBlockScalarCenter (i : Fin m) (a : Fˣ) :
    (((kpUniformBlockScalarCenter hd σ κ H c mB i a : kpStandardLevi σ I)) : σ.Extension) =
      ((coveredLeviBlockScalarPower B σ κ H c mB n i a : leviPreimage B σ) : σ.Extension) :=
  rfl

/-- Conjugating the central block scalar of block `i` by the canonical lift of a block
permutation `e` gives the central block scalar of block `e i`. -/
theorem kpUniformCenterConj_blockScalarCenter (e : Equiv.Perm (Fin m)) (i : Fin m) (a : Fˣ) :
    kpUniformCenterConj hd σ (kpUniformPermutationLift_normalizes_standard hd σ e)
        (kpUniformBlockScalarCenter hd σ κ H c mB i a) =
      kpUniformBlockScalarCenter hd σ κ H c mB (e i) a := by
  apply Subtype.ext
  apply Subtype.ext
  exact kpUniformPermutationLift_inv_conj_blockScalarPower hd σ κ H c mB rootsOfUnity_pow_self
    e i a

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ))

/-- A central character of the transported representation takes the eigenvalue of a lifted
block scalar power at the corresponding central element. -/
theorem centralCharacter_kpUniformBlockScalarCenter
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) (hnt : Nontrivial τ)
    (i : Fin m) (a : Fˣ) (z : ℂ)
    (hτ : letI := D.topology;
      ∀ v : τ, τ.representation (coveredLeviBlockScalarPower B σ κ H c mB n i a) v = z • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v) :
    (χ (kpUniformBlockScalarCenter hd σ κ H c mB i a) : ℂ) = z := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨v, hv⟩ := exists_ne (0 : τ)
  have hmap : kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)
      (kpUniformBlockScalarCenter hd σ κ H c mB i a : kpStandardLevi σ I) =
        coveredLeviBlockScalarPower B σ κ H c mB n i a :=
    Subtype.ext (kpShapeLeviEquiv_coe σ D _ _ _)
  have h1 := hχ (kpUniformBlockScalarCenter hd σ κ H c mB i a) v
  change τ.representation (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)
    (kpUniformBlockScalarCenter hd σ κ H c mB i a : kpStandardLevi σ I)) v = _ at h1
  rw [hmap, hτ] at h1
  exact (smul_left_injective ℂ hv h1).symm

/-- If the lifted block scalar powers `coveredLeviBlockScalarPower B σ κ H c mB n i a` act on a
nonzero representation `τ` of the uniform covered Levi by pairwise distinct scalars `z i`, then
every central character of `τ`, read on `M̃_I` through `kpShapeLeviEquiv`, is regular. -/
theorem isKPUniformRegularCharacter_of_blockScalarPower
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) (hnt : Nontrivial τ)
    (a : Fˣ) (z : Fin m → ℂ) (hz : Function.Injective z)
    (hτ : letI := D.topology; ∀ (i : Fin m) (v : τ),
      τ.representation (coveredLeviBlockScalarPower B σ κ H c mB n i a) v = z i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v) :
    IsKPUniformRegularCharacter hd σ χ := by
  have key : ∀ i, (χ (kpUniformBlockScalarCenter hd σ κ H c mB i a) : ℂ) = z i := fun i =>
    centralCharacter_kpUniformBlockScalarCenter hd σ κ H c mB D τ hnt i a (z i) (hτ i) χ hχ
  intro e e' h
  refine Equiv.ext fun i => hz ?_
  rw [← key (e i), ← key (e' i), ← kpUniformCenterConj_blockScalarCenter hd σ κ H c mB e i a,
    ← kpUniformCenterConj_blockScalarCenter hd σ κ H c mB e' i a]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) (h _)

/-- The form of `isKPUniformRegularCharacter_of_blockScalarPower` for an irreducible `τ`. -/
theorem isKPUniformRegularCharacter_of_blockScalarPower_of_isIrreducible
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ))
    (hirr : letI := D.topology; τ.IsIrreducible)
    (a : Fˣ) (z : Fin m → ℂ) (hz : Function.Injective z)
    (hτ : letI := D.topology; ∀ (i : Fin m) (v : τ),
      τ.representation (coveredLeviBlockScalarPower B σ κ H c mB n i a) v = z i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B)) τ),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v) :
    IsKPUniformRegularCharacter hd σ χ :=
  letI : TopologicalSpace σ.Extension := D.topology
  isKPUniformRegularCharacter_of_blockScalarPower hd σ κ H c mB D τ
    (IsSimpleModule.nontrivial (MonoidAlgebra ℂ (leviPreimage B σ)) τ.representation.asModule)
    a z hz hτ χ hχ

end Uniform

end Langlands.KazhdanPatterson
