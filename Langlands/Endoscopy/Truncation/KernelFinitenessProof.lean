import Langlands.Endoscopy.Truncation.KernelFiniteness
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-!
# Local finiteness of kernel sums modulo the split centre

`kernelFiniteness` proves `KernelFinitenessStatement`. Write `A = G(𝔸_F)`, `Γ` for the rational
image and `Z` for the positive split centre `A_G`. For a test `f` supported in `Z K` with `K`
compact, the projection `normOneEndo` of `A` onto its norm-one subgroup along `Z` kills `Z` and
fixes `Γ`, so every `δ ∈ Γ` with `f (x⁻¹ δ θ(y)) ≠ 0`, `x ∈ C`, `y ∈ D`, lies in the compact
set `P(C) P(K) P(θ D)⁻¹`; discreteness of `Γ` gives finiteness (`finite_support`). Local
finiteness gives joint continuity (`continuous_uncurry_column`), centrality of `Z` gives the
central characters, and reindexing `Γ` by `δ ↦ b δ` gives the twisted form
(`twistedKernel_comp`, `finite_support_comp`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme Global AdelicGroupPoints ArthurTruncation TraceFormula RationalPullback

namespace KernelFinitenessProof

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => rationalSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G

/-- The projection of `G(𝔸)` to its norm-one subgroup along the positive split centre,
`RestrictionSplitCentre.canonicalNormOneProjection`, followed by the inclusion. -/
def normOneEndo (hG : IsConnectedReductive G) : A →* A :=
  (normOneSubgroup F G).subtype.comp (RestrictionSplitCentre.canonicalNormOneProjection hG)

/-- The projection is continuous: it is a coordinate of the inverse of the topological
isomorphism `RestrictionSplitCentre.intrinsicNormOneDecomposition`. -/
theorem continuous_normOneEndo (hG : IsConnectedReductive G) :
    Continuous (normOneEndo hG) := by
  change Continuous fun g : A =>
    (((RestrictionSplitCentre.intrinsicNormOneDecomposition F G hG).symm g).2 : A)
  exact continuous_subtype_val.comp (continuous_snd.comp
    (RestrictionSplitCentre.intrinsicNormOneDecomposition F G hG).symm.continuous)

/-- The projection kills the positive split centre. -/
theorem normOneEndo_centre (hG : IsConnectedReductive G) (z : Z) :
    normOneEndo hG z.val = 1 := by
  obtain ⟨a, rfl⟩ := (RestrictionSplitCentre.positiveCentreEquiv F G hG).surjective z
  have he : RestrictionSplitCentre.intrinsicNormOneDecomposition F G hG (a, 1) =
      (RestrictionSplitCentre.positiveCentreEquiv F G hG a).val := by
    rw [RestrictionSplitCentre.intrinsicNormOneDecomposition_apply,
      RestrictionSplitCentre.positiveCentreEquiv_coe]
    simp
  change (((RestrictionSplitCentre.intrinsicNormOneDecomposition F G hG).symm _).2 : A) = 1
  rw [← he, ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- The projection fixes the rational points, which have norm one by the product formula
(`rationalSubgroup_le_normOneSubgroup`). -/
theorem normOneEndo_rational (hG : IsConnectedReductive G) (δ : Γ) :
    normOneEndo hG δ.val = δ.val :=
  congrArg Subtype.val (RestrictionSplitCentre.canonicalNormOneProjection_coe hG
    ⟨δ.val, rationalSubgroup_le_normOneSubgroup F G δ.property⟩)

/-- Uniform finiteness of the rational sum for a function supported in `Z K` with `K`
compact and any continuous map `θ` in the second variable. -/
theorem finite_support (hG : IsConnectedReductive G) {f : A → ℂ} {K : Set A}
    (hK : IsCompact K) (hf : ∀ g, f g ≠ 0 → ∃ z : Z, ∃ c ∈ K, g = z.val * c)
    {θ : A → A} (hθ : Continuous θ) {C D : Set A} (hC : IsCompact C) (hD : IsCompact D) :
    {δ : Γ | ∃ x ∈ C, ∃ y ∈ D, f (x⁻¹ * δ.val * θ y) ≠ 0}.Finite := by
  set P := normOneEndo hG with hP
  have hPc : Continuous P := continuous_normOneEndo hG
  have hS : IsCompact ((fun t : A × A × A => P t.1 * P t.2.1 * (P (θ t.2.2))⁻¹) ''
      (C ×ˢ K ×ˢ D)) :=
    (hC.prod (hK.prod hD)).image
      (((hPc.comp continuous_fst).mul (hPc.comp (continuous_fst.comp continuous_snd))).mul
        (hPc.comp (hθ.comp (continuous_snd.comp continuous_snd))).inv)
  have ht := Subgroup.tendsto_coe_cofinite_of_isDiscrete (rationalSubgroup F G)
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
  have hfin := ht hS.compl_mem_cocompact
  rw [Filter.mem_map, Filter.mem_cofinite] at hfin
  refine hfin.subset ?_
  rintro δ ⟨x, hx, y, hy, hne⟩
  obtain ⟨z, c, hc, hzc⟩ := hf _ hne
  simp only [Set.mem_compl_iff, Set.mem_preimage, not_not]
  refine ⟨(x, c, y), ⟨hx, hc, hy⟩, ?_⟩
  have key : P (x⁻¹ * δ.val * θ y) = P c := by
    rw [hzc, map_mul, hP, normOneEndo_centre hG z, one_mul]
  dsimp only
  rw [← key, map_mul, map_mul, map_inv, hP, normOneEndo_rational hG δ]
  group

/-- The kernel is jointly continuous: near each point it is a finite sum. -/
theorem continuous_uncurry_column (hG : IsConnectedReductive G) {f : A → ℂ}
    (hfc : Continuous f) {K : Set A} (hK : IsCompact K)
    (hf : ∀ g, f g ≠ 0 → ∃ z : Z, ∃ c ∈ K, g = z.val * c) :
    Continuous (Function.uncurry (column f)) := by
  have hc : ∀ δ : Γ, Continuous fun p : A × A => f (p.2⁻¹ * δ.val * MonoidHom.id A p.1) :=
    fun δ => hfc.comp ((continuous_snd.inv.mul continuous_const).mul continuous_fst)
  have hlf : LocallyFinite fun δ : Γ =>
      Function.support fun p : A × A => f (p.2⁻¹ * δ.val * MonoidHom.id A p.1) := by
    intro p
    obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds p.1
    obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds p.2
    refine ⟨B ×ˢ C, prod_mem_nhds hB hC,
      (finite_support hG hK hf (θ := MonoidHom.id A) continuous_id hCc hBc).subset ?_⟩
    rintro δ ⟨q, hq, hqBC⟩
    exact ⟨q.2, hqBC.2, q.1, hqBC.1, hq⟩
  have heq : Function.uncurry (column f) =
      fun p : A × A => ∑ᶠ δ : Γ, f (p.2⁻¹ * δ.val * MonoidHom.id A p.1) := by
    funext p
    show ∑' δ : Γ, f (p.2⁻¹ * δ.val * MonoidHom.id A p.1) = _
    refine tsum_eq_finsum ((finite_support hG hK hf (θ := MonoidHom.id A) continuous_id
      (isCompact_singleton (x := p.2)) (isCompact_singleton (x := p.1))).subset ?_)
    intro δ hδ
    exact ⟨p.2, rfl, p.1, rfl, hδ⟩
  rw [heq]
  exact continuous_finsum hc hlf

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Left translation of the first variable by a central element. -/
theorem column_mul_central_left (f : A → ℂ) {z : A} (hz : ∀ g : A, g * z = z * g) (y x : A) :
    column f y (z * x) = ∑' δ : Γ, f (z⁻¹ * (x⁻¹ * δ.val * y)) := by
  unfold column twistedKernel
  refine tsum_congr fun δ => congrArg f ?_
  have hz' : x⁻¹ * z⁻¹ = z⁻¹ * x⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, hz x]
  rw [mul_inv_rev, hz', MonoidHom.id_apply]
  simp only [mul_assoc]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Left translation of the second variable by a central element. -/
theorem column_mul_central_right (f : A → ℂ) {z : A} (hz : ∀ g : A, g * z = z * g) (y x : A) :
    column f (z * y) x = ∑' δ : Γ, f (z * (x⁻¹ * δ.val * y)) := by
  unfold column twistedKernel
  refine tsum_congr fun δ => congrArg f ?_
  rw [MonoidHom.id_apply, ← mul_assoc, hz]
  simp only [mul_assoc]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The twisted sum for `f ∘ b` with twist `b⁻¹` is the ordinary kernel at `(b x, y)`. -/
theorem twistedKernel_comp (b : A ≃ₜ* A) (hb : ∀ x, b x ∈ Γ ↔ x ∈ Γ) (f : A → ℂ) (x y : A) :
    twistedKernel Γ b.symm (f ∘ b) x y = column f y (b x) := by
  let e : Γ ≃ Γ :=
    { toFun := fun δ => ⟨b δ.val, (hb δ.val).2 δ.property⟩
      invFun := fun δ => ⟨b.symm δ.val, (hb _).1 (by simp)⟩
      left_inv := fun δ => Subtype.ext (by simp)
      right_inv := fun δ => Subtype.ext (by simp) }
  unfold column twistedKernel
  refine Eq.trans ?_ (Equiv.tsum_eq e _)
  refine tsum_congr fun δ => ?_
  simp [e]

/-- Uniform finiteness of the twisted sum for `f ∘ b` with twist `b⁻¹`. -/
theorem finite_support_comp (hG : IsConnectedReductive G) {f : A → ℂ} {K : Set A}
    (hK : IsCompact K) (hf : ∀ g, f g ≠ 0 → ∃ z : Z, ∃ c ∈ K, g = z.val * c)
    (b : A ≃ₜ* A) (hb : ∀ x, b x ∈ Γ ↔ x ∈ Γ) : FiniteKernel b.symm (f ∘ b) := by
  intro C D hC hD
  have hfin := finite_support hG hK hf (θ := MonoidHom.id A) continuous_id
    (hC.image b.continuous) hD
  let r : Γ → Γ := fun δ => ⟨b δ.val, (hb δ.val).2 δ.property⟩
  have hr : Function.Injective r := fun δ₁ δ₂ h =>
    Subtype.ext (b.injective (congrArg Subtype.val h))
  refine (Set.Finite.preimage hr.injOn hfin).subset ?_
  rintro δ ⟨x, hx, y, hy, hne⟩
  refine ⟨b x, ⟨x, hx, rfl⟩, y, hy, ?_⟩
  simpa [r] using hne

/-- Each column is measurable, bounded on compact sets and invariant under `Γ`. -/
theorem column_isLocallyBoundedInvariant (hG : IsConnectedReductive G) {f : A → ℂ}
    (hfc : Continuous f) {K : Set A} (hK : IsCompact K)
    (hf : ∀ g, f g ≠ 0 → ∃ z : Z, ∃ c ∈ K, g = z.val * c) (y : A) :
    IsLocallyBoundedInvariant Γ (column f y) := by
  have hcol : Continuous (column f y) :=
    (continuous_uncurry_column hG hfc hK hf).uncurry_left y
  refine ⟨hcol.measurable, fun C hC => ?_, fun g hg x =>
    twistedKernel_left_mul_left _ _ f ⟨g, hg⟩ x y⟩
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hcol.continuousOn
  exact ⟨M, hM⟩

/-- Each column is a section with central character `χ`. -/
theorem column_isSection {χ : Z →* Circle} {f : A → ℂ}
    (hχ : ∀ (z : Z) (x : A), f (z.val * x) = (↑(χ z)⁻¹ : ℂ) * f x)
    (hZ : ∀ (z : Z) (g : A), g * z.val = z.val * g) (y : A) :
    IsSection χ (column f y) := by
  refine ⟨⟨column f y, fun g x => twistedKernel_left_mul_left _ _ f g x y⟩, rfl, ?_⟩
  intro z x
  change column f y (z.val * x) = (χ z : ℂ) * column f y x
  rw [column_mul_central_left f (hZ z) y x]
  have h : ∀ w, f ((z.val)⁻¹ * w) = (χ z : ℂ) * f w := by
    intro w
    simpa [map_inv] using hχ z⁻¹ w
  simp only [h]
  rw [tsum_mul_left]
  rfl

/-- Each row is a section with central character `χ⁻¹`. -/
theorem row_isSection {χ : Z →* Circle} {f : A → ℂ}
    (hχ : ∀ (z : Z) (x : A), f (z.val * x) = (↑(χ z)⁻¹ : ℂ) * f x)
    (hZ : ∀ (z : Z) (g : A), g * z.val = z.val * g) (x : A) :
    IsSection χ⁻¹ (fun y => column f y x) := by
  refine ⟨⟨fun y => column f y x, fun g y =>
    twistedKernel_left_mul_right _ (MonoidHom.id _) f (fun _ h => h) g x y⟩, rfl, ?_⟩
  intro z y
  change column f (z.val * y) x = ((χ⁻¹ : Z →* Circle) z : ℂ) * column f y x
  rw [column_mul_central_right f (hZ z) y x]
  simp only [hχ z]
  rw [tsum_mul_left, MonoidHom.inv_apply]
  rfl

end KernelFinitenessProof

open KernelFinitenessProof in
/-- Local finiteness, continuity, invariance and central characters of the geometric kernel for
tests compactly supported modulo the split centre, and its twisted form. -/
theorem kernelFiniteness : KernelFinitenessStatement := by
  intro F _ _ G _ _ _ hG χ f hf
  obtain ⟨K, hK, hfK⟩ := hf.support
  have hZ : ∀ (z : RestrictionSplitCentre.canonicalSubgroup F G) (g : AdelicGroupPoints F G),
      g * z.val = z.val * g := fun z g =>
    Subgroup.mem_center_iff.mp
      (RestrictionSplitCentre.canonicalSubgroup_le_center F G z.property) g
  exact ⟨fun C D hC hD => finite_support hG hK hfK (ContinuousMulEquiv.refl _).continuous hC hD,
    continuous_uncurry_column hG hf.continuous hK hfK,
    fun y => ⟨column_isLocallyBoundedInvariant hG hf.continuous hK hfK y,
      column_isSection hf.character hZ y⟩,
    fun x => row_isSection hf.character hZ x,
    fun b hb => ⟨finite_support_comp hG hK hfK b hb, twistedKernel_comp b hb f⟩⟩

end Langlands.Endoscopy.Truncation
