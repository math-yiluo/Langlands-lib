import Langlands.Endoscopy.GenericIntertwining.BlockSliceChart
import Langlands.Endoscopy.GenericIntertwining.BlockCellCoordinates
import Langlands.Endoscopy.GenericIntertwining.BlockPairWindow
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # Product charts for the Jacquet cells of an adjacent pair -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
attribute [local instance] chartFieldMeasure chartFieldBorel chartCountable chartGLMeasure
  chartGLBorel

/-! ### Inversion roots of a permutation supported on a window -/

section Window

variable {N d : ℕ} (κ : Fin d ↪ Fin N) (σ : Equiv.Perm (Fin d))

theorem via_inv_image (a : Fin d) : (σ.viaFintypeEmbedding κ)⁻¹ (κ a) = κ (σ⁻¹ a) := by
  rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.viaFintypeEmbedding_apply_image]
  exact congrArg κ (σ.apply_symm_apply a).symm

theorem via_inv_of_notMem {x : Fin N} (hx : x ∉ Set.range κ) :
    (σ.viaFintypeEmbedding κ)⁻¹ x = x := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ κ hx).symm

variable {κ} in
theorem window_isInversionRoot_iff (hκ : StrictMono κ) (a b : Fin d) :
    IsInversionRoot (σ.viaFintypeEmbedding κ) (κ a, κ b) ↔ IsInversionRoot σ (a, b) := by
  change κ a < κ b ∧ (σ.viaFintypeEmbedding κ)⁻¹ (κ b) < (σ.viaFintypeEmbedding κ)⁻¹ (κ a) ↔
    a < b ∧ σ⁻¹ b < σ⁻¹ a
  rw [via_inv_image, via_inv_image, hκ.lt_iff_lt, hκ.lt_iff_lt]

/-- The range of `κ` is an interval. -/
def WindowConvex : Prop :=
  ∀ x y z : Fin N, x < y → y < z → x ∈ Set.range κ → z ∈ Set.range κ → y ∈ Set.range κ

variable {κ} in
/-- When the window is an interval, both coordinates of an inversion root of the extended
permutation lie in the window. -/
theorem window_isInversionRoot_mem (hconv : WindowConvex κ) {x y : Fin N}
    (h : IsInversionRoot (σ.viaFintypeEmbedding κ) (x, y)) :
    x ∈ Set.range κ ∧ y ∈ Set.range κ := by
  obtain ⟨hxy, hinv⟩ := h
  change (σ.viaFintypeEmbedding κ)⁻¹ y < (σ.viaFintypeEmbedding κ)⁻¹ x at hinv
  have hmem (z : Fin N) (hz : z ∈ Set.range κ) :
      (σ.viaFintypeEmbedding κ)⁻¹ z ∈ Set.range κ := by
    obtain ⟨a, rfl⟩ := hz
    exact ⟨σ⁻¹ a, (via_inv_image κ σ a).symm⟩
  by_cases hx : x ∈ Set.range κ <;> by_cases hy : y ∈ Set.range κ
  · exact ⟨hx, hy⟩
  · rw [via_inv_of_notMem κ σ hy] at hinv
    exact absurd (hconv _ _ _ hxy hinv hx (hmem x hx)) hy
  · rw [via_inv_of_notMem κ σ hx] at hinv
    exact absurd (hconv _ _ _ hinv hxy (hmem y hy) hy) hx
  · rw [via_inv_of_notMem κ σ hx, via_inv_of_notMem κ σ hy] at hinv
    exact absurd hxy (lt_asymm hinv)

variable {κ} in
/-- The inversion roots of `σ` correspond to those of its extension by the identity. -/
def windowRootEquiv (hκ : StrictMono κ) (hconv : WindowConvex κ) :
    InversionRoot σ ≃ InversionRoot (σ.viaFintypeEmbedding κ) :=
  Equiv.ofBijective
    (fun c => ⟨(κ c.val.1, κ c.val.2), (window_isInversionRoot_iff σ hκ _ _).mpr c.2⟩)
    ⟨fun c c' h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
      exact Subtype.ext (Prod.ext h'.1 h'.2),
     fun c => by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := window_isInversionRoot_mem σ hconv c.2
      refine ⟨⟨(a, b), (window_isInversionRoot_iff σ hκ a b).mp ?_⟩, ?_⟩
      · rw [ha, hb]
        exact c.2
      · apply Subtype.ext
        simp [ha, hb]⟩

theorem windowRootEquiv_val {hκ : StrictMono κ} {hconv : WindowConvex κ} (c : InversionRoot σ) :
    (windowRootEquiv σ hκ hconv c).val = (κ c.val.1, κ c.val.2) :=
  rfl

variable {κ} in
/-- A homomorphism placing a matrix in the window carries the inversion group of `σ` onto
the inversion group of its extension, compatibly with coordinates. -/
theorem window_val (hκ : StrictMono κ) (hconv : WindowConvex κ)
    (I : GeneralLinear d F.Carrier →* GeneralLinear N F.Carrier)
    (hin : ∀ h a b, I h (κ a) (κ b) = h a b)
    (hout : ∀ h x y, (x ∉ Set.range κ ∨ y ∉ Set.range κ) → I h x y = if x = y then 1 else 0)
    (x : inversionUnipotent F.Carrier σ) :
    ((inversionCoordinates (σ.viaFintypeEmbedding κ)).symm
      (inversionCoordinates σ x ∘ (windowRootEquiv σ hκ hconv).symm)).val = I x.val := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [inversionCoordinates_symm_entry]
  by_cases hr : a ∈ Set.range κ ∧ b ∈ Set.range κ
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hr
    rw [hin]
    by_cases h : IsInversionRoot σ (a, b)
    · have h' := (window_isInversionRoot_iff σ hκ a b).mpr h
      simp only [h', ↓reduceDIte]
      have hs : (windowRootEquiv σ hκ hconv).symm ⟨(κ a, κ b), h'⟩ = ⟨(a, b), h⟩ :=
        (Equiv.symm_apply_eq _).mpr rfl
      simp only [Function.comp_apply, hs, inversionCoordinates_apply]
    · have h' : ¬IsInversionRoot (σ.viaFintypeEmbedding κ) (κ a, κ b) :=
        mt (window_isInversionRoot_iff σ hκ a b).mp h
      simp only [h', ↓reduceDIte]
      rw [inversionUnipotent_entry_eq x.2 h]
      simp only [EmbeddingLike.apply_eq_iff_eq]
  · have h' : ¬IsInversionRoot (σ.viaFintypeEmbedding κ) (a, b) :=
      fun h => hr (window_isInversionRoot_mem σ hconv h)
    simp only [h', ↓reduceDIte]
    rw [hout _ _ _ (not_and_or.mp hr)]

end Window

/-! ### The product chart -/

section Chart

theorem inversionCoordinates_symm_reverseCoordinates {n : ℕ} (C : BlockShape n)
    (g : C.reverse.unipotentSubgroup F.Carrier) :
    ((inversionCoordinates C.reversePermutation.symm).symm (reverseCoordinates C g)).val =
      g.val := by
  change ((inversionCoordinates _).symm (inversionCoordinates _
    (Homeomorph.setCongr (congrArg SetLike.coe (reverse_unipotentSubgroup_eq (F := F) C)) g))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

variable {N d : ℕ} (B₀ : BlockShape N) (Q₀ : BlockShape d) (D : BlockShape N)
  {κ : Fin d ↪ Fin N} (hκ : StrictMono κ) (hconv : WindowConvex κ)
  (hperm : B₀.reversePermutation.symm =
    D.reversePermutation.symm * Equiv.Perm.viaFintypeEmbedding Q₀.reversePermutation.symm κ)
  (hlen : permutationInversionCount N
      (D.reversePermutation.symm * Equiv.Perm.viaFintypeEmbedding Q₀.reversePermutation.symm κ) =
    permutationInversionCount N D.reversePermutation.symm +
      permutationInversionCount N (Equiv.Perm.viaFintypeEmbedding Q₀.reversePermutation.symm κ))
  (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

/-- The product chart. A point `x` of the inner cell is placed in the window, in inversion
coordinates of the extended permutation, conjugated by the outer permutation and multiplied by
the point `y` of the outer cell. -/
def windowChart (xy : (jacquetCell F Q₀ μ).domain × (jacquetCell F D μ).domain) :
    (jacquetCell F B₀ μ).domain :=
  reversePoint B₀ hperm μ (inversionCoordinates _ (inversionProduct hlen
    ((inversionCoordinates _).symm
      (reverseCoordinates Q₀ xy.1 ∘ (windowRootEquiv Q₀.reversePermutation.symm hκ hconv).symm))
    ((inversionCoordinates _).symm (reverseCoordinates D xy.2))))

theorem windowChart_val (I : GeneralLinear d F.Carrier →* GeneralLinear N F.Carrier)
    (hin : ∀ h a b, I h (κ a) (κ b) = h a b)
    (hout : ∀ h x y, (x ∉ Set.range κ ∨ y ∉ Set.range κ) → I h x y = if x = y then 1 else 0)
    (x : (jacquetCell F Q₀ μ).domain) (y : (jacquetCell F D μ).domain) :
    (windowChart B₀ Q₀ D hκ hconv hperm hlen μ (x, y)).val =
      permutation N F.Carrier D.reversePermutation.symm * I x.val *
        (permutation N F.Carrier D.reversePermutation.symm)⁻¹ * y.val := by
  rw [windowChart, reversePoint_val, Homeomorph.symm_apply_apply, inversionProduct_val,
    inversionCoordinates_symm_reverseCoordinates]
  congr 3
  exact window_val Q₀.reversePermutation.symm hκ hconv I hin hout
    (Homeomorph.setCongr (congrArg SetLike.coe (reverse_unipotentSubgroup_eq (F := F) Q₀)) x)

theorem measurePreserving_windowChart :
    MeasurePreserving (windowChart B₀ Q₀ D hκ hconv hperm hlen μ)
      ((jacquetCell F Q₀ μ).μ.prod (jacquetCell F D μ).μ) (jacquetCell F B₀ μ).μ := by
  let r := windowRootEquiv Q₀.reversePermutation.symm hκ hconv
  have hsQ : SFinite (jacquetCell F Q₀ μ).μ := sFinite_jacquetCell Q₀ μ
  have hsD : SFinite (jacquetCell F D μ).μ := sFinite_jacquetCell D μ
  have h₁ := @MeasurePreserving.prod _ _ _ _ _ _ _ _ _ _ _ _ hsQ hsD _ _
    (measurePreserving_reverseCoordinates Q₀ μ) (measurePreserving_reverseCoordinates D μ)
  have h₂ := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) r
    (MeasurableEquiv.refl F.Carrier) (fun _ => MeasurePreserving.id μ)
  have hr : ⇑(MeasurableEquiv.arrowCongr' r (MeasurableEquiv.refl F.Carrier)) =
      fun X => X ∘ r.symm := rfl
  rw [hr] at h₂
  have h₂' := h₂.prod
    (MeasurePreserving.id (Measure.pi fun _ : InversionRoot D.reversePermutation.symm => μ))
  have h₃ := inversionProduct_measurePreserving hlen μ
  have h₄ := measurePreserving_reversePoint B₀ hperm μ
  have heq : windowChart B₀ Q₀ D hκ hconv hperm hlen μ =
      reversePoint B₀ hperm μ ∘ ((fun X => inversionCoordinates _ (inversionProduct hlen
        ((inversionCoordinates _).symm X.1) ((inversionCoordinates _).symm X.2))) ∘
        (Prod.map (fun X => X ∘ r.symm) id ∘
          Prod.map (reverseCoordinates Q₀) (reverseCoordinates D))) := rfl
  rw [heq]
  exact h₄.comp (h₃.comp (h₂'.comp h₁))

theorem continuous_windowChart_left (y : (jacquetCell F D μ).domain) :
    Continuous fun x => windowChart B₀ Q₀ D hκ hconv hperm hlen μ (x, y) := by
  have hA : Continuous fun x : (jacquetCell F Q₀ μ).domain =>
      (inversionCoordinates (Equiv.Perm.viaFintypeEmbedding Q₀.reversePermutation.symm κ)).symm
        (reverseCoordinates Q₀ x ∘ (windowRootEquiv Q₀.reversePermutation.symm hκ hconv).symm) :=
    (inversionCoordinates _).symm.continuous.comp
      ((continuous_pi fun c => continuous_apply _).comp (reverseCoordinates Q₀).continuous)
  have hP : Continuous fun x : (jacquetCell F Q₀ μ).domain => inversionProduct hlen
      ((inversionCoordinates (Equiv.Perm.viaFintypeEmbedding Q₀.reversePermutation.symm κ)).symm
        (reverseCoordinates Q₀ x ∘ (windowRootEquiv Q₀.reversePermutation.symm hκ hconv).symm))
      ((inversionCoordinates D.reversePermutation.symm).symm (reverseCoordinates D y)) :=
    (((continuous_const.mul (continuous_subtype_val.comp hA)).mul continuous_const).mul
      continuous_const).subtype_mk _
  exact (continuous_reversePoint B₀ hperm μ).comp ((inversionCoordinates _).continuous.comp hP)

include hκ hconv hperm hlen in
/-- The window chart is a Jacquet chart for the inner cell, with the outer cell as outer
variable. -/
theorem windowChart_jacquetChart (ψ : UnitaryAdditiveCharacter F.Carrier)
    (I : GeneralLinear d F.Carrier →* GeneralLinear N F.Carrier)
    (δ : GeneralLinear d F.Carrier →* ℂˣ)
    (hin : ∀ h a b, I h (κ a) (κ b) = h a b)
    (hout : ∀ h x y, (x ∉ Set.range κ ∨ y ∉ Set.range κ) → I h x y = if x = y then 1 else 0)
    (hlong : long F B₀ = long F D * I (long F Q₀))
    (hconj : ∀ h, long F D * I h * (long F D)⁻¹ =
      permutation N F.Carrier D.reversePermutation.symm * I h *
        (permutation N F.Carrier D.reversePermutation.symm)⁻¹)
    (hchar : ∀ (x : upperUnipotent d F.Carrier)
      (hx : long F D * I x.val * (long F D)⁻¹ ∈ upperUnipotent N F.Carrier),
      entrywiseCharacter ψ.complex N ⟨long F D * I x.val * (long F D)⁻¹, hx⟩ =
        entrywiseCharacter ψ.complex d x)
    (hδ : ∀ x : (jacquetCell F Q₀ μ).domain, δ ((long F Q₀)⁻¹ * x.val) = 1) :
    JacquetChart B₀ Q₀ ψ μ (jacquetCell F D μ).μ I δ (fun y => (long F D)⁻¹ * y.val)
      (fun y => (entrywiseCharacter ψ.complex N
        (Subgroup.inclusion (jacquetCell F D μ).le y))⁻¹) := by
  have hval := windowChart_val B₀ Q₀ D hκ hconv hperm hlen μ I hin hout
  unfold JacquetChart
  dsimp only
  refine ⟨windowChart B₀ Q₀ D hκ hconv hperm hlen μ,
    ⟨measurePreserving_windowChart B₀ Q₀ D hκ hconv hperm hlen μ, fun y => ?_⟩, hδ,
    fun x y => ⟨?_, ?_⟩⟩
  · let W := permutation N F.Carrier D.reversePermutation.symm
    let L : (jacquetCell F B₀ μ).domain → (jacquetCell F Q₀ μ).domain := fun z =>
      (reverseCoordinates Q₀).symm fun c =>
        (W⁻¹ * z.val * y.val⁻¹ * W) (κ c.val.1) (κ c.val.2)
    have hL : Function.LeftInverse L
        fun x => windowChart B₀ Q₀ D hκ hconv hperm hlen μ (x, y) := by
      intro x
      apply (reverseCoordinates Q₀).injective
      simp only [L]
      rw [Homeomorph.apply_symm_apply]
      funext c
      rw [hval, reverseCoordinates_apply]
      have hW : W⁻¹ * (W * I x.val * W⁻¹ * y.val) * y.val⁻¹ * W = I x.val := by group
      rw [hW, hin]
    refine hL.isClosedEmbedding ?_ (continuous_windowChart_left B₀ Q₀ D hκ hconv hperm hlen μ y)
    refine (reverseCoordinates Q₀).symm.continuous.comp (continuous_pi fun c => ?_)
    exact (Units.continuous_val.comp (((continuous_const.mul continuous_subtype_val).mul
      continuous_const).mul continuous_const)).matrix_elem _ _
  · change (long F B₀)⁻¹ * (windowChart B₀ Q₀ D hκ hconv hperm hlen μ (x, y)).val =
      I ((long F Q₀)⁻¹ * x.val) * ((long F D)⁻¹ * y.val)
    rw [hval, ← hconj, hlong, map_mul, map_inv]
    group
  · have hx : long F D * I x.val * (long F D)⁻¹ ∈ upperUnipotent N F.Carrier := by
      have h := mul_mem ((jacquetCell F B₀ μ).le (windowChart B₀ Q₀ D hκ hconv hperm hlen μ
        (x, y)).2) (inv_mem ((jacquetCell F D μ).le y.2))
      rwa [hval, ← hconj, mul_inv_cancel_right] at h
    have hsplit : Subgroup.inclusion (jacquetCell F B₀ μ).le
        (windowChart B₀ Q₀ D hκ hconv hperm hlen μ (x, y)) =
        ⟨long F D * I x.val * (long F D)⁻¹, hx⟩ *
          Subgroup.inclusion (jacquetCell F D μ).le y := by
      apply Subtype.ext
      change (windowChart B₀ Q₀ D hκ hconv hperm hlen μ (x, y)).val =
        long F D * I x.val * (long F D)⁻¹ * y.val
      rw [hval, hconj]
    have hc := hchar (Subgroup.inclusion (jacquetCell F Q₀ μ).le x)
      (by rwa [Subgroup.coe_inclusion])
    simp only [Subgroup.coe_inclusion] at hc
    rw [hsplit, map_mul, hc, Units.val_mul, mul_inv, Units.val_inv_eq_inv_val]

end Chart

/-! ### The charts of an adjacent pair -/

section Pair

private theorem determinant_reindex {a b : ℕ} (f : Fin a ≃ Fin b)
    (x : GeneralLinear a F.Carrier) : determinant (reindex f x) = determinant x := by
  apply Units.ext
  change Matrix.det (Matrix.reindex f f _) = Matrix.det _
  rw [Matrix.det_reindex_self]

theorem determinantNorm_eq_one_of_mem_upperUnipotent {n : ℕ} {x : GeneralLinear n F.Carrier}
    (hx : x ∈ upperUnipotent n F.Carrier) :
    F.canonicalTopologicalData.determinantNorm n x = 1 := by
  have hdet : (x : Matrix (Fin n) (Fin n) F.Carrier).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hx.1]
    exact Finset.prod_eq_one fun a _ => hx.2 a
  apply Units.ext
  apply NNReal.eq
  rw [F.canonicalTopologicalData.determinantNorm_coe]
  change F.canonicalTopologicalData.normalizedAbs (x.val.det) = 1
  rw [hdet]
  exact F.canonicalTopologicalData.normalizedAbs_one

variable {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => (B.adjacentMergeIndex i.val bound)
local notation "t" => (Equiv.swap i j)
local notation "B'" => (permutedShape B t)
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "τ" => TwoBlock.swap
local notation "Q'" => (permutedShape (Q) τ)
local notation "κ" => (adjacentMergedEmbedding B hij)
local notation "I₂" => (adjacentPairEmbedding (F := F) B hij)
local notation "T₀" => F.canonicalTopologicalData
local notation "δ₂" => adjacentPairHalfModulus (T := T₀) B hij

/-- The window of the adjacent pair is an interval: it is a block of the merged shape. -/
theorem pairWindow_convex : WindowConvex κ := by
  intro x y z hxy hyz hx hz
  rw [pairWindow_range B hij] at hx hz ⊢
  exact le_antisymm ((Geometric.blockIndex_monotone _ hyz.le).trans_eq hz)
    (hx.symm.trans_le (Geometric.blockIndex_monotone _ hxy.le))

/-- The outer half modulus is trivial on matrices whose determinant has norm one. -/
theorem pairHalfModulus_eq_one_of_determinantNorm (g : GeneralLinear (B.size i + B.size j) F.Carrier)
    (hg : F.canonicalTopologicalData.determinantNorm _ g = 1) : δ₂ g = 1 := by
  let l := adjacentPairLeviPoint (F := F) B hij g
  change F.canonicalTopologicalData.leviHalfModulus (D) l = 1
  apply (F.canonicalTopologicalData.leviHalfModulus_eq_one (D) l).2
  apply MonoidHom.mem_ker.mp
  apply F.canonicalTopologicalData.normOneLevi_le_ker_leviModulus (D)
  apply (F.canonicalTopologicalData.mem_normOneLevi (D) l).2
  intro a
  by_cases ha : a = m
  · subst ha
    change F.canonicalTopologicalData.determinantNorm _ (Pi.mulSingle
      (M := fun a : Fin (D).length => GeneralLinear ((D).size a) F.Carrier) (m)
      ((adjacentMergedBlockEquiv (F := F) B hij).symm g) (m)) = 1
    rw [Pi.mulSingle_eq_same, ← hg]
    have h1 : reindex (finCongr (adjacentMergedRank B hij))
        ((adjacentMergedBlockEquiv (F := F) B hij).symm g) = g :=
      (adjacentMergedBlockEquiv (F := F) B hij).apply_symm_apply g
    have hdet : determinant ((adjacentMergedBlockEquiv (F := F) B hij).symm g) = determinant g := by
      rw [← determinant_reindex (finCongr (adjacentMergedRank B hij)), h1]
    apply Units.ext
    apply NNReal.eq
    rw [F.canonicalTopologicalData.determinantNorm_coe, F.canonicalTopologicalData.determinantNorm_coe, hdet]
  · change F.canonicalTopologicalData.determinantNorm _ (Pi.mulSingle
      (M := fun a : Fin (D).length => GeneralLinear ((D).size a) F.Carrier) (m)
      ((adjacentMergedBlockEquiv (F := F) B hij).symm g) a) = 1
    rw [Pi.mulSingle_eq_of_ne ha, map_one]

theorem pairHalfModulus_long_inv_mul (C : BlockShape (B.size i + B.size j))
    {x : GeneralLinear (B.size i + B.size j) F.Carrier}
    (hx : x ∈ upperUnipotent (B.size i + B.size j) F.Carrier) : δ₂ ((long F C)⁻¹ * x) = 1 := by
  apply pairHalfModulus_eq_one_of_determinantNorm B hij
  rw [map_mul, map_inv, determinantNorm_eq_one_of_mem_integralSubgroup (T := T₀) (long F C)
    (titsLift_mem_integralSubgroup _ _), inv_one, one_mul]
  exact determinantNorm_eq_one_of_mem_upperUnipotent hx

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

/-- The chart of the source order of the pair. -/
theorem pairJacquetChart :
    JacquetChart B (Q) ψ μ (jacquetCell F (D) μ).μ (I₂) (δ₂) (fun y => (long F (D))⁻¹ * y.val)
      (fun y => (entrywiseCharacter ψ.complex N
        (Subgroup.inclusion (jacquetCell F (D) μ).le y))⁻¹) :=
  windowChart_jacquetChart B (Q) (D) (pairWindow_mono B hij) (pairWindow_convex B hij)
    (pairWindow_perm B hij) (pairWindow_length B hij) μ ψ (I₂) (δ₂)
    (pairWindow_entry F B hij) (pairWindow_entry_outside F B hij) (pairWindow_long F B hij)
    (pairWindow_conj F B hij) (pairWindow_character F B hij ψ.complex)
    (fun x => pairHalfModulus_long_inv_mul B hij (Q) ((jacquetCell F (Q) μ).le x.2))

/-- The chart of the exchanged order of the pair, with the same outer cell. -/
theorem pairJacquetChart_swap :
    JacquetChart (B') (Q') ψ μ (jacquetCell F (D) μ).μ (I₂) (δ₂) (fun y => (long F (D))⁻¹ * y.val)
      (fun y => (entrywiseCharacter ψ.complex N
        (Subgroup.inclusion (jacquetCell F (D) μ).le y))⁻¹) :=
  windowChart_jacquetChart (B') (Q') (D) (pairWindow_mono B hij) (pairWindow_convex B hij)
    (pairWindow_perm_swap B hij) (pairWindow_length_swap B hij) μ ψ (I₂) (δ₂)
    (pairWindow_entry F B hij) (pairWindow_entry_outside F B hij) (pairWindow_long_swap F B hij)
    (pairWindow_conj F B hij) (pairWindow_character F B hij ψ.complex)
    (fun x => pairHalfModulus_long_inv_mul B hij (Q') ((jacquetCell F (Q') μ).le x.2))

end Pair

end Langlands.Endoscopy.GenericIntertwining.BlockLine
