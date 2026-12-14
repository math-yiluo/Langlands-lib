import Langlands.Covering.KazhdanPatterson.SphericalCosetCompression
import Langlands.Representation.Smooth.SmoothPart.BasicProof

/-! # Generation of fixed-central-character spherical functions -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open MeasureTheory Hecke BaseChange
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {G Z : Type*} [Group G] [Group Z] {ζ : Z →* G} {χ : Z →* ℂˣ}
  (hz : ∀ c g, Commute (ζ c) g)

private def centralFunctions (ζ : Z →* G) (χ : Z →* ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ c g, f (ζ c * g) = (χ c : ℂ) * f g}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg c x => by simp only [Pi.add_apply, hf c x, hg c x, mul_add]
  smul_mem' := fun t f hf c x => by simp only [Pi.smul_apply, hf c x, smul_eq_mul, mul_left_comm]

private def centralRight (ζ : Z →* G) (χ : Z →* ℂˣ) : Representation ℂ G (centralFunctions ζ χ) where
  toFun g := {
    toFun := fun f => ⟨fun x => f.val (x * g), fun c x => by
      dsimp only
      rw [mul_assoc, f.property c]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; change f.val (x * 1) = f.val x; rw [mul_one]
  map_mul' := by intro g h; ext f x; change f.val (x * (g * h)) = f.val (x * g * h); rw [mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

local notation "U" => K.toSubgroup
local notation "S" => sphericalHeckeSubmodule K.toSubgroup ζ χ
local notation "π" => smoothPart (centralRight ζ χ)
local notation "M" => fixedVectors (V := smoothVectors (centralRight ζ χ)) (smoothPart (centralRight ζ χ)) K.toSubgroup
local notation "Q" => G ⧸ (K.toSubgroup ⊔ ζ.range)

include hz in
private theorem centralRight_action (c : Z) (v : smoothVectors (centralRight ζ χ)) :
    π (ζ c) v = (χ c : ℂ) • v := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change v.val.val (x * ζ c) = (χ c : ℂ) * v.val.val x
  rw [← (hz c x).eq, v.val.property c]

private def invFunction (φ : S) : centralFunctions ζ χ :=
  ⟨fun x => φ.val x⁻¹, (IsSphericalHeckeFunction.inv_isRightSpherical U hz φ.property).2⟩

include hz in
omit [IsTopologicalGroup G] in
private theorem invFunction_fixed (φ : S) :
    invFunction hz K φ ∈ fixedVectors (centralRight ζ χ) U := by
  intro k
  apply Subtype.ext
  funext g
  exact (IsSphericalHeckeFunction.inv_isRightSpherical U hz φ.property).1 g k k.property

/-- The spherical submodule embeds into the fixed vectors of smooth right
translation by inversion of the argument. -/
private def cellEmbedding : S →ₗ[ℂ] M where
  toFun φ := ⟨⟨invFunction hz K φ, K, invFunction_fixed hz K φ⟩,
    fun k => Subtype.ext (invFunction_fixed hz K φ k)⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

include hz in
private theorem cellEmbedding_injective : Function.Injective (cellEmbedding (χ := χ) hz K) := by
  intro f g h
  apply Subtype.ext
  funext x
  have he : f.val (x⁻¹)⁻¹ = g.val (x⁻¹)⁻¹ := congrArg (fun w : M => w.val.val.val x⁻¹) h
  rwa [inv_inv] at he

/-- Convolution of two elements of the spherical submodule. -/
def sphericalCellProduct (φ ψ : S) : S :=
  ⟨sphericalConvolution U ζ φ ψ, sphericalConvolution_mem U hz hK K.isOpen φ.property ψ.property⟩

local notation "B" => cellEmbedding (χ := χ) hz K
local notation "Y" => sphericalCosetOperator (V := smoothVectors (centralRight ζ χ)) U hz hK K.isOpen π (centralRight_action (χ := χ) hz)
local notation "prodS" => sphericalCellProduct hz K hK

private theorem cellEmbedding_product (φ ψ : S) : B (prodS φ ψ) = Y φ (B ψ) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let ev : Module.Dual ℂ (smoothVectors (centralRight ζ χ)) :=
    { toFun := fun w => w.val.val 1, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have he (v : smoothVectors (centralRight ζ χ)) (g : G) : ev (π g v) = v.val.val g := by
    change v.val.val (1 * g) = _
    rw [one_mul]
  have h := sphericalCosetOperator_coeff (V := smoothVectors (centralRight ζ χ)) U hz hK K.isOpen π (centralRight_action hz) φ (B ψ) ev x
  simp only [he] at h
  change sphericalConvolution U ζ φ ψ x⁻¹ = _
  rw [sphericalConvolution_eq_action_inv, inv_inv]
  exact h.symm

include hz in
theorem sphericalCellProduct_unit {δ : S} (hδ : IsSphericalCosetFunction U ζ χ 1 1 δ.val) (φ : S) :
    prodS φ δ = φ := by
  apply Subtype.ext
  funext g
  change sphericalConvolution U ζ φ δ g = φ.val g
  unfold sphericalConvolution
  rw [finsum_eq_single _ (QuotientGroup.mk g : Q)]
  · have he := sphericalSummand_eq_of_mk_eq U hz φ.property
      (IsSphericalHeckeFunction.inv_isRightSpherical U hz δ.property) g⁻¹
      (show (QuotientGroup.mk (QuotientGroup.mk g : Q).out : Q) = QuotientGroup.mk g from
        Quotient.out_eq _)
    simp only [mul_inv_rev, inv_inv, inv_mul_cancel, inv_one, sphericalCosetFunction_self U χ hδ, mul_one] at he
    exact he
  · intro x hx
    apply mul_eq_zero_of_right
    apply hδ.2
    rintro ⟨k, hk, l, hl, c, he⟩
    apply hx
    rw [← QuotientGroup.out_eq' x, QuotientGroup.eq, he, mul_one]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem_sup hk (show ζ c ∈ ζ.range from ⟨c, rfl⟩))
      (Subgroup.mem_sup_left hl)

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

local notation "R" => cornerAction (V := smoothVectors (centralRight ζ χ)) μ π
  (isSmooth_smoothPart (centralRight ζ χ)) K hK
local notation "D" => doubleCoset K hK μ

private theorem cellEmbedding_corner {φ : S} {t : G} {a : ℂ}
    (hf : IsSphericalCosetFunction U ζ χ t a φ.val) (ha : a ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ ψ : S, B (prodS φ ψ) = c • R (D t) (B ψ) := by
  have he := sphericalCosetOperator_eq_smul_corner (V := smoothVectors (centralRight ζ χ))
    K hK hz π (isSmooth_smoothPart (centralRight ζ χ)) (centralRight_action hz) μ hf
  refine ⟨_, div_ne_zero (sphericalCellFactor_ne_zero K hK hz (φ := φ) (t := t) ?_)
    (sphericalCosetIndex_ne_zero K hK t), fun ψ => ?_⟩
  · rwa [sphericalCosetFunction_self U χ hf]
  · rw [cellEmbedding_product, he, LinearMap.smul_apply]

/-- Generation of compact double cosets gives generation of central cell
functions under convolution, provided the generating cells are supported. -/
theorem sphericalCell_mem_of_adjoin (P : Submodule ℂ S) {δ : S}
    (hδ : IsSphericalCosetFunction U ζ χ 1 1 δ.val) (hP : δ ∈ P)
    {A : Set G} (hA : ∀ g ∈ A, ∃ (f : S) (b : ℂ), b ≠ 0 ∧
      IsSphericalCosetFunction U ζ χ g b f.val ∧ ∀ ψ ∈ P, prodS f ψ ∈ P)
    {t : G} (ht : D t ∈ Algebra.adjoin ℂ (D '' A)) {φ : S} {a : ℂ}
    (hf : IsSphericalCosetFunction U ζ χ t a φ.val) (ha : a ≠ 0) : φ ∈ P := by
  let L := P.map B
  have stable (e : HeckeAlgebra.Corner μ K hK) (he : e ∈ Algebra.adjoin ℂ (D '' A)) :
      ∀ x ∈ L, R e x ∈ L := by
    induction he using Algebra.adjoin_induction with
    | mem e he =>
      obtain ⟨g, hg, rfl⟩ := he
      obtain ⟨f, b, hb, hcell, hst⟩ := hA g hg
      obtain ⟨c, hc, h⟩ := cellEmbedding_corner hz K hK μ hcell hb
      rintro _ ⟨ψ, hψ, rfl⟩
      have hm : c • R (D g) (B ψ) ∈ L := ⟨_, hst ψ hψ, h ψ⟩
      simpa only [inv_smul_smul₀ hc] using L.smul_mem c⁻¹ hm
    | algebraMap c =>
      intro x hx
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
      exact L.smul_mem _ hx
    | add f g _ _ hf hg =>
      intro x hx
      rw [map_add, LinearMap.add_apply]
      exact L.add_mem (hf x hx) (hg x hx)
    | mul f g _ _ hf hg =>
      intro x hx
      rw [map_mul, Module.End.mul_apply]
      exact hf _ (hg x hx)
  obtain ⟨c, -, h⟩ := cellEmbedding_corner hz K hK μ hf ha
  have hm : B φ ∈ L := by
    rw [← sphericalCellProduct_unit hz K hK hδ φ, h]
    exact L.smul_mem c (stable _ ht _ ⟨δ, hP, rfl⟩)
  obtain ⟨ψ, hψ, he⟩ := hm
  exact cellEmbedding_injective hz K he ▸ hψ

end Langlands.KazhdanPatterson
