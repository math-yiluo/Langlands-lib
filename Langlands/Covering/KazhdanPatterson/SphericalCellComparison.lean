import Langlands.Covering.KazhdanPatterson.SphericalCellGeneration
import Langlands.Covering.KazhdanPatterson.KPSphericalCosetSpan
import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter

/-! # Comparison of spherical actions through central convolution -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open MeasureTheory Hecke BaseChange Function
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {G Z : Type*} [Group G] [Group Z] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {ζ : Z →* G} {χ : Z →* ℂˣ} (hz : ∀ c g, Commute (ζ c) g)

local notation "U" => K.toSubgroup
local notation "S" => sphericalHeckeSubmodule K.toSubgroup ζ χ
local notation "Q" => G ⧸ (K.toSubgroup ⊔ ζ.range)
local notation "prodS" => sphericalCellProduct hz K hK

section Generation

variable [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

local notation "D" => doubleCoset K hK μ

/-- A subspace containing the unit and stable under generating nonzero
central cells contains the entire spherical submodule. -/
theorem sphericalCell_eq_top_of_adjoin (P : Submodule ℂ S) {δ : S}
    (hδ : IsSphericalCosetFunction U ζ χ 1 1 δ.val) (hP : δ ∈ P)
    {A : Set G} (hA : ∀ g ∈ A, ∃ (f : S) (b : ℂ), b ≠ 0 ∧
      IsSphericalCosetFunction U ζ χ g b f.val ∧ ∀ ψ ∈ P, prodS f ψ ∈ P)
    (hgen : ∀ g, D g ∈ Algebra.adjoin ℂ (D '' A)) : P = ⊤ := by
  have hζ : ζ.range ≤ Subgroup.center G := by
    rintro _ ⟨c, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun x => (hz c x).symm.eq
  let L := P.map (S).subtype
  have hle : Submodule.span ℂ {f | ∃ g : G, IsSphericalCosetFunction U ζ χ g 1 f} ≤ L := by
    apply Submodule.span_le.mpr
    rintro f ⟨g, hg⟩
    let ψ : S := ⟨f, hg.isSphericalHeckeFunction U χ hz⟩
    exact ⟨ψ, sphericalCell_mem_of_adjoin hz K hK μ P hδ hP hA (hgen g) hg one_ne_zero, rfl⟩
  apply top_unique
  intro φ _
  have hm := mem_span_sphericalCosetFunctions U ζ hζ χ id (fun _ => 1)
    (fun g => ⟨g, rfl⟩) (fun _ => one_ne_zero) φ.property
  obtain ⟨ψ, hψ, he⟩ := hle hm
  exact (show ψ = φ from Subtype.ext he) ▸ hψ

end Generation

section Operator

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (hρ : ∀ c v, ρ (ζ c) v = (χ c : ℂ) • v)
  (τ : Representation ℂ G W) (hτ : ∀ c v, τ (ζ c) v = (χ c : ℂ) • v)

local notation "Y" => sphericalCosetOperator U hz hK K.isOpen ρ hρ
local notation "Y'" => sphericalCosetOperator U hz hK K.isOpen τ hτ

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem scalar_ext {x y : V} (h : ∀ L : Module.Dual ℂ V, L x = L y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, h L, sub_self]

private theorem coeff (φ : S) (v : fixedVectors ρ U) (L : Module.Dual ℂ V) :
    L (Y φ v) = ∑ᶠ x : Q, φ.val x.out * L (ρ x.out v) := by
  simpa only [map_one, Module.End.one_apply, sphericalHeckeAction, one_mul] using
    sphericalCosetOperator_coeff U hz hK K.isOpen ρ hρ φ v L 1

/-- The central cell operator is linear in the spherical function. -/
def sphericalOperatorLinear : S →ₗ[ℂ] Module.End ℂ (fixedVectors ρ U) where
  toFun := Y
  map_add' := by
    intro φ ψ
    ext1 v
    apply Subtype.ext
    apply scalar_ext
    intro L
    have hf (f : S) : HasFiniteSupport (fun x : Q => f.val x.out * L (ρ x.out v)) := by
      apply (finite_support_on_quotient U hK K.isOpen f.property).subset
      intro x hx he
      exact hx (by simp [he])
    simp only [LinearMap.add_apply, Submodule.coe_add, map_add, coeff, Pi.add_apply, add_mul]
    exact finsum_add_distrib (hf φ) (hf ψ)
  map_smul' := by
    intro c φ
    ext1 v
    apply Subtype.ext
    apply scalar_ext
    intro L
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower, map_smul,
      coeff, Pi.smul_apply, smul_eq_mul, mul_finsum, mul_assoc]

/-- The central spherical functions acting by a common scalar on two fixed spaces. -/
def commonSphericalScalars : Submodule ℂ S where
  carrier := {f | ∃ c : ℂ, Y f = c • LinearMap.id ∧ Y' f = c • LinearMap.id}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · rw [zero_smul]; exact map_zero (sphericalOperatorLinear K hK hz ρ hρ)
    · rw [zero_smul]; exact map_zero (sphericalOperatorLinear K hK hz τ hτ)
  add_mem' := by
    rintro f g ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a + b, ?_, ?_⟩
    · rw [add_smul, ← ha, ← hb]; exact map_add (sphericalOperatorLinear K hK hz ρ hρ) f g
    · rw [add_smul, ← ha', ← hb']; exact map_add (sphericalOperatorLinear K hK hz τ hτ) f g
  smul_mem' := by
    rintro c f ⟨a, ha, ha'⟩
    refine ⟨c * a, ?_, ?_⟩
    · rw [mul_smul, ← ha]; exact map_smul (sphericalOperatorLinear K hK hz ρ hρ) c f
    · rw [mul_smul, ← ha']; exact map_smul (sphericalOperatorLinear K hK hz τ hτ) c f

local notation "P" => commonSphericalScalars K hK hz ρ hρ τ hτ

theorem commonSphericalScalars_mul {f g : S} (hf : f ∈ P) (hg : g ∈ P) : prodS f g ∈ P := by
  obtain ⟨a, ha, ha'⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hg
  refine ⟨a * b, ?_, ?_⟩
  · change Y ⟨_, _⟩ = _
    rw [sphericalCosetOperator_convolution, ha, hb]
    ext1 x
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]
  · change Y' ⟨_, _⟩ = _
    rw [sphericalCosetOperator_convolution, ha', hb']
    ext1 x
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (ha : IsAdmissible ρ) (da : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
  (hb : IsAdmissible τ) (db : Module.finrank ℂ (fixedVectors τ K.toSubgroup) = 1)

private theorem scalar_iff (A : Module.End ℂ V) (x : ℂ) [Nontrivial V]
    (h : ∀ v, A v = x • v) (c : ℂ) : A = c • LinearMap.id ↔ x = c := by
  constructor
  · intro e
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply smul_left_injective ℂ hv
    exact (h v).symm.trans (LinearMap.congr_fun e v)
  · rintro rfl
    exact LinearMap.ext h

local notation "D" => doubleCoset K hK μ
local notation "ratio" => fun (f : S) (t : G) =>
  sphericalCellFactor K hK f t / (Nat.card (K ⧸ conjIntersectionSubgroup K t) : ℂ)

private theorem cell_scalar_iff {t : G} {a : ℂ} {f : S}
    (hf : IsSphericalCosetFunction U ζ χ t a f.val) (c : ℂ) :
    Y f = c • LinearMap.id ↔
      (ratio) f t * kpSphericalCornerCharacter μ ρ ha K hK da (D t) = c := by
  have : Nontrivial (fixedVectors ρ U) := Module.nontrivial_of_finrank_eq_succ da
  apply scalar_iff
  intro v
  rw [sphericalCosetOperator_eq_smul_corner K hK hz ρ ha.1 hρ μ hf, LinearMap.smul_apply,
    cornerAction_eq_distribution_smul μ ρ ha K hK da, smul_smul]
  rfl

/-- Agreement on a supported central cell is equivalent to agreement on the
ordinary double coset, regardless of the choice of nonzero normalization. -/
theorem mem_commonSphericalScalars_iff {t : G} {a : ℂ} {f : S}
    (hf : IsSphericalCosetFunction U ζ χ t a f.val) (hne : a ≠ 0) :
    f ∈ P ↔ kpSphericalCornerCharacter μ ρ ha K hK da (D t) =
      kpSphericalCornerCharacter μ τ hb K hK db (D t) := by
  have hn : (ratio) f t ≠ 0 :=
    div_ne_zero (sphericalCellFactor_ne_zero K hK hz (φ := f) (t := t)
      ((sphericalCosetFunction_self U χ hf).symm ▸ hne)) (sphericalCosetIndex_ne_zero K hK t)
  change (∃ c : ℂ, Y f = c • LinearMap.id ∧ Y' f = c • LinearMap.id) ↔ _
  simp only [cell_scalar_iff K hK hz ρ hρ μ ha da hf, cell_scalar_iff K hK hz τ hτ μ hb db hf]
  constructor
  · rintro ⟨c, hc, hc'⟩
    exact mul_left_cancel₀ hn (hc.trans hc'.symm)
  · intro h
    rw [h]
    exact ⟨_, rfl, rfl⟩

end Operator

end Langlands.KazhdanPatterson
