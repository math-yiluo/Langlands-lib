import Langlands.Covering.KazhdanPatterson.SphericalCellComparison

/-! # Transport of spherical determination across a central convolution map -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open MeasureTheory Hecke
open Hecke.HeckeAlgebra.Corner (doubleCoset)

variable {G Z E C : Type*} [Group G] [Group Z] [Group E] [Group C]
  {K : Subgroup G} {J : Subgroup E} {ζ : Z →* G} {ι : C →* E} {χ : Z →* ℂˣ} {ω : C →* ℂˣ}

/-- A surjective transfer between the two spaces of spherical functions,
with multiplication given by convolution modulo the indicated centres. -/
def IsSphericalCellTransfer (K : Subgroup G) (ζ : Z →* G) (χ : Z →* ℂˣ)
    (J : Subgroup E) (ι : C →* E) (ω : C →* ℂˣ) (T : (G → ℂ) →ₗ[ℂ] (E → ℂ)) : Prop :=
  Set.MapsTo T (sphericalHeckeSubmodule K ζ χ) (sphericalHeckeSubmodule J ι ω) ∧
  Set.SurjOn T (sphericalHeckeSubmodule K ζ χ) (sphericalHeckeSubmodule J ι ω) ∧
  ∀ φ ∈ sphericalHeckeSubmodule K ζ χ, ∀ ψ ∈ sphericalHeckeSubmodule K ζ χ,
    T (sphericalConvolution K ζ φ ψ) = sphericalConvolution J ι (T φ) (T ψ)

variable {T : (G → ℂ) →ₗ[ℂ] (E → ℂ)}

def IsSphericalCellTransfer.restrict (h : IsSphericalCellTransfer K ζ χ J ι ω T) :
    sphericalHeckeSubmodule K ζ χ →ₗ[ℂ] sphericalHeckeSubmodule J ι ω :=
  (T.comp (sphericalHeckeSubmodule K ζ χ).subtype).codRestrict _ fun x => h.1 x.property

section Comparison

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (U : OpenSubgroup G) (hU : IsCompact (U : Set G)) (μ : Measure G) [μ.IsHaarMeasure]
  (hz : ∀ c g, Commute (ζ c) g)
  [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
  [TotallyDisconnectedSpace E] [MeasurableSpace E] [BorelSpace E]
  (L : OpenSubgroup E) (hL : IsCompact (L : Set E)) (ν : Measure E) [ν.IsHaarMeasure]
  (hc : ∀ c g, Commute (ι c) g)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ E V) (hρ : ∀ c v, ρ (ι c) v = (ω c : ℂ) • v)
  (τ : Representation ℂ E W) (hτ : ∀ c v, τ (ι c) v = (ω c : ℂ) • v)
  (ha : IsAdmissible ρ) (da : Module.finrank ℂ (fixedVectors ρ L.toSubgroup) = 1)
  (hb : IsAdmissible τ) (db : Module.finrank ℂ (fixedVectors τ L.toSubgroup) = 1)

local notation "S" => sphericalHeckeSubmodule U.toSubgroup ζ χ
local notation "S'" => sphericalHeckeSubmodule L.toSubgroup ι ω
local notation "P" => commonSphericalScalars L hL hc ρ hρ τ hτ
local notation "α" => kpSphericalCornerCharacter ν ρ ha L hL da
local notation "β" => kpSphericalCornerCharacter ν τ hb L hL db
local notation "D" => doubleCoset U hU μ
local notation "Y" => doubleCoset L hL ν

include hz hc hρ hτ in
/-- Equality on the transferred generators implies equality at every supported
central cell of the target. No preservation of the scalar normalization of
compact double cosets is needed. -/
theorem IsSphericalCellTransfer.corner_eq
    (h : IsSphericalCellTransfer U.toSubgroup ζ χ L.toSubgroup ι ω T)
    {A : Set G} (h1 : 1 ∈ A) (hgen : ∀ g, D g ∈ Algebra.adjoin ℂ (D '' A))
    (ht : ∀ g ∈ A, ∃ (f : G → ℂ) (a : ℂ) (t : E) (b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧
      IsSphericalCosetFunction U.toSubgroup ζ χ g a f ∧
      IsSphericalCosetFunction L.toSubgroup ι ω t b (T f) ∧ α (Y t) = β (Y t))
    {t : E} {a : ℂ} {f : E → ℂ} (hf : IsSphericalCosetFunction L.toSubgroup ι ω t a f)
    (ha' : a ≠ 0) : α (Y t) = β (Y t) := by
  let Q : Submodule ℂ S := (P).comap h.restrict
  have hA (g) (hg : g ∈ A) : ∃ (φ : S) (a : ℂ), a ≠ 0 ∧
      IsSphericalCosetFunction U.toSubgroup ζ χ g a φ.val ∧ φ ∈ Q := by
    obtain ⟨ψ, b, x, d, hne, hd, hψ, hx, he⟩ := ht g hg
    let φ : S := ⟨ψ, hψ.isSphericalHeckeFunction U.toSubgroup χ hz⟩
    refine ⟨φ, b, hne, hψ, ?_⟩
    exact (mem_commonSphericalScalars_iff L hL hc ρ hρ τ hτ ν ha da hb db (f := h.restrict φ)
      hx hd).mpr he
  obtain ⟨unit, b, hne, hu, hmem⟩ := hA 1 h1
  let δ : S := b⁻¹ • unit
  have hδ : IsSphericalCosetFunction U.toSubgroup ζ χ 1 1 δ.val := by
    have he := hu.smul U.toSubgroup χ b⁻¹
    rw [inv_mul_cancel₀ hne] at he
    exact he
  have htop : Q = ⊤ := by
    refine sphericalCell_eq_top_of_adjoin U hU hz μ Q hδ (Q.smul_mem b⁻¹ hmem) ?_ hgen
    intro g hg
    obtain ⟨φ, a₁, hn, hφ, hm⟩ := hA g hg
    refine ⟨φ, a₁, hn, hφ, fun ψ hψ => ?_⟩
    change h.restrict (sphericalCellProduct hz U hU φ ψ) ∈ P
    have he : h.restrict (sphericalCellProduct hz U hU φ ψ) =
        sphericalCellProduct hc L hL (h.restrict φ) (h.restrict ψ) :=
      Subtype.ext (h.2.2 _ φ.property _ ψ.property)
    rw [he]
    exact commonSphericalScalars_mul L hL hc ρ hρ τ hτ hm hψ
  let target : S' := ⟨f, hf.isSphericalHeckeFunction L.toSubgroup ω hc⟩
  apply (mem_commonSphericalScalars_iff L hL hc ρ hρ τ hτ ν ha da hb db (f := target) hf ha').mp
  obtain ⟨ψ, hψ, he⟩ := h.2.1 target.property
  let x : S := ⟨ψ, hψ⟩
  have heq : h.restrict x = target := Subtype.ext he
  rw [← heq]
  exact (show x ∈ Q by rw [htop]; trivial)

end Comparison

end Langlands.KazhdanPatterson
