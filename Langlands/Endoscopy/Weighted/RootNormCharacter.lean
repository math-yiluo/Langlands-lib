import Langlands.Endoscopy.Weighted.RootNorm
import Langlands.ClassFieldTheory.Local.QuadraticNormIndex
import Langlands.LocalField.FiniteExtension
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # The quadratic character on the fixed units of a symmetric root field -/

noncomputable section
open scoped ValuativeRel
namespace Langlands.Endoscopy.Weighted.RootCharacter
open LocalGalois LocalClassField

section Algebra
variable {F L : Type} [Field F] [NormedField L] [Algebra F L]
  (σ : Gal(L/F)) (hs : Function.Involutive σ)

/-- Regard the fixed units as units of the fixed field. -/
def toFixed : fixedUnits σ.toRingEquiv →* (IntermediateField.fixedField (signSubgroup σ hs))ˣ where
  toFun x := Units.mk0 ⟨x.val, by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    rintro g (rfl | rfl)
    · rfl
    · exact x.property⟩ (fun e => x.val.ne_zero (congrArg Subtype.val e))
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

theorem toFixed_injective : Function.Injective (toFixed σ hs) := by
  intro x y h
  exact Subtype.ext (Units.ext (congrArg Subtype.val (congrArg Units.val h)))

variable [FiniteDimensional F L]

private theorem signGalois : IsGalois (IntermediateField.fixedField (signSubgroup σ hs)) L := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [IntermediateField.finrank_fixedField_eq_card]
  exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv _).toEquiv.symm

private theorem signQuadratic (hn : σ ≠ 1) :
    Algebra.IsQuadraticExtension (IntermediateField.fixedField (signSubgroup σ hs)) L := by
  refine { finrank_eq_two' := ?_ }
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_two_iff' 1]
  exact ⟨⟨σ, Or.inr rfl⟩, fun e => hn (congrArg Subtype.val e),
    fun g hg => Subtype.ext (g.property.resolve_left (fun h => hg (Subtype.ext h)))⟩

/-- Comparison of the two-conjugate formula with the algebraic norm. -/
theorem toFixed_relativeNorm (hn : σ ≠ 1) (x : Lˣ) :
    toFixed σ hs (relativeNorm σ.toRingEquiv hs x) =
      Units.map (Algebra.norm (IntermediateField.fixedField (signSubgroup σ hs)) : L →* _) x := by
  classical
  let H := signSubgroup σ hs
  let E := IntermediateField.fixedField H
  let : IsGalois E L := signGalois σ hs
  let := Fintype.ofFinite H
  apply Units.ext
  apply Subtype.ext
  change (x : L) * σ x = algebraMap E L (Algebra.norm E (x : L))
  rw [Algebra.norm_eq_prod_automorphisms,
    ← (IntermediateField.subgroupEquivAlgEquiv H).toEquiv.prod_comp]
  let s : H := ⟨σ, Or.inr rfl⟩
  have hne : (1 : H) ≠ s := fun h => hn (congrArg Subtype.val h.symm)
  have hall : (Finset.univ : Finset H) = {1, s} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact a.property.imp Subtype.ext Subtype.ext
  rw [hall, Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
  rfl
end Algebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

private theorem continuous_sign [CharZero F] (χ : Fˣ →* ℤˣ) :
    Continuous ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ) := by
  let ψ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ
  let U := (powMonoidHom 2 : Fˣ →* Fˣ).range
  have hu : IsOpen (U : Set Fˣ) :=
    GaloisCohomology.Local.isOpen_range_powMonoidHom (K := F) (n := 2) (by norm_num)
  apply Langlands.Topology.continuous_monoidHom_of_open_subgroup U hu ψ
  have h : ψ.comp U.subtype = 1 := by
    ext ⟨_, y, rfl⟩
    change ((Units.map (Int.castRingHom ℂ).toMonoidHom (χ (y ^ 2)) : ℂˣ) : ℂ) = 1
    rw [map_pow, Int.units_sq, map_one, Units.val_one]
  rw [h]
  exact continuous_const

/-- On a finite subextension the spectral topology agrees with the one induced
from any spectrally normed overfield. -/
private theorem into_spectral {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    {L : Type} [NormedField L] [Algebra F L] [FiniteDimensional F L] [Algebra E L]
    [IsScalarTower F E L] (hL : ∀ z : L, ‖z‖ = spectralNorm F L z)
    {A : Type} [TopologicalSpace A] (f : A → Eˣ)
    (hf : Continuous (fun x => algebraMap E L (f x : E))) :
    letI := LocalField.FiniteExtension.normedField F E
    Continuous f := by
  let := LocalField.FiniteExtension.normedField F E
  have hi : Isometry (algebraMap E L) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hL, ← spectralNorm.eq_of_tower]
    rfl
  exact Units.isEmbedding_val₀.continuous_iff.mpr (hi.isEmbedding.continuous_iff.mpr hf)

private theorem pullback_sign [CharZero F] {E : Type} [Field E] [Algebra F E]
    [FiniteDimensional F E] {L : Type} [NormedField L] [Algebra F L] [FiniteDimensional F L]
    [Algebra E L] [IsScalarTower F E L] [IsGalois E L] [Algebra.IsQuadraticExtension E L]
    (hL : ∀ z : L, ‖z‖ = spectralNorm F L z)
    {A : Type} [Group A] [TopologicalSpace A] (f : A →* Eˣ)
    (hf : Continuous (fun x => algebraMap E L (f x : E))) :
    ∃ η : A →* ℂˣ, Continuous η ∧ ∀ x, η x = 1 ↔ f x ∈ (Units.map (Algebra.norm E : L →* E)).range := by
  let := LocalField.FiniteExtension.normedField F E
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let ψ := normResidueSign E L
  let j := Units.map (Int.castRingHom ℂ).toMonoidHom
  refine ⟨(j.comp ψ).comp f, (continuous_sign ψ).comp (into_spectral hL f hf), fun x => ?_⟩
  have hj : Function.Injective j := by
    intro a b h
    exact Units.ext (Int.cast_injective (α := ℂ) (congrArg Units.val h))
  change j (normResidueSign E L (f x)) = 1 ↔ _
  rw [← map_one j, hj.eq_iff, normResidueSign_eq_one_iff]

variable {L : Type} [NormedField L] [Algebra F L] [FiniteDimensional F L]
  (hL : ∀ z : L, ‖z‖ = spectralNorm F L z) (σ : Gal(L/F)) (hs : Function.Involutive σ)

include hL in
/-- The quadratic norm character pulled back to fixed units. -/
theorem exists_normCharacter [CharZero F] (hn : σ ≠ 1) :
    ∃ η : fixedUnits σ.toRingEquiv →* ℂˣ, Continuous η ∧
      ∀ x, η x = 1 ↔ x ∈ (relativeNorm σ.toRingEquiv hs).range := by
  let E := IntermediateField.fixedField (signSubgroup σ hs)
  let : IsGalois E L := signGalois σ hs
  let : Algebra.IsQuadraticExtension E L := signQuadratic σ hs hn
  obtain ⟨η, hc, hk⟩ := pullback_sign hL (toFixed σ hs)
    (show Continuous (fun x : fixedUnits σ.toRingEquiv => (x.val : L)) from
      Units.continuous_val.comp continuous_subtype_val)
  refine ⟨η, hc, fun x => (hk x).trans ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, toFixed_injective σ hs ((toFixed_relativeNorm σ hs hn y).trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (toFixed_relativeNorm σ hs hn y).symm⟩

end Langlands.Endoscopy.Weighted.RootCharacter
