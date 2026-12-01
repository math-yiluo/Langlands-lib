import Langlands.Global.Arithmetic.HenniartMonomialMackey
import Langlands.ClassFieldTheory.Global.RelativeWeilTransferConjugation
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalCosets
import Langlands.Global.HeckeCharacterTransport
import Langlands.Weil.Representation.InductionSeparatedLines

/-! # Mackey constituents of a reciprocity induction when the cyclic field lies in the inducing field

Let `F ⊆ E, D ⊆ L` with `L / F` and `E / F` Galois and the image of `E` in `L` contained in the
image of `D`. For `g ∈ W_{L/F}` with image `σ ∈ Gal(L/F)`, the Mackey constituent of
`Res_{W_{L/E}} Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` at `g` is the induced reciprocity
representation `Ind_{W_{L/M}}^{W_{L/E}} (ξ ∘ f ∘ τ_M)` of the intermediate field
`M = σ⁻¹(D)` of `L / E`, where `f : M ≃ D` is the restriction of `σ` (acting on idele
classes through `ideleClassEquiv f`). Here `τ_X` is the pointwise inverse of the transfer
`W_{L/X} → C_X`, so that `ξ ∘ τ_X` is `reciprocityCharacter c X L ξ`.
-/

noncomputable section

set_option autoImplicit false

universe uW

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open FiniteRepresentation Langlands.Global Langlands.Global.GeneralPosition
open Langlands.Global.AdelicFunctoriality

attribute [local instance] relativeGaloisTopology

section Field

variable (F E D L : Type) [Field F] [Field E] [Field D] [Field L]
  [Algebra F E] [Algebra F L] [Algebra E L] [Algebra D L]
  [IsScalarTower F E L] [Normal F E]

/-- For an automorphism `σ` of `L / F` and `E ⊆ D` inside `L` with `E / F` normal, the
intermediate field `σ⁻¹(D)` of `L / E`. -/
def preimageField (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e)
    (σ : L ≃ₐ[F] L) : IntermediateField E L :=
  Subfield.toIntermediateField ((algebraMap D L).fieldRange.comap σ.toRingEquiv.toRingHom)
    (fun e => by
      obtain ⟨d, hd⟩ := hED (σ.restrictNormal E e)
      refine ⟨d, ?_⟩
      rw [hd, AlgEquiv.restrictNormal_commutes]
      rfl)

theorem mem_preimageField (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e)
    (σ : L ≃ₐ[F] L) (x : L) :
    x ∈ preimageField F E D L hED σ ↔ ∃ d : D, algebraMap D L d = σ x :=
  Iff.rfl

/-- The restriction of `σ` identifies `σ⁻¹(D)` with `D`. -/
theorem exists_preimageField_ringEquiv
    (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e) (σ : L ≃ₐ[F] L) :
    ∃ f : preimageField F E D L hED σ ≃+* D,
      ∀ a : preimageField F E D L hED σ, σ (a : L) = algebraMap D L (f a) := by
  let M := preimageField F E D L hED σ
  let j : D →+* M := RingHom.codRestrict
    ((σ.symm : L ≃ₐ[F] L).toRingEquiv.toRingHom.comp (algebraMap D L)) M
    (fun d => ⟨d, by simp⟩)
  have hj : ∀ d, (j d : L) = σ.symm (algebraMap D L d) := fun _ => rfl
  have hbij : Function.Bijective j := by
    refine ⟨j.injective, fun a => ?_⟩
    obtain ⟨d, hd⟩ := a.2
    refine ⟨d, Subtype.ext ?_⟩
    rw [hj, show algebraMap D L d = σ (a : L) from hd, AlgEquiv.symm_apply_apply]
  refine ⟨(RingEquiv.ofBijective j hbij).symm, fun a => ?_⟩
  have ha : j ((RingEquiv.ofBijective j hbij).symm a) = a :=
    (RingEquiv.ofBijective j hbij).apply_symm_apply a
  conv_lhs => rw [← ha, hj, AlgEquiv.apply_symm_apply]

end Field

section Conjugate

variable (c : FundamentalClass.ClassFamily.{0}) (F E D L : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Field D] [NumberField D]
  [Field L] [NumberField L] [Algebra F E] [Algebra F D] [Algebra F L]
  [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]
  [IsGalois F E] [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- An element of `W_{L/E}` is conjugated by `g` into `W_{L/D}` exactly when it lies in
`W_{L/M}` for `M = σ⁻¹(D)`, `σ` the image of `g`. -/
theorem conj_mem_range_iff [IsGalois E L] [IsGalois D L]
    (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e)
    (g : RelativeWeilGroup c F L) (ℓ : RelativeWeilGroup c E L) :
    g * restrictionInclusion c F L E h ℓ * g⁻¹ ∈
        (restrictionInclusion c F L D h).toMonoidHom.range ↔
      ℓ ∈ (restrictionInclusion c E L (preimageField F E D L hED (projection c F L g))
        h).toMonoidHom.range := by
  set σ := projection c F L g
  set M := preimageField F E D L hED σ
  set τ := projection c E L ℓ
  rw [range_restrictionInclusion, range_restrictionInclusion, Subgroup.mem_comap,
    Subgroup.mem_comap, mem_range_restrictScalarsHom_iff, mem_range_restrictScalarsHom_iff,
    map_mul, map_mul, map_inv, projection_restrictionInclusion]
  change (∀ d : D, (σ * τ.restrictScalars F * σ⁻¹) (algebraMap D L d) = algebraMap D L d) ↔
    ∀ m : M, τ (m : L) = (m : L)
  constructor
  · intro hd m
    obtain ⟨d, hdm⟩ := (mem_preimageField F E D L hED σ m).mp m.2
    have := hd d
    rw [hdm] at this
    change σ (τ (σ⁻¹ (σ (m : L)))) = σ (m : L) at this
    rw [← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel, AlgEquiv.one_apply] at this
    exact σ.injective this
  · intro hm d
    have hmem : σ⁻¹ (algebraMap D L d) ∈ M := by
      refine (mem_preimageField F E D L hED σ _).mpr ⟨d, ?_⟩
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have := hm ⟨_, hmem⟩
    change σ (τ (σ⁻¹ (algebraMap D L d))) = algebraMap D L d
    rw [this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- If the image of `E` in `L` lies in that of `D`, the Mackey constituent at `g` of the
restriction to `W_{L/E}` of `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` is the induced reciprocity
representation of the field `M = σ⁻¹(D)` of `L / E` and the character `ξ ∘ f`, where `σ` is
the image of `g` in `Gal(L/F)` and `f : M ≃ D` is the restriction of `σ`. -/
theorem exists_mackeyReciprocityConstituent_equiv
    (hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e)
    (ξ : HeckeCharacter D) (g : RelativeWeilGroup c F L) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    ∃ (M : IntermediateField E L) (f : M ≃+* D),
      (∀ a : M, projection c F L g (a : L) = algebraMap D L (f a)) ∧
      Nonempty (FiniteRepresentation.Equiv
        (mackeyReciprocityConstituent.{uW} c F E D L h ξ g)
        (inducedReciprocityRepresentation.{0, uW} c E M L h (HeckeCharacter.comap f ξ))) := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  set σ := projection c F L g with hσ
  let M := preimageField F E D L hED σ
  have : IsGalois M L := IsGalois.tower_top_of_isGalois E M L
  obtain ⟨f, hf⟩ := exists_preimageField_ringEquiv F E D L hED σ
  refine ⟨M, f, hf, ?_⟩
  let ιE := (restrictionInclusion c F L E h).toMonoidHom
  let ιD := (restrictionInclusion c F L D h).toMonoidHom
  let ιM := (restrictionInclusion c E L M h).toMonoidHom
  have hιE : Function.Injective ιE := restrictionInclusion_injective c F L E h
  have hιD : Function.Injective ιD := restrictionInclusion_injective c F L D h
  have hιM : Function.Injective ιM := restrictionInclusion_injective c E L M h
  let H := ιD.range
  let R := ιM.range
  have hmem : ∀ ℓ, g * ιE ℓ * g⁻¹ ∈ H ↔ ℓ ∈ R := conj_mem_range_iff c F E D L h hED g
  -- conjugation by `g` maps `W_{L/M}` onto `W_{L/D}`
  let ψ₀ : RelativeWeilGroup c M L →* H :=
    MonoidHom.codRestrict (((MulAut.conj g).toMonoidHom.comp ιE).comp ιM) H
      (fun y => (hmem (ιM y)).mpr ⟨y, rfl⟩)
  have hψ₀ : ∀ y, (ψ₀ y : RelativeWeilGroup c F L) = g * ιE (ιM y) * g⁻¹ := fun _ => rfl
  let ψ := (InductionAlong.rangeInverse ιD hιD).comp ψ₀
  have hψ : ∀ y, ιD (ψ y) = g * ιE (ιM y) * g⁻¹ := fun y =>
    (InductionAlong.apply_rangeInverse ιD hιD (ψ₀ y)).trans (hψ₀ y)
  have hψinj : Function.Injective ψ := by
    intro y y' hyy
    have hy := congrArg ιD hyy
    rw [hψ, hψ] at hy
    exact hιM (hιE (mul_left_cancel (mul_right_cancel hy)))
  have hψsurj : Function.Surjective ψ := by
    intro z
    have hw : g⁻¹ * ιD z * g ∈ ιE.range := by
      change g⁻¹ * ιD z * g ∈ (restrictionInclusion c F L E h).toMonoidHom.range
      rw [range_restrictionInclusion, Subgroup.mem_comap, mem_range_restrictScalarsHom_iff]
      intro e
      rw [map_mul, map_mul, map_inv]
      change σ⁻¹ ((projection c F L (restrictionInclusion c F L D h z))
        (σ (algebraMap E L e))) = algebraMap E L e
      rw [projection_restrictionInclusion, ← AlgEquiv.restrictNormal_commutes σ E e]
      obtain ⟨d, hd⟩ := hED (σ.restrictNormal E e)
      rw [← hd, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes, hd,
        AlgEquiv.restrictNormal_commutes, ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply]
    obtain ⟨ℓ, hℓ⟩ := hw
    have hℓR : ℓ ∈ R := (hmem ℓ).mp (by rw [hℓ]; group; exact ⟨z, rfl⟩)
    obtain ⟨y, hy⟩ := hℓR
    refine ⟨y, hιD ?_⟩
    rw [hψ, hy, hℓ]
    group
  have hincl : ∀ b, ψ (inclusion c M L b) =
      inclusion c D L (ideleClassEquiv σ.toRingEquiv b) := by
    intro b
    apply hιD
    rw [hψ]
    change g * restrictionInclusion c F L E h (restrictionInclusion c E L M h
      (inclusion c M L b)) * g⁻¹ = restrictionInclusion c F L D h (inclusion c D L _)
    rw [restrictionInclusion_inclusion, restrictionInclusion_inclusion,
      restrictionInclusion_inclusion, conjugation]
  have htr : ∀ y, transfer c D L (ψ y) = ideleClassEquiv f (transfer c M L y) :=
    transfer_map_of_bijective c ψ ⟨hψinj, hψsurj⟩ σ.toRingEquiv f hf hincl
  -- the Mackey data
  have hNH : ideleClassSubgroup c F L ≤ H := by
    rintro _ ⟨a, rfl⟩
    exact ⟨inclusion c D L a, restrictionInclusion_inclusion c F L D h a⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hNH
  let K := ιE.range
  let S := (conjugate H g⁻¹).subgroupOf K
  let κ := conjugateRestriction H K g⁻¹
  let χ := rangeReciprocityCharacter c F D L h ξ
  let χ' := rangeReciprocityCharacter c E M L h (HeckeCharacter.comap f ξ)
  have hS : ∀ ℓ, ℓ ∈ R ↔ ιE.rangeRestrict ℓ ∈ S := by
    intro ℓ
    change ℓ ∈ R ↔ g⁻¹⁻¹ * ιE ℓ * (g⁻¹⁻¹)⁻¹ ∈ H
    rw [inv_inv, hmem]
  let κ' : R →* S := MonoidHom.codRestrict (ιE.rangeRestrict.comp R.subtype) S
    (fun r => (hS r).mp r.2)
  let A := restrict κ (characterLine.{0, uW} χ)
  let e₁ := restrictInduceEquivOfOneCoset S ιE.rangeRestrict 1 R κ'
    (fun s => by simp only [one_mul, inv_one, mul_one]; rfl)
    (fun ℓ hℓ => (hS ℓ).mpr (by simpa only [one_mul, inv_one, mul_one] using hℓ))
    (fun k => by
      obtain ⟨ℓ, hℓ⟩ := ιE.rangeRestrict_surjective k
      exact ⟨1, ℓ, by rw [hℓ, one_mul]; exact (one_mul k).symm⟩) A
  have hchar : ∀ r : R, χ (κ (κ' r)) = χ' r := by
    rintro ⟨_, y, rfl⟩
    have hκκ : κ (κ' ⟨ιM y, y, rfl⟩) = ψ₀ y := by
      apply Subtype.ext
      change g⁻¹⁻¹ * ιE (ιM y) * (g⁻¹⁻¹)⁻¹ = g * ιE (ιM y) * g⁻¹
      rw [inv_inv]
    rw [hκκ]
    change reciprocityCharacter c D L ξ (ψ y) =
      reciprocityCharacter c M L (HeckeCharacter.comap f ξ)
        (InductionAlong.rangeInverse ιM hιM ⟨ιM y, y, rfl⟩)
    rw [InductionAlong.rangeInverse_apply, reciprocityCharacter_apply,
      reciprocityCharacter_apply, HeckeCharacter.comap_apply, htr]
  let el : FiniteRepresentation.Equiv (restrict κ' A) (characterLine.{0, 0} χ') :=
    { toLinearEquiv := ULift.moduleEquiv.trans ULift.moduleEquiv.symm
      isIntertwining' := fun r => LinearMap.ext fun v => ULift.ext (by
        change (χ (κ (κ' r)) : ℂ) * v.down = (χ' r : ℂ) * v.down
        rw [hchar]) }
  exact ⟨e₁.trans ((induceEquivOfEquiv R el).trans
    (inducedReciprocityRepresentationEquiv.{0, uW} c E M L h
      (HeckeCharacter.comap f ξ)).symm)⟩

end Conjugate

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
