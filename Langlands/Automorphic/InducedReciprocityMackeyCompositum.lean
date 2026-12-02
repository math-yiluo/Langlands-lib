import Langlands.Automorphic.InducedReciprocityMackeyConjugate
import Langlands.ClassFieldTheory.Global.RelativeWeilTransferNormProof

/-! # Mackey constituents of a reciprocity induction through a compositum

Let `F ⊆ E, D ⊆ L` with `L / F` and `E / F` Galois, and let `D₁ ⊆ L` be a field containing
`D` whose fixing group in `Gal(L/F)` is the intersection of those of `D` and `E` (the
compositum `E · D`). Write `H`, `H₁`, `K` for the images of `W_{L/D}`, `W_{L/D₁}`, `W_{L/E}`
in `W_{L/F}`. Then `H₁ = H ∩ K`, and since `K` is normal, `K ∩ g H g⁻¹ = K ∩ g H₁ g⁻¹` for
every `g`. The restriction to `H₁` of the reciprocity character `ξ ∘ τ_D` of `H` is the
reciprocity character `(ξ ∘ N_{D₁/D}) ∘ τ_{D₁}` (transfer and norm compatibility, Tate
(1979), (1.2.2)). Hence the Mackey constituents at `g` of the restrictions to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` and of `Ind_{W_{L/D₁}}^{W_{L/F}} ((ξ ∘ N_{D₁/D}) ∘ τ_{D₁})`
are equivalent; since `E ⊆ D₁`, the second is identified by
`exists_mackeyReciprocityConstituent_equiv`.
-/

noncomputable section

set_option autoImplicit false

universe uW uA uB

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open FiniteRepresentation Langlands.Global Langlands.Global.GeneralPosition
open Langlands.Global.AdelicFunctoriality

attribute [local instance] relativeGaloisTopology

/-- Induction from two equal subgroups of representations that agree on the common
subgroup gives equivalent representations. -/
theorem nonempty_induce_equiv_of_eq {G : Type} [Group G] {S T : Subgroup G}
    [S.FiniteIndex] [T.FiniteIndex] (hST : S = T)
    {A : FiniteRepresentation.{0, 0, uA} ℂ S} {B : FiniteRepresentation.{0, 0, uB} ℂ T}
    (e : FiniteRepresentation.Equiv A (restrict (Subgroup.inclusion hST.le) B)) :
    Nonempty (FiniteRepresentation.Equiv (induce S A) (induce T B)) := by
  subst hST
  exact ⟨induceEquivOfEquiv S (e.trans
    { toLinearEquiv := LinearEquiv.refl ℂ _
      isIntertwining' := fun _ => rfl })⟩

section Compositum

variable (c : FundamentalClass.ClassFamily.{0}) (F D D₁ L : Type)
  [Field F] [NumberField F] [Field D] [NumberField D] [Field D₁] [NumberField D₁]
  [Field L] [NumberField L] [Algebra F D] [Algebra F D₁] [Algebra F L] [Algebra D D₁]
  [Algebra D L] [Algebra D₁ L] [IsScalarTower F D L] [IsScalarTower F D₁ L]
  [IsScalarTower D D₁ L] [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- If `D ⊆ D₁ ⊆ L`, and `z ∈ W_{L/D}` and `y ∈ W_{L/D₁}` have the same image in `W_{L/F}`,
then the transfer of `z` to `C_D` is the norm of the transfer of `y` to `C_{D₁}`. -/
theorem transfer_eq_ideleClassNorm_of_restrictionInclusion_eq
    [IsGalois D L] [IsGalois D₁ L]
    (y : RelativeWeilGroup c D₁ L) (z : RelativeWeilGroup c D L)
    (hyz : restrictionInclusion c F L D h z = restrictionInclusion c F L D₁ h y) :
    transfer c D L z = ideleClassNorm (K := D) (L := D₁) (transfer c D₁ L y) := by
  classical
  let ιD := (restrictionInclusion c F L D h).toMonoidHom
  let ι₁ := (restrictionInclusion c F L D₁ h).toMonoidHom
  let ρ := (restrictionInclusion c D L D₁ h).toMonoidHom
  have hιD : Function.Injective ιD := restrictionInclusion_injective c F L D h
  have hι₁ : Function.Injective ι₁ := restrictionInclusion_injective c F L D₁ h
  have hρ : Function.Injective ρ := restrictionInclusion_injective c D L D₁ h
  have hpD : ∀ t x, projection c F L (ιD t) x = projection c D L t x := fun t x => by
    change projection c F L (restrictionInclusion c F L D h t) x = _
    rw [projection_restrictionInclusion]
    rfl
  have hp₁ : ∀ t x, projection c F L (ι₁ t) x = projection c D₁ L t x := fun t x => by
    change projection c F L (restrictionInclusion c F L D₁ h t) x = _
    rw [projection_restrictionInclusion]
    rfl
  have hpρ : ∀ t x, projection c D L (ρ t) x = projection c D₁ L t x := fun t x => by
    change projection c D L (restrictionInclusion c D L D₁ h t) x = _
    rw [projection_restrictionInclusion]
    rfl
  have hmemD : ∀ x, x ∈ ιD.range ↔
      ∀ d : D, projection c F L x (algebraMap D L d) = algebraMap D L d := by
    intro x
    change x ∈ (restrictionInclusion c F L D h).toMonoidHom.range ↔ _
    rw [range_restrictionInclusion, Subgroup.mem_comap, mem_range_restrictScalarsHom_iff]
  have hmem₁ : ∀ x, x ∈ ι₁.range ↔
      ∀ d : D₁, projection c F L x (algebraMap D₁ L d) = algebraMap D₁ L d := by
    intro x
    change x ∈ (restrictionInclusion c F L D₁ h).toMonoidHom.range ↔ _
    rw [range_restrictionInclusion, Subgroup.mem_comap, mem_range_restrictScalarsHom_iff]
  have hmemρ : ∀ x, x ∈ ρ.range ↔
      ∀ d : D₁, projection c D L x (algebraMap D₁ L d) = algebraMap D₁ L d := by
    intro x
    change x ∈ (restrictionInclusion c D L D₁ h).toMonoidHom.range ↔ _
    rw [range_restrictionInclusion, Subgroup.mem_comap, mem_range_restrictScalarsHom_iff]
  have hfix₁ : ∀ (t : RelativeWeilGroup c D₁ L) (d : D₁),
      projection c D₁ L t (algebraMap D₁ L d) = algebraMap D₁ L d :=
    fun t d => (projection c D₁ L t).commutes d
  have hκmem : ∀ y, ι₁ y ∈ ιD.range := by
    intro y
    rw [hmemD]
    intro d
    rw [hp₁, IsScalarTower.algebraMap_apply D D₁ L, hfix₁]
  let κ : RelativeWeilGroup c D₁ L →* RelativeWeilGroup c D L :=
    (InductionAlong.rangeInverse ιD hιD).comp (ι₁.codRestrict ιD.range hκmem)
  have hκ : ∀ y, ιD (κ y) = ι₁ y := fun y => InductionAlong.apply_rangeInverse ιD hιD _
  have hφmem : ∀ y, κ y ∈ ρ.range := by
    intro y
    rw [hmemρ]
    intro d
    have := hpD (κ y) (algebraMap D₁ L d)
    rw [hκ, hp₁, hfix₁] at this
    exact this.symm
  let φ : RelativeWeilGroup c D₁ L →* RelativeWeilGroup c D₁ L :=
    (InductionAlong.rangeInverse ρ hρ).comp (κ.codRestrict ρ.range hφmem)
  have hφ : ∀ y, ρ (φ y) = κ y := fun y => InductionAlong.apply_rangeInverse ρ hρ _
  have hφinj : Function.Injective φ := by
    intro y y' hyy
    apply hι₁
    rw [← hκ, ← hκ, ← hφ, ← hφ, hyy]
  have hφsurj : Function.Surjective φ := by
    intro y'
    have hm : ιD (ρ y') ∈ ι₁.range := by
      rw [hmem₁]
      intro d
      rw [hpD, hpρ, hfix₁]
    obtain ⟨y, hy⟩ := hm
    refine ⟨y, hρ ?_⟩
    apply hιD
    rw [hφ, hκ, hy]
  have hincl : ∀ b, φ (inclusion c D₁ L b) =
      inclusion c D₁ L (ideleClassEquiv (RingEquiv.refl L) b) := by
    intro b
    rw [ideleClassEquiv_refl]
    apply hρ
    apply hιD
    rw [hφ, hκ]
    change restrictionInclusion c F L D₁ h (inclusion c D₁ L b) =
      restrictionInclusion c F L D h (restrictionInclusion c D L D₁ h (inclusion c D₁ L b))
    rw [restrictionInclusion_inclusion, restrictionInclusion_inclusion,
      restrictionInclusion_inclusion]
  have htr := transfer_map_of_bijective c φ ⟨hφinj, hφsurj⟩ (RingEquiv.refl L)
    (RingEquiv.refl D₁) (fun _ => rfl) hincl y
  rw [ideleClassEquiv_refl] at htr
  have hz : z = ρ (φ y) := by
    apply hιD
    rw [hφ, hκ]
    exact hyz
  rw [hz]
  change transfer c D L (restrictionInclusion c D L D₁ h (φ y)) = _
  rw [transferNormCompatibility c D D₁ L h (φ y), htr]
  rfl

/-- On the common image of `W_{L/D}` and `W_{L/D₁}` in `W_{L/F}`, the reciprocity
character `ξ ∘ τ_D` is the reciprocity character `(ξ ∘ N_{D₁/D}) ∘ τ_{D₁}`. -/
theorem rangeReciprocityCharacter_eq_of_mem_range (ξ : HeckeCharacter D)
    (x : RelativeWeilGroup c F L)
    (hx : x ∈ (restrictionInclusion c F L D h).toMonoidHom.range)
    (hx₁ : x ∈ (restrictionInclusion c F L D₁ h).toMonoidHom.range) :
    rangeReciprocityCharacter c F D L h ξ ⟨x, hx⟩ =
      rangeReciprocityCharacter c F D₁ L h (ξ.comp (ideleClassNorm (K := D) (L := D₁)))
        ⟨x, hx₁⟩ := by
  have : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  have : IsGalois D₁ L := IsGalois.tower_top_of_isGalois F D₁ L
  have hιD := restrictionInclusion_injective c F L D h
  have hι₁ := restrictionInclusion_injective c F L D₁ h
  set z := InductionAlong.rangeInverse _ hιD ⟨x, hx⟩ with hzdef
  set y := InductionAlong.rangeInverse _ hι₁ ⟨x, hx₁⟩ with hydef
  have hz : restrictionInclusion c F L D h z = x := InductionAlong.apply_rangeInverse _ hιD _
  have hy : restrictionInclusion c F L D₁ h y = x := InductionAlong.apply_rangeInverse _ hι₁ _
  change reciprocityCharacter c D L ξ z =
    reciprocityCharacter c D₁ L (ξ.comp (ideleClassNorm (K := D) (L := D₁))) y
  rw [reciprocityCharacter_apply, reciprocityCharacter_apply,
    transfer_eq_ideleClassNorm_of_restrictionInclusion_eq c F D D₁ L h y z (hz.trans hy.symm)]
  rfl

variable (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E L] [IsScalarTower F E L]

/-- If the fixing group of `D₁` in `Gal(L/F)` is the intersection of those of `D` and `E`,
the image of `W_{L/D₁}` in `W_{L/F}` is the intersection of those of `W_{L/D}` and
`W_{L/E}`. -/
theorem mem_range_restrictionInclusion_compositum_iff
    (hED₁ : ∀ e : E, ∃ d : D₁, algebraMap D₁ L d = algebraMap E L e)
    (hD₁ : ∀ σ : L ≃ₐ[F] L, (∀ d : D, σ (algebraMap D L d) = algebraMap D L d) →
      (∀ e : E, σ (algebraMap E L e) = algebraMap E L e) →
      ∀ d : D₁, σ (algebraMap D₁ L d) = algebraMap D₁ L d)
    (x : RelativeWeilGroup c F L) :
    x ∈ (restrictionInclusion c F L D₁ h).toMonoidHom.range ↔
      x ∈ (restrictionInclusion c F L D h).toMonoidHom.range ∧
        x ∈ (restrictionInclusion c F L E h).toMonoidHom.range := by
  rw [range_restrictionInclusion, range_restrictionInclusion, range_restrictionInclusion,
    Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.mem_comap,
    mem_range_restrictScalarsHom_iff, mem_range_restrictScalarsHom_iff,
    mem_range_restrictScalarsHom_iff]
  constructor
  · intro hx
    refine ⟨fun d => ?_, fun e => ?_⟩
    · rw [IsScalarTower.algebraMap_apply D D₁ L, hx]
    · obtain ⟨d, hd⟩ := hED₁ e
      rw [← hd, hx]
  · rintro ⟨hD, hE⟩
    exact hD₁ _ hD hE

/-- For `E / F` normal, the image of `W_{L/E}` in `W_{L/F}` is normal. -/
theorem conj_mem_range_restrictionInclusion [Normal F E] (w k : RelativeWeilGroup c F L)
    (hk : k ∈ (restrictionInclusion c F L E h).toMonoidHom.range) :
    w * k * w⁻¹ ∈ (restrictionInclusion c F L E h).toMonoidHom.range := by
  rw [range_restrictionInclusion, Subgroup.mem_comap, mem_range_restrictScalarsHom_iff] at hk ⊢
  intro e
  rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    ← AlgEquiv.restrictNormal_commutes (projection c F L w)⁻¹ E e, hk,
    AlgEquiv.restrictNormal_commutes, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

variable [IsGalois F E]

/-- The Mackey constituent at `g` of the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` is that of `Ind_{W_{L/D₁}}^{W_{L/F}} ((ξ ∘ N_{D₁/D}) ∘ τ_{D₁})`,
for `D₁` the compositum of `D` and `E`. -/
theorem nonempty_mackeyReciprocityConstituent_equiv_compositum
    (hED₁ : ∀ e : E, ∃ d : D₁, algebraMap D₁ L d = algebraMap E L e)
    (hD₁ : ∀ σ : L ≃ₐ[F] L, (∀ d : D, σ (algebraMap D L d) = algebraMap D L d) →
      (∀ e : E, σ (algebraMap E L e) = algebraMap E L e) →
      ∀ d : D₁, σ (algebraMap D₁ L d) = algebraMap D₁ L d)
    (ξ : HeckeCharacter D) (g : RelativeWeilGroup c F L) :
    Nonempty (FiniteRepresentation.Equiv
      (mackeyReciprocityConstituent.{uW} c F E D L h ξ g)
      (mackeyReciprocityConstituent.{uW} c F E D₁ L h
        (ξ.comp (ideleClassNorm (K := D) (L := D₁))) g)) := by
  classical
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  have : IsGalois D₁ L := IsGalois.tower_top_of_isGalois F D₁ L
  let ι := (restrictionInclusion c F L E h).toMonoidHom
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let H₁ := (restrictionInclusion c F L D₁ h).toMonoidHom.range
  have hNH : ideleClassSubgroup c F L ≤ H := by
    rintro _ ⟨a, rfl⟩
    exact ⟨inclusion c D L a, restrictionInclusion_inclusion c F L D h a⟩
  have hNH₁ : ideleClassSubgroup c F L ≤ H₁ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨inclusion c D₁ L a, restrictionInclusion_inclusion c F L D₁ h a⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hNH
  have : H₁.FiniteIndex := Subgroup.finiteIndex_of_le hNH₁
  have hS : (conjugate H g⁻¹).subgroupOf ι.range = (conjugate H₁ g⁻¹).subgroupOf ι.range := by
    ext k
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.mem_comap,
      Subgroup.mem_comap]
    have hk : g⁻¹⁻¹ * (k : RelativeWeilGroup c F L) * g⁻¹⁻¹⁻¹ ∈ ι.range :=
      conj_mem_range_restrictionInclusion c F L h E _ _ k.2
    change g⁻¹⁻¹ * (k : RelativeWeilGroup c F L) * g⁻¹⁻¹⁻¹ ∈ H ↔
      g⁻¹⁻¹ * (k : RelativeWeilGroup c F L) * g⁻¹⁻¹⁻¹ ∈ H₁
    rw [show (g⁻¹⁻¹ * (k : RelativeWeilGroup c F L) * g⁻¹⁻¹⁻¹ ∈ H₁) ↔ _ from
      mem_range_restrictionInclusion_compositum_iff c F D D₁ L h E hED₁ hD₁ _]
    exact ⟨fun hx => ⟨hx, hk⟩, fun hx => hx.1⟩
  let χ := rangeReciprocityCharacter c F D L h ξ
  let χ₁ := rangeReciprocityCharacter c F D₁ L h (ξ.comp (ideleClassNorm (K := D) (L := D₁)))
  obtain ⟨e⟩ := nonempty_induce_equiv_of_eq hS
    (A := restrict (conjugateRestriction H ι.range g⁻¹) (characterLine.{0, uW} χ))
    (B := restrict (conjugateRestriction H₁ ι.range g⁻¹) (characterLine.{0, uW} χ₁))
    { toLinearEquiv := LinearEquiv.refl ℂ _
      isIntertwining' := fun s => LinearMap.ext fun v => ULift.ext (by
        change (χ (conjugateRestriction H ι.range g⁻¹ s) : ℂ) * v.down =
          (χ₁ (conjugateRestriction H₁ ι.range g⁻¹ (Subgroup.inclusion hS.le s)) : ℂ) *
            v.down
        rw [show χ (conjugateRestriction H ι.range g⁻¹ s) =
            χ₁ (conjugateRestriction H₁ ι.range g⁻¹ (Subgroup.inclusion hS.le s)) from
          rangeReciprocityCharacter_eq_of_mem_range c F D D₁ L h ξ _
            (conjugateRestriction H ι.range g⁻¹ s).2
            (conjugateRestriction H₁ ι.range g⁻¹ (Subgroup.inclusion hS.le s)).2]) }
  exact ⟨restrictEquiv ι.rangeRestrict e⟩

/-- The Mackey constituent at `g` of the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` is the induced reciprocity representation of the field
`M = σ⁻¹(D₁)` of `L / E` and the character `ξ ∘ N_{D₁/D} ∘ f`, where `D₁` is the compositum of
`D` and `E`, `σ` is the image of `g` in `Gal(L/F)` and `f : M ≃ D₁` is the restriction of
`σ`. -/
theorem exists_mackeyReciprocityConstituent_equiv_of_compositum
    (hED₁ : ∀ e : E, ∃ d : D₁, algebraMap D₁ L d = algebraMap E L e)
    (hD₁ : ∀ σ : L ≃ₐ[F] L, (∀ d : D, σ (algebraMap D L d) = algebraMap D L d) →
      (∀ e : E, σ (algebraMap E L e) = algebraMap E L e) →
      ∀ d : D₁, σ (algebraMap D₁ L d) = algebraMap D₁ L d)
    (ξ : HeckeCharacter D) (g : RelativeWeilGroup c F L) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    ∃ (M : IntermediateField E L) (f : M ≃+* D₁),
      (∀ a : M, projection c F L g (a : L) = algebraMap D₁ L (f a)) ∧
      Nonempty (FiniteRepresentation.Equiv
        (mackeyReciprocityConstituent.{uW} c F E D L h ξ g)
        (inducedReciprocityRepresentation.{0, uW} c E M L h
          (HeckeCharacter.comap f (ξ.comp (ideleClassNorm (K := D) (L := D₁)))))) := by
  obtain ⟨M, f, hf, ⟨e⟩⟩ := exists_mackeyReciprocityConstituent_equiv.{uW} c F E D₁ L h hED₁
    (ξ.comp (ideleClassNorm (K := D) (L := D₁))) g
  obtain ⟨e₀⟩ :=
    nonempty_mackeyReciprocityConstituent_equiv_compositum.{uW} c F D D₁ L h E hED₁ hD₁ ξ g
  exact ⟨M, f, hf, ⟨e₀.trans e⟩⟩

end Compositum

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
