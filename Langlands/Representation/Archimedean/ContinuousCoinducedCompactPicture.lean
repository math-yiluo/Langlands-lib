import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The compact picture of continuous coinduction

Restriction along `K ↪ G` identifies the continuous coinduction from `P` to `G`
with the continuous coinduction from `P ⊓ K` to `K` when `G = PK`, `P` is
closed, and `K` is compact. Both spaces carry the compact-open topology.
-/

namespace Langlands.Archimedean

open ContRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The continuous inclusion of a subgroup in its ambient group. -/
def subgroupSubtypeHom (P : Subgroup G) : P →ₜ* G :=
  ⟨P.subtype, continuous_subtype_val⟩

/-- The continuous inclusion between nested subgroups. -/
def subgroupInclusionHom {P K : Subgroup G} (h : P ≤ K) : P →ₜ* K :=
  ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk _⟩

/-- Multiplication of elements of a closed subgroup and a compact subgroup is proper. -/
theorem isProperMap_mul_subgroups {P K : Subgroup G} (hP : IsClosed (P : Set G))
    (hK : IsCompact (K : Set G)) :
    IsProperMap (fun x : P × K => (x.1 : G) * (x.2 : G)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let shear : K × G ≃ₜ K × G :=
    { toFun := fun x => (x.1, x.2 * (x.1 : G))
      invFun := fun x => (x.1, x.2 * (x.1 : G)⁻¹)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.mul (continuous_subtype_val.comp continuous_fst).inv) }
  exact isProperMap_snd_of_compactSpace.comp
    (shear.isProperMap.comp ((isProperMap_id.prodMap hP.isProperMap_subtypeVal).comp
      (Homeomorph.prodComm P K).isProperMap))

section Coinduction

variable {R V : Type*} [Ring R] [TopologicalSpace R]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  [ContinuousSMul R V] {P K : Subgroup G}
  {π : ContRepresentation R P V} {σ : ContRepresentation R (P ⊓ K : Subgroup G) V}

private abbrev fullModel (π : ContRepresentation R P V) :=
  π.coindV (subgroupSubtypeHom P)

private abbrev compactModel (σ : ContRepresentation R (P ⊓ K : Subgroup G) V) :=
  σ.coindV (subgroupInclusionHom inf_le_right)

variable (hσ : ∀ m : (P ⊓ K : Subgroup G), σ m = π (Subgroup.inclusion inf_le_left m))
  (hPK : Function.Surjective fun x : P × K => (x.1 : G) * (x.2 : G))

include hσ in
omit [IsTopologicalGroup G] in
private theorem compactExtension_agrees (f : compactModel σ)
    {p₁ p₂ : P} {k₁ k₂ : K} (heq : (p₁ : G) * (k₁ : G) = (p₂ : G) * (k₂ : G)) :
    π p₁ (f.val k₁) = π p₂ (f.val k₂) := by
  have hmid : (p₂ : G)⁻¹ * (p₁ : G) = (k₂ : G) * (k₁ : G)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact heq
  let m : (P ⊓ K : Subgroup G) :=
    ⟨(p₂ : G)⁻¹ * (p₁ : G), P.mul_mem (P.inv_mem p₂.property) p₁.property,
      hmid ▸ K.mul_mem k₂.property (K.inv_mem k₁.property)⟩
  have hp : p₂ * Subgroup.inclusion inf_le_left m = p₁ := by
    apply Subtype.ext
    change (p₂ : G) * ((p₂ : G)⁻¹ * (p₁ : G)) = p₁
    simp
  have hk : subgroupInclusionHom inf_le_right m * k₁ = k₂ := by
    apply Subtype.ext
    change ((p₂ : G)⁻¹ * (p₁ : G)) * (k₁ : G) = k₂
    rw [hmid, inv_mul_cancel_right]
  have hcov := (σ.mem_coindV _ _).mp f.property m k₁
  rw [hk, hσ m] at hcov
  calc
    π p₁ (f.val k₁) = π p₂ (π (Subgroup.inclusion inf_le_left m) (f.val k₁)) := by
      rw [← hp, map_mul]
      rfl
    _ = π p₂ (f.val k₂) := by rw [hcov]

private noncomputable def compactExtension (f : compactModel σ) (g : G) : V :=
  π (hPK g).choose.1 (f.val (hPK g).choose.2)

include hσ in
omit [IsTopologicalGroup G] in
private theorem compactExtension_mul (f : compactModel σ) (p : P) (k : K) :
    compactExtension (π := π) hPK f ((p : G) * (k : G)) = π p (f.val k) :=
  compactExtension_agrees hσ f (hPK ((p : G) * (k : G))).choose_spec

variable (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hπ : Continuous fun x : P × V => π x.1 x.2)

private noncomputable def extendFromCompact (f : compactModel σ) : fullModel π :=
  ⟨⟨compactExtension (π := π) hPK f, by
      apply ((isProperMap_mul_subgroups hP hK).isClosedMap.isQuotientMap
        (isProperMap_mul_subgroups hP hK).continuous hPK).continuous_iff.mpr
      change Continuous (fun x : P × K => compactExtension (π := π) hPK f ((x.1 : G) * (x.2 : G)))
      simp only [compactExtension_mul hσ hPK]
      exact hπ.comp (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))⟩, by
    apply (π.mem_coindV _ _).mpr
    intro a g
    obtain ⟨⟨p, k⟩, rfl⟩ := hPK g
    change compactExtension (π := π) hPK f ((a : G) * ((p : G) * (k : G))) =
      π a (compactExtension (π := π) hPK f ((p : G) * (k : G)))
    rw [← mul_assoc]
    change compactExtension (π := π) hPK f (((a * p : P) : G) * (k : G)) =
      π a (compactExtension (π := π) hPK f ((p : G) * (k : G)))
    rw [compactExtension_mul hσ hPK, compactExtension_mul hσ hPK, map_mul]
    rfl⟩

private theorem continuous_extendFromCompact [T2Space G] :
    Continuous (extendFromCompact hσ hPK hP hK hπ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  let q : compactModel σ × (P × K) → compactModel σ × G :=
    Prod.map id (fun x : P × K => (x.1 : G) * (x.2 : G))
  have hproper : IsProperMap q := isProperMap_id.prodMap (isProperMap_mul_subgroups hP hK)
  have hsurj : Function.Surjective q := Function.surjective_id.prodMap hPK
  apply (hproper.isClosedMap.isQuotientMap hproper.continuous hsurj).continuous_iff.mpr
  change Continuous (fun x : compactModel σ × (P × K) =>
    compactExtension (π := π) hPK x.1 ((x.2.1 : G) * (x.2.2 : G)))
  simp only [compactExtension_mul hσ hPK]
  exact hπ.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))))

private noncomputable def coindCompactLinearEquiv [T2Space G] :
    fullModel π ≃L[R] compactModel σ where
  toFun f := ⟨f.val.comp ⟨Subtype.val, continuous_subtype_val⟩, by
    apply (σ.mem_coindV _ _).mpr
    intro m k
    rw [hσ m]
    exact (π.mem_coindV _ _).mp f.property (Subgroup.inclusion inf_le_left m) (k : G)⟩
  invFun := extendFromCompact hσ hPK hP hK hπ
  map_add' f g := by apply Subtype.ext; ext k; rfl
  map_smul' r f := by apply Subtype.ext; ext k; rfl
  left_inv f := by
    apply Subtype.ext
    ext x
    obtain ⟨⟨p, k⟩, rfl⟩ := hPK x
    change compactExtension (π := π) hPK _ ((p : G) * (k : G)) = f.val ((p : G) * (k : G))
    rw [compactExtension_mul hσ hPK]
    exact ((π.mem_coindV _ _).mp f.property p (k : G)).symm
  right_inv f := by
    apply Subtype.ext
    ext k
    change compactExtension (π := π) hPK f (k : G) = f.val k
    simpa using compactExtension_mul hσ hPK f (1 : P) k
  continuous_toFun := continuous_induced_rng.2 <|
    (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩).comp
      continuous_subtype_val
  continuous_invFun := continuous_extendFromCompact hσ hPK hP hK hπ

variable [T2Space G]

/-- Restriction to `K` is a continuous intertwining equivalence to the compact coinduced model
for the action of `P ⊓ K` on the inducing space. -/
noncomputable def coindRestrictCompactEquiv :
    ((π.coind (subgroupSubtypeHom P)).restrict K.subtype).Equiv
      (σ.coind (subgroupInclusionHom inf_le_right)) :=
  ContRepresentation.Equiv.mk (coindCompactLinearEquiv hσ hPK hP hK hπ) <| by
    intro k
    ext f x
    rfl

@[simp]
theorem coindRestrictCompactEquiv_apply (f : π.coindV (subgroupSubtypeHom P)) (k : K) :
    (coindRestrictCompactEquiv hσ hPK hP hK hπ f).val k = f.val (k : G) := rfl

@[simp]
theorem coindRestrictCompactEquiv_symm_apply_mul
    (f : σ.coindV (subgroupInclusionHom inf_le_right)) (p : P) (k : K) :
    ((coindRestrictCompactEquiv hσ hPK hP hK hπ).symm f).val ((p : G) * (k : G)) =
      π p (f.val k) :=
  compactExtension_mul hσ hPK f p k

/-- Two inducing actions that agree on `P ⊓ K` have equivalent coinduced restrictions to `K`. -/
noncomputable def coindEquivOfCompactAgreement {π₁ π₂ : ContRepresentation R P V}
    (hπ₁ : Continuous fun x : P × V => π₁ x.1 x.2)
    (hπ₂ : Continuous fun x : P × V => π₂ x.1 x.2)
    (h : ∀ m : (P ⊓ K : Subgroup G),
      π₁ (Subgroup.inclusion inf_le_left m) = π₂ (Subgroup.inclusion inf_le_left m)) :
    ((π₁.coind (subgroupSubtypeHom P)).restrict K.subtype).Equiv
      ((π₂.coind (subgroupSubtypeHom P)).restrict K.subtype) :=
  let σ := π₁.restrict (Subgroup.inclusion (inf_le_left : P ⊓ K ≤ P))
  (coindRestrictCompactEquiv (σ := σ) (fun _ => rfl) hPK hP hK hπ₁).trans
    (coindRestrictCompactEquiv (σ := σ) h hPK hP hK hπ₂).symm

end Coinduction

end Langlands.Archimedean
