import Langlands.Covering.KazhdanPatterson.SteinbergCoordinatePullback
import Langlands.Covering.KazhdanPatterson.SteinbergKernelCharacter

/-! # Descent of the coordinate inclusion through the central pushouts -/

namespace Langlands.GroupExtensionPushout.Section

open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

universe u v w

variable {W : Type w} {G A : Type u} {H : Type v} [Group W] [Group G] [Group H] [CommGroup A]
  {q : W →* G} (s : Section q) (ρ : q.ker →* A) (hc : q.ker ≤ Subgroup.center W)
  (σ : CentralTwoCocycle H A) (j : G →* H) (f : W →* σ.Extension)
  (hf : ∀ w, (f w).right = j (q w)) (hk : ∀ k : q.ker, f k.val = inl σ (ρ k))

/-- The cochain from a homomorphism with the prescribed base and kernel maps. -/
def centralPushoutMapData : NormalizedTwoCocycle.MapData (s.centralCocycle ρ hc) σ (MonoidHom.id A) j where
  cochain x := (f (s x)).left
  equivariant _ _ := rfl
  compatible x y := by
    let k := s.factorKernel x y
    have hm : s x * s y = k.val * s (x * y) := by
      change s x * s y = (s x * s y * (s (x * y))⁻¹) * s (x * y)
      rw [inv_mul_cancel_right]
    have hh := congrArg (fun t => (f t).left) hm
    rw [map_mul, map_mul, hk] at hh
    change (f (s x)).left * (f (s y)).left * σ ((f (s x)).right, (f (s y)).right) =
      ρ k * (f (s (x * y))).left * σ (1, (f (s (x * y))).right) at hh
    rw [hf, hf, s.map_apply, s.map_apply, NormalizedTwoCocycle.one_left, mul_one] at hh
    exact hh.symm

end Langlands.GroupExtensionPushout.Section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open GroupExtensionPushout (Section)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

variable {r s : ℕ} {F A : Type u} [Field F] [CommGroup A]
  (f : Fin (r + 1) ↪ Fin (s + 1))
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (hc' : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ρ : (typeASteinbergProjection r F).ker →* A) (ρ' : (typeASteinbergProjection s F).ker →* A)
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)

local notation "σ'" => steinbergPushoutCocycle (r := s) (F := F) (A := A) hc' ρ'

variable (hTor : Function.Injective (typeATorusQuotientProjection r F))
  (hρ : ∀ α x y, ρ (typeASteinbergDefect α x y) = ρ' (typeASteinbergDefect (typeARootCoordinate f α) x y))

include hc hρ in
private theorem coordinateSteinbergHom_kernel (k : (typeASteinbergProjection r F).ker) :
    coordinateSteinbergHom f (σ') n hn hA k.val = inl (σ') (ρ k) := by
  let C := σ'
  let q := typeASteinbergProjection r F
  let p := coordinateSteinbergHom f C n hn hA
  let pK := (p.comp q.ker.subtype).codRestrict (projection C).ker (fun z => by
    change (p z.val).right = 1
    rw [coordinateSteinbergHom_right, MonoidHom.mem_ker.mp z.property, map_one])
  let χ := C.kernelCoefficient.comp pK
  let θ := χ / ρ
  have hχ (α : TypeARoot (r + 1)) (x y : Fˣ) :
      χ (typeASteinbergDefect α x y) = ρ (typeASteinbergDefect α x y) := by
    apply inl_injective C
    rw [show inl C (χ (typeASteinbergDefect α x y)) = p (typeASteinbergDefect α x y).val from
      C.inl_kernelCoefficient (pK (typeASteinbergDefect α x y))]
    let β := typeARootCoordinate f α
    let g := steinbergPushoutHom hc' ρ'
    have hg : (projection C).comp g = typeASteinbergProjection s F := rfl
    calc
      _ = (rootCorootPowerDefect n (projection_surjective C) hn C.ker_projection_le_center
          (C.ker_projection_pow n hA) β.property x y).val :=
        coordinateSteinbergHom_torusDefect f C n hn hA α x y
      _ = g (typeASteinbergDefect β x y).val :=
        (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective C) hn
          C.ker_projection_le_center (C.ker_projection_pow n hA) g hg β x y).symm
      _ = inl C (ρ' (typeASteinbergDefect β x y)) := steinbergPushoutHom_kernel hc' ρ' _
      _ = _ := congrArg (inl C) (hρ α x y).symm
  have hθ (α : TypeARoot (r + 1)) (x y : Fˣ) : θ (typeASteinbergDefect α x y) = 1 :=
    div_eq_one.mpr (hχ α x y)
  have heq : χ k = ρ k :=
    div_eq_one.mp (steinbergKernelCharacter_eq_one_of_defects hc θ n hn hA hθ k)
  exact (C.inl_kernelCoefficient (pK k)).symm.trans (congrArg (inl C) heq)

/-- The descended coordinate inclusion is determined by the common torus
symbols for finite-exponent coefficients. -/
noncomputable def coordinatePushoutMapDataOfDefects : NormalizedTwoCocycle.MapData
    (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) (σ') (MonoidHom.id A)
    (slCoordinateEmbedding f) :=
  (Section.ofSurjective (q := typeASteinbergProjection r F) (typeASteinbergProjection_surjective r F)).centralPushoutMapData
    ρ hc (σ') (slCoordinateEmbedding f) (coordinateSteinbergHom f (σ') n hn hA)
    (coordinateSteinbergHom_right f (σ') n hn hA)
    (coordinateSteinbergHom_kernel f hc hc' ρ ρ' n hn hA hρ)

include hc hTor hρ in
private theorem coordinateSteinbergHom_kernel_of_presentation (k : (typeASteinbergProjection r F).ker) :
    coordinateSteinbergHom f (σ') n hn hA k.val = inl (σ') (ρ k) := by
  let C := σ'
  let q := typeASteinbergProjection r F
  let p := coordinateSteinbergHom f C n hn hA
  let T := ((p.comp q.ker.subtype).eqLocus ((inl C).comp ρ)).map q.ker.subtype
  have hT : T ≤ q.ker := by
    rintro _ ⟨k, _, rfl⟩
    exact k.property
  let : T.Normal := Subgroup.normal_of_le_center (hT.trans hc)
  let q₀ := SteinbergGroup.toTorusDefectQuotient (F := F) (typeASteinbergData r)
  have hker : q.ker = q₀.ker := by
    change (typeASteinbergProjection r F).ker = _
    rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective _ _ hTor]
  have hle : q.ker ≤ T := by
    rw [hker, SteinbergGroup.ker_toTorusDefectQuotient]
    apply Subgroup.normalClosure_le_normal
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨α, x, y, rfl⟩ := hw
    refine ⟨typeASteinbergDefect α x y, ?_, rfl⟩
    change p (typeASteinbergDefect α x y).val = inl C (ρ (typeASteinbergDefect α x y))
    let β := typeARootCoordinate f α
    let kβ := typeASteinbergDefect β x y
    let g := steinbergPushoutHom hc' ρ'
    have hg : (projection C).comp g = typeASteinbergProjection s F := rfl
    calc
      _ = (rootCorootPowerDefect n (projection_surjective C) hn C.ker_projection_le_center
          (C.ker_projection_pow n hA) β.property x y).val :=
        coordinateSteinbergHom_torusDefect f C n hn hA α x y
      _ = g kβ.val := (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective C) hn
        C.ker_projection_le_center (C.ker_projection_pow n hA) g hg β x y).symm
      _ = inl C (ρ' kβ) := steinbergPushoutHom_kernel hc' ρ' kβ
      _ = _ := congrArg (inl C) (hρ α x y).symm
  obtain ⟨k', hk', heq⟩ := hle k.property
  have hkk : k' = k := Subtype.ext heq
  subst k'
  exact hk'

/-- The coordinate inclusion between the central Steinberg pushouts, for coefficients killed by
an integer nonzero in the field. -/
noncomputable def coordinatePushoutMapData : NormalizedTwoCocycle.MapData
    (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) (σ') (MonoidHom.id A)
    (slCoordinateEmbedding f) :=
  (Section.ofSurjective (q := typeASteinbergProjection r F) (typeASteinbergProjection_surjective r F)).centralPushoutMapData
    ρ hc (σ') (slCoordinateEmbedding f) (coordinateSteinbergHom f (σ') n hn hA)
    (coordinateSteinbergHom_right f (σ') n hn hA)
    (coordinateSteinbergHom_kernel_of_presentation f hc hc' ρ ρ' n hn hA hTor hρ)

/-- The descended map is an embedding because the coordinate inclusion is injective. -/
theorem coordinatePushoutMapData_injective :
    Function.Injective (coordinatePushoutMapData f hc hc' ρ ρ' n hn hA hTor hρ).toMonoidHom :=
  (coordinatePushoutMapData f hc hc' ρ ρ' n hn hA hTor hρ).injective Function.injective_id
    (slCoordinateEmbedding_injective f)

/-- The image is the full preimage of the smaller special linear group. -/
theorem coordinatePushoutMapData_range :
    (coordinatePushoutMapData f hc hc' ρ ρ' n hn hA hTor hρ).toMonoidHom.range =
      (slCoordinateEmbedding f).range.comap (projection (σ')) := by
  let M := coordinatePushoutMapData f hc hc' ρ ρ' n hn hA hTor hρ
  ext x
  change x ∈ M.toMonoidHom.range ↔ projection (σ') x ∈ (slCoordinateEmbedding f).range
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.right, rfl⟩
  · rintro ⟨g, hg⟩
    refine ⟨⟨x.left / M.cochain g, g⟩, NormalizedTwoCocycle.Extension.ext ?_ hg⟩
    exact div_mul_cancel _ _

end Langlands.KazhdanPatterson
