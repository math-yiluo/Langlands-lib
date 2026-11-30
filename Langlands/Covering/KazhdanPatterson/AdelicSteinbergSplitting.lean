import Langlands.Covering.KazhdanPatterson.AdelicRationalSplitting
import Langlands.Covering.KazhdanPatterson.LevelNormalizedCocycle
import Langlands.Covering.KazhdanPatterson.SteinbergFieldMap

/-! # Rational descent for the adelic special-linear pushout -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Filter Function
open GroupExtensionPushout (Section)
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

section Local

variable {r : ℕ} {F E A : Type u} [Field F] [Field E] [CommGroup A] (f : F →+* E)
  (hc : (typeASteinbergProjection r E).ker ≤ Subgroup.center (TypeASteinbergGroup r E))
  (ρ : (typeASteinbergProjection r E).ker →* A)

/-- Scalar extension from the rational Steinberg group to a local pushout. -/
noncomputable def steinbergFieldPushoutMap
    (hc : (typeASteinbergProjection r E).ker ≤ Subgroup.center (TypeASteinbergGroup r E))
    (ρ : (typeASteinbergProjection r E).ker →* A) :
    TypeASteinbergGroup r F →* (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ).Extension :=
  let t := Section.ofSurjective (q := typeASteinbergProjection r E) (typeASteinbergProjection_surjective r E)
  (t.centralPushoutHom ρ hc).comp (SteinbergGroup.fieldMap (typeASteinbergData r) f)

theorem steinbergFieldPushoutMap_right (w : TypeASteinbergGroup r F) :
    (steinbergFieldPushoutMap f hc ρ w).right =
      Matrix.SpecialLinearGroup.map f (typeASteinbergProjection r F w) :=
  DFunLike.congr_fun (typeASteinbergProjection_fieldMap (r := r) f) w

theorem steinbergFieldPushoutMap_kernel (k : (typeASteinbergProjection r F).ker) :
    steinbergFieldPushoutMap f hc ρ k =
      inl (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ) (ρ (typeASteinbergKernelMap f k)) := by
  let t := Section.ofSurjective (q := typeASteinbergProjection r E) (typeASteinbergProjection_surjective r E)
  exact t.centralPushoutHom_kernel ρ hc (typeASteinbergKernelMap f k)

variable {K : Subgroup (SpecialLinearGroup (Fin (r + 1)) E)}

/-- The scalar-extension map expressed in the coordinates changed by the normalized cochain read
from `s`. These are adapted to `s` as a level splitting when `s` projects to the inclusion. -/
noncomputable def steinbergFieldPushoutLevelMap
    (s : K →* (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ).Extension) :=
  let σ := steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ
  (CentralTwoCocycle.levelNormalizationEquiv σ s).symm.toMonoidHom.comp
    (steinbergFieldPushoutMap f hc ρ)

theorem steinbergFieldPushoutLevelMap_right
    (s : K →* (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ).Extension)
    (w : TypeASteinbergGroup r F) :
    (steinbergFieldPushoutLevelMap f hc ρ s w).right =
      Matrix.SpecialLinearGroup.map f (typeASteinbergProjection r F w) := by
  let σ := steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ
  let e := CentralTwoCocycle.levelNormalizationEquiv σ s
  let x := steinbergFieldPushoutMap f hc ρ w
  change (e.symm x).right = _
  rw [← CentralTwoCocycle.levelNormalizationEquiv_right σ s (e.symm x)]
  change (e (e.symm x)).right = _
  rw [MulEquiv.apply_symm_apply]
  exact steinbergFieldPushoutMap_right f hc ρ w

theorem steinbergFieldPushoutLevelMap_kernel_left
    (s : K →* (steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ).Extension)
    (k : (typeASteinbergProjection r F).ker) :
    (steinbergFieldPushoutLevelMap f hc ρ s k).left = ρ (typeASteinbergKernelMap f k) := by
  let σ := steinbergPushoutCocycle (r := r) (F := E) (A := A) hc ρ
  let e := CentralTwoCocycle.levelNormalizationEquiv σ s
  change (e.symm (steinbergFieldPushoutMap f hc ρ k)).left = _
  rw [steinbergFieldPushoutMap_kernel]
  have he := CentralTwoCocycle.levelNormalizationEquiv_inl σ s (ρ (typeASteinbergKernelMap f k))
  rw [← he]
  change (e.symm (e _)).left = _
  rw [MulEquiv.symm_apply_apply]
  rfl

end Local

section Rational

variable {ι : Type v} {F A : Type u} {E : ι → Type u} [Field F] [CommGroup A] [∀ i, Field (E i)]
  {r : ℕ} {K : ∀ i, Subgroup (SpecialLinearGroup (Fin (r + 1)) (E i))}
  (D : RestrictedProductCocycleData K A)
  (g : ∀ i, TypeASteinbergGroup r F →* (D.localCocycle i).Extension)

private theorem steinbergRoots_generate :
    Subgroup.closure (Set.range fun p : TypeARoot (r + 1) × F =>
      SteinbergGroup.rootGenerator (typeASteinbergData r) p.1 p.2) =
      (⊤ : Subgroup (TypeASteinbergGroup r F)) :=
  PresentedGroup.closure_range_of _

variable
  (hlevel : ∀ (α : TypeARoot (r + 1)) (t : F), ∀ᶠ i in cofinite,
    g i (SteinbergGroup.rootGenerator (typeASteinbergData r) α t) ∈ D.liftedLevel i)
  (f : ∀ i, F →+* E i)
  (hf : ∀ i (x : TypeASteinbergGroup r F),
    (g i x).right = Matrix.SpecialLinearGroup.map (f i) (typeASteinbergProjection r F x))

/-- The rational Steinberg lifts form a restricted family once the root generators do. -/
noncomputable def steinbergAdelicRestrictedLift : TypeASteinbergGroup r F →* D.RestrictedLocalCovers :=
  D.restrictedLift g (D.eventually_liftedLevel_of_generators g steinbergRoots_generate
    (by rintro _ ⟨⟨α, t⟩, rfl⟩; exact hlevel α t))

include hf in
private theorem steinbergAdelicRestrictedLift_kills_kernel
    (hTor : Function.Injective (typeATorusQuotientProjection r F))
    (hrec : ∀ (α : TypeARoot (r + 1)) (a b : Fˣ),
      (∏ᶠ i, (g i (typeASteinbergDefect α a b).val).left) = 1) :
    (typeASteinbergProjection r F).ker ≤
      (D.coverMap.comp (steinbergAdelicRestrictedLift D g hlevel)).ker := by
  let q := SteinbergGroup.toTorusDefectQuotient (F := F) (typeASteinbergData r)
  have hk : (typeASteinbergProjection r F).ker = q.ker := by
    rw [typeASteinbergProjection_eq_comp, MonoidHom.ker_comp_of_injective _ _ hTor]
  rw [hk, SteinbergGroup.ker_toTorusDefectQuotient]
  apply Subgroup.normalClosure_le_normal
  intro w hw
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hw
  obtain ⟨α, a, b, rfl⟩ := hw
  let k := typeASteinbergDefect α a b
  apply (D.mem_ker_coverMap_iff (steinbergAdelicRestrictedLift D g hlevel k)).mpr
  refine ⟨fun i => ?_, hrec α a b⟩
  change (g i k).right = 1
  rw [hf, MonoidHom.mem_ker.mp k.property, map_one]

variable (hTor : Function.Injective (typeATorusQuotientProjection r F))
  (hrec : ∀ (α : TypeARoot (r + 1)) (a b : Fˣ),
    (∏ᶠ i, (g i (typeASteinbergDefect α a b).val).left) = 1)

/-- The adelic special-linear cover splits on the rational diagonal by descent from its
Steinberg group when the coefficients satisfy reciprocity on the torus defects. -/
noncomputable def steinbergAdelicRationalLift : SpecialLinearGroup (Fin (r + 1)) F →* D.cocycle.Extension :=
  D.diagonalLift (typeASteinbergProjection r F) (steinbergAdelicRestrictedLift D g hlevel)
    (typeASteinbergProjection_surjective r F)
    (steinbergAdelicRestrictedLift_kills_kernel D g hlevel f hf hTor hrec)

theorem steinbergAdelicRationalLift_right_apply (x : SpecialLinearGroup (Fin (r + 1)) F) (i : ι) :
    (steinbergAdelicRationalLift D g hlevel f hf hTor hrec x).right i =
      Matrix.SpecialLinearGroup.map (f i) x := by
  obtain ⟨w, rfl⟩ := typeASteinbergProjection_surjective r F x
  rw [steinbergAdelicRationalLift, RestrictedProductCocycleData.diagonalLift_apply_projection,
    RestrictedProductCocycleData.coverMap_right_apply]
  exact hf i w

end Rational

end Langlands.KazhdanPatterson
