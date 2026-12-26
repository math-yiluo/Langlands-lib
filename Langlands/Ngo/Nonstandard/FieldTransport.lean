import Langlands.Ngo.Nonstandard.GenericMonodromy
import Langlands.AlgebraicGeometry.ProEtaleSectionPullbackScalar
import Langlands.Ngo.Nonstandard.SectionTransport

/-! # Transport along isomorphic geometric points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Geometry.LambdaAdicWeilSheaf Langlands.AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  ModuleRingedComparison.internalPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {B : Scheme.{u}}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
variable {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {b : Spec (.of K) ⟶ B} {c : Spec (.of L) ⟶ B}
    (a : Spec (.of L) ⟶ Spec (.of K)) [IsIso a] (h : a ≫ b = c) (N : Modules ℓ B)

omit [IsIso a] [IsAlgClosed K] [IsAlgClosed L] in
private lemma scalar_transport (r : PadicAlgCl ℓ) :
    (Functor.Monoidal.εIso (a)^*⟦Λ⟧).hom ≫ (a)^*⟦Λ⟧.map (pointUnitEndRingHom ℓ K r).asHom ≫
      (Functor.Monoidal.εIso (a)^*⟦Λ⟧).inv = (pointUnitEndRingHom ℓ L r).asHom := by
  rw [← scalarEndRingHom_eq_pointUnitEndRingHom, ← scalarEndRingHom_eq_pointUnitEndRingHom]
  exact εIso_hom_comp_map_scalarEndRingHom_comp_εIso_inv ℓ a r

private lemma compare_sections {D : Type*} [Add D]
    {V W : ModuleCat.{u+1} (PadicAlgCl ℓ)} (p : D → V) (q : D → W)
    (hp : Function.Bijective p) (hq : Function.Bijective q)
    (ha : ∀ x y, p (x + y) = p x + p y) (hb : ∀ x y, q (x + y) = q x + q y)
    (s : PadicAlgCl ℓ → D → D)
    (hs : ∀ a x, p (s a x) = a • p x) (ht : ∀ a x, q (s a x) = a • q x) :
    ∃ e : V ≃ₗ[PadicAlgCl ℓ] W, ∀ x, e (p x) = q x := by
  let P := Equiv.ofBijective p hp
  let Q := Equiv.ofBijective q hq
  let e := P.symm.trans Q
  have he (x : D) : e (p x) = q x := congrArg Q (P.symm_apply_apply x)
  refine ⟨{ toEquiv := e, map_add' := ?_, map_smul' := ?_ }, he⟩
  · intro v w
    obtain ⟨x, rfl⟩ := hp.surjective v
    obtain ⟨y, rfl⟩ := hp.surjective w
    change e (p x + p y) = e (p x) + e (p y)
    rw [← ha, he, he, he, hb]
  intro a z
  obtain ⟨x, rfl⟩ := hp.surjective z
  change e (a • p x) = a • e (p x)
  rw [← hs, he, he, ht]

omit [IsAlgClosed K] in
private lemma transport_bijective :
    Function.Bijective (fun w => fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N w)) :=
  (fieldSectionValue ℓ L _).bijective.comp (sectionTransport_bijective Λ a h N)

private lemma value_add (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of L))) Ab.{u+1})
    (condensedRingObj Λ (Spec (.of L)))) (x y : 𝟙ₘ ⟶ M) :
    fieldSectionValue ℓ L M (x + y) = fieldSectionValue ℓ L M x + fieldSectionValue ℓ L M y :=
  (fieldSectionValue ℓ L M).map_add' x y

private lemma comp_add {D E F : Type*} [Add D] [Add E] [Add F]
    (p : D → E) (q : E → F) (hp : ∀ x y, p (x + y) = p x + p y)
    (hq : ∀ x y, q (x + y) = q x + q y) (x y : D) :
    q (p (x + y)) = q (p x) + q (p y) := by rw [hp, hq]

omit [IsIso a] [IsAlgClosed K] in
private lemma transport_add (v w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N (v + w)) =
      fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N v) +
        fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N w) := by
  exact comp_add (upperStarSectionMap Λ a h N) (fieldSectionValue ℓ L _)
    (sectionTransport_add Λ a h N) (value_add _) v w

omit [IsIso a] [IsAlgClosed K] in
private lemma transport_smul (r : PadicAlgCl ℓ) (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N ((pointUnitEndRingHom ℓ K r).asHom ≫ w)) =
      r • fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N w) := by
  rw [upperStarSectionMap_unit_comp, scalar_transport, fieldSectionValue_smul]

private lemma exists_fieldTransport :
    ∃ e : (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N) ≃ₗ[PadicAlgCl ℓ]
        (fieldFiber L ℓ).obj ((c)^*⟦Λ⟧.obj N),
      ∀ w, e (fieldSectionValue ℓ K _ w) =
        fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N w) := by
  refine compare_sections (V := (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N))
    (W := (fieldFiber L ℓ).obj ((c)^*⟦Λ⟧.obj N)) (fieldSectionValue ℓ K _)
    (fun w => fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N w))
    (fieldSectionValue ℓ K _).bijective (transport_bijective a h N)
    (fieldSectionValue ℓ K _).map_add' (transport_add a h N)
    (fun r w => (pointUnitEndRingHom ℓ K r).asHom ≫ w) (fieldSectionValue_smul ℓ K _)
    (transport_smul a h N)

/-- Linear identification obtained by pulling sections across an isomorphism over the base. -/
def fieldTransport : (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N) ≃ₗ[PadicAlgCl ℓ]
    (fieldFiber L ℓ).obj ((c)^*⟦Λ⟧.obj N) := (exists_fieldTransport a h N).choose

lemma fieldTransport_section (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    fieldTransport a h N (fieldSectionValue ℓ K _ w) =
      fieldSectionValue ℓ L _ (upperStarSectionMap Λ a h N w) :=
  (exists_fieldTransport a h N).choose_spec w

lemma fieldPull_section (σ : Spec (.of K) ⟶ Spec (.of K)) (hσ : σ ≫ b = b)
    (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    fieldPull b σ hσ N (fieldSectionValue ℓ K _ w) =
      fieldSectionValue ℓ K _ (upperStarSectionMap Λ σ hσ N w) := by
  rw [fieldPull, AddEquiv.symm_apply_apply]

/-- Transport intertwines pullbacks along corresponding automorphisms of the points. -/
lemma fieldTransport_pull (σ : Spec (.of K) ⟶ Spec (.of K)) (hσ : σ ≫ b = b)
    (τ : Spec (.of L) ⟶ Spec (.of L)) (hτ : τ ≫ c = c) (sq : a ≫ σ = τ ≫ a)
    (z : (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N)) :
    fieldTransport a h N (fieldPull b σ hσ N z) =
      fieldPull c τ hτ N (fieldTransport a h N z) := by
  obtain ⟨w, rfl⟩ := (fieldSectionValue ℓ K _).surjective z
  rw [fieldPull_section, fieldTransport_section, fieldTransport_section, fieldPull_section]
  have h₁ : (a ≫ σ) ≫ b = c := by rw [Category.assoc, hσ, h]
  have h₂ : (τ ≫ a) ≫ b = c := by rw [Category.assoc, h, hτ]
  rw [upperStarSectionMap_upperStarSectionMap Λ a σ hσ h h₁,
    upperStarSectionMap_upperStarSectionMap Λ τ a h hτ h₂,
    upperStarSectionMap_congr Λ sq h₁ h₂]

/-- Evaluating the comparison for successive pullbacks intertwines the two
actions at the same geometric point, before and after changing the base. -/
lemma fieldPull_base {X : Scheme.{u}} (f : B ⟶ X) (M : Modules ℓ X)
    (σ : Spec (.of K) ⟶ Spec (.of K)) (hσ : σ ≫ b = b) (hf : σ ≫ b ≫ f = b ≫ f)
    (z : (fieldFiber K ℓ).obj ((b ≫ f)^*⟦Λ⟧.obj M)) :
    (fieldFiber K ℓ).map ((upperStarComp Λ b f).hom.app M)
        (fieldPull (b ≫ f) σ hf M z) =
      fieldPull b σ hσ ((f)^*⟦Λ⟧.obj M)
        ((fieldFiber K ℓ).map ((upperStarComp Λ b f).hom.app M) z) := by
  obtain ⟨w, rfl⟩ := (fieldSectionValue ℓ K _).surjective z
  rw [fieldPull_section, ← fieldSectionValue_comp, ← fieldSectionValue_comp,
    sectionTransport_base Λ σ hσ f hf]
  exact (fieldPull_section ((f)^*⟦Λ⟧.obj M) σ hσ (w ≫ (upperStarComp Λ b f).hom.app M)).symm

end Langlands.Ngo.Nonstandard
