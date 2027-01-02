import Langlands.Stabilization.Descent.IntegralReciprocity
import Langlands.Stabilization.Descent.Ramification
import Langlands.Endoscopy.Global.AuxiliaryCharacter
import Langlands.Weil.Local.AssemblyProof

/-! # The integral edge of the descent character diagram -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Weil.Local
open CategoryTheory
open scoped NumberField
open scoped MonoidalCategory Langlands.Global.AdelicFunctoriality.FiniteExtension Classical

namespace Langlands.Endoscopy.Global.Setting.WeilModel

variable {F : Type} [Field F] [NumberField F] {S : Setting F} (B : S.WeilModel)
    (v : FinitePlace F)

private theorem inertia_congr {K : Type} [Field K]
    {a b : ValuativeRel K} {t u : TopologicalSpace K}
    (ha : a = b) (ht : t = u)
    [h : @IsNonarchimedeanLocalField K _ a t] [h' : @IsNonarchimedeanLocalField K _ b u] :
    @LocalGalois.absoluteInertia K _ a t h =
      @LocalGalois.absoluteInertia K _ b u h' := by
  subst b u
  rfl

/-- Agreement of inertia for the completion presentation and the canonical
p-adic field presentation. -/
theorem inertia_eq : inertia v =
    (padicField v).absoluteInertia (padicField v).canonicalTopologicalData := by
  exact inertia_congr (FiniteCompletion.topologicalData_valuativeRel_eq v).symm
    (completion_topology_eq v) (h := FiniteCompletion.isNonarchimedeanLocalField v)
    (h' := (padicField v).canonicalTopologicalData.localField)

/-- The chosen identification of the finite local Weil group. -/
def atFinite : localWeilGroup (padicField v) ≃ₜ* S.Wv (.inr v) :=
  (B.finite v).choose

theorem atFinite_mem (i : localWeilGroup (padicField v)) :
    B.atFinite v i ∈ S.weilInertia v ↔ i ∈ localInertia (padicField v) := by
  change S.localProjection (.inr v) ((B.finite v).choose i) ∈ inertia v ↔ _
  rw [(B.finite v).choose_spec.1, inertia_eq, localInertia_eq_comap]
  rfl

/-- Identify inertia in the arithmetic Weil model with inertia in the
specified local group, compatibly with localization. -/
def atInertia : localInertia (padicField v) ≃* S.weilInertia v where
  toFun i := ⟨B.atFinite v i.val, (B.atFinite_mem v _).mpr i.property⟩
  invFun i := ⟨(B.atFinite v).symm i.val, (B.atFinite_mem v _).mp (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact i.property)⟩
  left_inv i := Subtype.ext ((B.atFinite v).symm_apply_apply i.val)
  right_inv i := Subtype.ext ((B.atFinite v).apply_symm_apply i.val)
  map_mul' i j := Subtype.ext (map_mul (B.atFinite v) i.val j.val)

theorem atInertia_val (i : localInertia (padicField v)) :
    (B.atInertia v i).val = B.atFinite v i.val := rfl

end Langlands.Endoscopy.Global.Setting.WeilModel

namespace Langlands.Stabilization.Descent.DescentCharacterFibre.Edges

open Endoscopy.Data Endoscopy.Parameter GeometricCoefficients DescentFibre InertiaDiagram
open ClassFieldTheory.Global ClassFieldTheory.Local

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
    {R : DescentChart X.L} [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
    {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
    {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
    (E : Edges M σ) (B : X.base.WeilModel) (v : Outside V)
    (Z : (M.localDiagram v).Sharp)
    (hun : ∀ i z, Z.d z = 1 → Z.action i z = z)
    {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (w : FinitePlace L) [w.asIdeal.LiesOver v.val.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    [Fintype Gal(w.adicCompletion L/v.val.adicCompletion F)]
    (D : Rep.{0} IntegerScalars.{0} Gal(w.adicCompletion L/v.val.adicCompletion F))
    [Module.Free IntegerScalars.{0} D]
    {T : Outside V → Type} [∀ u, CommGroup (T u)] {Q : Type} [CommGroup Q]

/-- The third test of VII.6.5, reduced to the equality of the two evaluations
on elementary tensors for lifted cycles. The upper field splits an unramified
torus mapping onto the integral abelianization. -/
theorem integral_iff
    (q : Multiplicative (localUnitsRepresentation v.val w ⊗ D).ρ.invariants →* T v)
    (hq : Function.Surjective q)
    (j : Z.d.ker →* (Multiplicative D →* ℂˣ)) (hj : Function.Injective j)
    (q₃ : (∀ u, T u) →* Q) (dual : R.Parameters → Q →* ℂˣ)
    (eval : ∀ (x : R.liftedCycles) (i : localInertia (padicField v.val)) (m : D),
      dual (R.parameter x)
        (q₃ (Pi.mulSingle v (q (UnitNorm.probe v.val w D m (UnitNorm.reciprocity v.val w he i))))) =
      j (E.ramification v Z hun (R.parameter x) (B.atInertia v.val i)) (Multiplicative.ofAdd m))
    (p : R.Parameters) :
    E.r v p ∈ (E.φ v).range ↔ ∀ x, dual p (q₃ (Pi.mulSingle v x)) = 1 := by
  let a : T v →* ∀ u, T u := MonoidHom.mk' (Pi.mulSingle v) (by
    intro x y
    funext u
    by_cases h : u = v
    · subst u
      simp
    · simp [Pi.mulSingle_eq_of_ne h])
  let χ := (dual p).comp (q₃.comp a)
  let r := (E.ramification v Z hun p).comp (B.atInertia v.val).toMonoidHom
  have h : r = 1 ↔ χ = 1 := by
    apply UnitNorm.detects v.val w he D q hq j hj
    intro i m
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective R.liftedBoundaries p
    change R.parameter x = p at hx
    subst p
    exact eval x i m
  rw [E.ramification_iff v Z hun]
  have hr : E.ramification v Z hun p = 1 ↔ r = 1 := by
    constructor
    · intro h₁
      exact MonoidHom.ext fun i => DFunLike.congr_fun h₁ (B.atInertia v.val i)
    · intro h₁
      apply MonoidHom.ext
      intro i
      obtain ⟨a, rfl⟩ := (B.atInertia v.val).surjective i
      exact DFunLike.congr_fun h₁ a
  rw [hr, h]
  exact ⟨fun hχ x => DFunLike.congr_fun hχ x, fun hx => MonoidHom.ext hx⟩

end Langlands.Stabilization.Descent.DescentCharacterFibre.Edges
