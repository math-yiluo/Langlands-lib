import Langlands.Endoscopy.CoTempered.FieldComponent
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

/-! # Testing the field interchange by a single character comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Matrix
open Langlands.LocalFactor CommonClosure
universe u t v k i g r o

namespace FieldComponent

private theorem compare {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    {n m : ℕ} (ρ : ARep nonarchimedean (weilSubgroup F E) n)
    (τ : ARep nonarchimedean (weilSubgroup F E) m) :
    (⟨n, aClassOf ρ⟩ : Σ j, AClass nonarchimedean (weilSubgroup F E) j) = ⟨m, aClassOf τ⟩ ↔
      ∀ z, trace (ρ.val z).val = trace (τ.val z).val := by
  constructor
  · intro h z
    have e : n = m := congrArg Sigma.fst h
    subst m
    have he : aClassOf ρ = aClassOf τ := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨g, hg⟩ := Quotient.exact he
    rw [← trace_units_conj g, ← Units.val_mul, hg z, ← Units.val_mul, mul_inv_cancel_right]
  · intro h
    have e : n = m := by simpa using h 1
    subst m
    have he : (matrixObject ρ.val).representation.character =
        (matrixObject τ.val).representation.character := by
      funext z
      change LinearMap.trace ℂ _ (toLin' (ρ.val z).val) = LinearMap.trace ℂ _ (toLin' (τ.val z).val)
      rw [trace_toLin'_eq, trace_toLin'_eq, h]
    have ss := (completeReducibility F E n).2
    obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
      (ss ρ) (ss τ) he
    let g : ComplexGL n := GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
    suffices hclass : aClassOf ρ = aClassOf τ by rw [hclass]
    refine Quotient.sound ⟨g, fun z => ?_⟩
    change g * ρ.val z = τ.val z * g
    apply GeneralLinearGroup.toLin.injective
    rw [map_mul, map_mul, show GeneralLinearGroup.toLin g = _ from
      GeneralLinearGroup.toLin.apply_symm_apply _]
    exact Units.ext (f.isIntertwining' z)

end FieldComponent

theorem fieldComponent : FieldComponentStatement.{u,t,v,k,i,g,r,o} := by
  intro cat V _ _ K B P M A x
  have test (b c) : M.Swapped b c ↔ ∀ w d a,
      trace ((B.block x.G x.field_eq c).val ((w,d),a)).val =
        trace ((B.block x.G x.field_eq b).val ((w,a),d)).val := by
    unfold StarFieldModels.Swapped
    rw [FieldComponent.compare P.F P.E]
    constructor
    · intro h w d a
      obtain ⟨w, rfl⟩ := (M.models.weil x.G x.field_eq).symm.surjective w
      rw [M.models.trace, M.models.trace]
      exact h ((w,d),a)
    · rintro h ⟨⟨w,d⟩,a⟩
      have he := h ((M.models.weil x.G x.field_eq).symm w) d a
      rw [M.models.trace, M.models.trace] at he
      exact he
  refine ⟨test, fun s ex => ⟨fun b => (test b (s b)).2 (ex.trace b), ?_⟩⟩
  intro σ hσ
  have ground : GroundCompatible M.models := by
    intro y z w w'
    rw [← Subtype.val_inj, M.agrees, M.agrees, P.base.injective.eq_iff]
  have he : σ = s := by
    ext b
    apply ((cat A M.models ground).2 x).injective
    funext ⟨⟨w,d⟩,a⟩
    exact ((test b (σ b)).1 (hσ b) w d a).trans (ex.trace b w d a).symm
  subst σ
  exact ⟨rfl, fun _ h => h⟩

end Langlands.Endoscopy.CoTempered
