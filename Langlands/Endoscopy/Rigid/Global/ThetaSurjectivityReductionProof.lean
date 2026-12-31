import Langlands.Endoscopy.Rigid.Global.ThetaSurjectivityReduction
import Langlands.Endoscopy.Rigid.Global.ThetaRelative
import Langlands.Endoscopy.Rigid.Global.ThetaCup
import Langlands.Endoscopy.Rigid.Global.ThetaDescent

/-! # Global evaluation from relative degree-two Tate comparison -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Multiplicative Theta
open scoped Classical

universe u v

namespace Theta

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}
  {A : Type v} [CommGroup A] [MulDistribMulAction Gal(AlgebraicClosure F/F) A]

local notation "Q" => i.level.Quot
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Combine the finite comparison with a change of finite representative. -/
private theorem realize (E : PExtension ι) (c : discreteCocycles Γ A)
    (d : LevelCocycle ι i) (hd : d.toClass = E.toClass.finiteImage i)
    (f : LevelPoints ι i K →* A) (hf : ∀ (σ : Γ) p, f (σ • p) = σ • f p)
    (h : ∃ g : Γ → A, IsLocallyConstant g ∧ ∀ σ τ,
      c.val (σ, τ) * g (σ * τ) = g σ * (σ • g τ) * f (d.val (σ, τ))) :
    ∃ φ : InvariantHom ι (⊤ : Subgroup A), transgression E φ = DiscreteH2.mk c := by
  obtain ⟨g, hg, he⟩ := h
  let φ : InvariantHom ι (⊤ : Subgroup A) :=
    ⟨f.comp (proj ι i K).toMonoidHom, ((IsLocallyConstant.iff_continuous _).mpr
      (proj ι i K).continuous).comp f, fun _ => trivial, fun σ p => hf σ (proj ι i K p)⟩
  refine ⟨φ, Eq.symm ?_⟩
  suffices ∀ ξ : BandH2 ι, d.toClass = ξ.finiteImage i →
      DiscreteH2.mk c = ξ.push φ.val φ.property.1 φ.property.2.2 from this _ hd
  intro ξ
  induction ξ using Quotient.inductionOn with
  | _ e =>
    intro hξ
    change d.toClass = (e.finiteImage i).toClass at hξ
    obtain ⟨b, hb, hk⟩ := Quotient.exact hξ
    apply (DiscreteH2.mk_eq_iff _ _).mpr
    refine ⟨g * (f ∘ b), hg.mul (((IsLocallyConstant.iff_continuous _).mpr hb).comp f),
      fun σ τ => ?_⟩
    have h' := congrArg f (hk σ τ)
    simp only [map_mul, hf] at h'
    change c.val (σ, τ) * (g (σ * τ) * f (b (σ * τ))) =
      (g σ * f (b σ)) * (σ • (g τ * f (b τ))) * f ((e.finiteImage i).val (σ, τ))
    rw [← mul_assoc, he, mul_assoc, h', smul_mul']
    ac_rfl

/-- Multiply the arithmetic comparison cochain by the correction arising
from the roots in the finite cup, and descend to finite coefficients. -/
private theorem compare [Finite A] {X : Type u} [AddCommGroup X] [DistribMulAction Q X]
    (R : Presentation Q K A i.level.order.val X)
    (hc : ∀ (σ : Γ) (x : X) (a : A),
      R.char (ofAdd (i.quotient σ • x)) (σ • a) = σ • R.char (ofAdd x) a)
    (c : discreteCocycles Γ A) (a : Q → Q → Multiplicative X →* i.fieldˣ)
    (t : Q → Multiplicative X →* i.fieldˣ)
    (z : i.TateCocycle ι) (b : i.PlacesAbove ι)
    {d : X →+ (i.PlacesAbove ι → ℤ)} (P : DivisorLift R d)
    (ha : ∀ σ τ x, fromField i (a (i.quotient σ) (i.quotient τ) (ofAdd x)) =
      R.char (ofAdd x) (c.val (σ, τ)))
    (ht : ∀ q r x, a q r (ofAdd x) * t (q * r) (ofAdd x) =
          t q (ofAdd x) *
            Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv (t r (ofAdd (q⁻¹ • x))) *
            ∏ w, (z (q, r)).ratio w b ^ d x w) :
    ∃ g : Γ → A, IsLocallyConstant g ∧ ∀ σ τ,
      c.val (σ, τ) * g (σ * τ) = g σ * (σ • g τ) *
        P.evaluate ((z.ratioComponent.lift.finiteCup b).val (σ, τ)) := by
  let C (q : Q) := (fromField i).comp (t q) * P.correction b z.ratioComponent q
  refine R.descend_cochain hc c.val
    (fun p => P.evaluate ((z.ratioComponent.lift.finiteCup b).val p)) C ?_
  intro σ τ x
  have e := congrArg (fromField i) (ht (i.quotient σ) (i.quotient τ) x)
  rw [map_mul, ha, ← map_mul i.quotient, map_mul (fromField i), map_mul (fromField i),
    fromField_action, map_prod] at e
  simp only [map_zpow] at e
  have cup := P.char_finiteCup b z.ratioComponent σ τ x
  have prod : (∏ w, (z.ratioComponent.a (i.quotient σ) (i.quotient τ)).val w b ^ d x w) =
      ∏ w, fromField i ((z (i.quotient σ, i.quotient τ)).ratio w b) ^ d x w := rfl
  rw [prod] at cup
  simp only [C, MonoidHom.mul_apply, MonoidHom.comp_apply, smul_mul']
  rw [← mul_assoc, e, mul_assoc, mul_comm _ (P.correction _ _ _ _), ← cup]
  ac_rfl

end Theta
/-- The finite-coefficient reduction using distinguished finite images. -/
theorem thetaSurjectivityReduction : ThetaSurjectivityReduction.{u,v} := by
  intro hTate F _ _ ι T hT E hE A _ _ _ hA y
  obtain ⟨c, rfl⟩ := DiscreteH2.mk_surjective y
  obtain ⟨k, H⟩ := exists_splitting T hA c
  obtain ⟨X, hX, hQ, hfree, hfg, R, hc⟩ := H.presentation
  let i := T.stage k
  obtain ⟨S, _, hj, ht⟩ := hTate F ι i (hT k) X (H.relative R)
    (H.relative_one R c.property.2.1) (H.relative_cocycle R hc c.property.2.2)
  let j : Index F := ⟨i.level, S⟩
  obtain ⟨z, hz, he⟩ := hE j hj
  let b := Classical.choice hj.nonempty_places
  obtain ⟨d, t, hd, heq, et⟩ := ht z hz
  obtain ⟨P⟩ := exists_divisorLift (i := j) R d hj hd heq
  exact Theta.realize E c (z.ratioComponent.lift.finiteCup b) he P.evaluate (P.evaluate_smul hc)
    (Theta.compare (i := j) R hc c (H.relative R) t z b P
      (fun σ τ x => H.relative_apply R σ τ (ofAdd x)) (fun q r x => et q r x b))

end Langlands.Endoscopy.Rigid.Global
