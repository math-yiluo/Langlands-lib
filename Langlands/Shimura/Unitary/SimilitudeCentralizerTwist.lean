import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Langlands.Shimura.Unitary.SimilitudeCentralizerPoints

/-! # Hermitian twists of conjugate similitude centralizers -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.BaseChange Langlands.CentralSimple

section Centralizers

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

private theorem map_elementCentralizer (e : A ≃ₐ[k] A) (a : A) :
    (Subalgebra.centralizer k {a}).map e.toAlgHom = Subalgebra.centralizer k {e a} := by
  ext x
  obtain ⟨b, rfl⟩ := e.surjective x
  rw [Subalgebra.mem_map]
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨c, hc, h⟩
    change e c = e b at h
    have hcb : c = b := e.injective h
    subst c
    simpa only [_root_.map_mul] using congrArg e hc
  · intro h
    exact ⟨b, e.injective (by simpa only [_root_.map_mul] using h), rfl⟩

/-- An algebra equivalence carrying one element to another restricts to
an equivalence of their centralizer algebras. -/
def elementCentralizerCongr (e : A ≃ₐ[k] A) {a b : A} (h : e a = b) :
    Subalgebra.centralizer k {a} ≃ₐ[k] Subalgebra.centralizer k {b} :=
  (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (h ▸ map_elementCentralizer e a))

@[simp]
theorem elementCentralizerCongr_val (e : A ≃ₐ[k] A) {a b : A} (h : e a = b)
    (z : Subalgebra.centralizer k {a}) : (elementCentralizerCongr e h z).val = e z.val := rfl

end Centralizers

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A) (γ η : σ.similitudes)

local notation "B" => σ.similitudeCentralizerAlgebra γ
local notation "B'" => σ.similitudeCentralizerAlgebra η
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "τ'" => σ.similitudeCentralizerInvolution η
local notation "g" => σ.underlyingUnit γ
local notation "g'" => σ.underlyingUnit η

/-- The Gram unit of an algebra conjugator, regarded as a unit in the
centralizer algebra when it commutes with the original similitude. -/
def centralizerGramUnit (d : Aˣ) (hd : Commute (σ.units d * d) g) : (B)ˣ :=
  (elementCentralizerUnits (F := k) g).symm
    ⟨σ.units d * d, Subgroup.mem_centralizer_singleton_iff.mpr hd.eq⟩

@[simp]
theorem centralizerGramUnit_val (d : Aˣ) (hd : Commute (σ.units d * d) g) :
    Units.map (B).val.toMonoidHom (σ.centralizerGramUnit γ d hd) = σ.units d * d := by
  rw [← elementCentralizerUnits_val]
  exact congrArg Subtype.val ((elementCentralizerUnits (F := k) g).apply_symm_apply _)

theorem centralizerGramUnit_fixed (d : Aˣ) (hd : Commute (σ.units d * d) g) :
    (τ) (σ.centralizerGramUnit γ d hd : B) = (σ.centralizerGramUnit γ d hd : B) := by
  apply Subtype.ext
  have h := congrArg Units.val (centralizerGramUnit_val σ γ d hd)
  change ((σ.centralizerGramUnit γ d hd : B) : A) = ((σ.units d * d : Aˣ) : A) at h
  change σ ((σ.centralizerGramUnit γ d hd : B) : A) = _
  rw [h]
  exact congrArg Units.val (by simp : σ.units (σ.units d * d) = σ.units d * d)

/-- Conjugation of the original units identifies the two rational centralizer algebras. -/
def similitudeCentralizerConj (d : Aˣ) (hd : g' = d * g * d⁻¹) : B ≃ₐ[k] B' :=
  elementCentralizerCongr (unitConjugationAlgEquiv d) (congrArg Units.val hd.symm)

@[simp]
theorem similitudeCentralizerConj_val (d : Aˣ) (hd : g' = d * g * d⁻¹) (x : B) :
    (σ.similitudeCentralizerConj γ η d hd x).val = unitConjugationAlgEquiv (F := k) d x.val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport back along the algebra conjugator gives the hermitian twist
by the symmetric Gram unit. -/
theorem similitudeCentralizerConj_involution (d : Aˣ) (hd : g' = d * g * d⁻¹)
    (hc : Commute (σ.units d * d) g) (x : B) :
    let m := σ.centralizerGramUnit γ d hc
    let e := σ.similitudeCentralizerConj γ η d hd
    e ((τ).hermitianTwist m (σ.centralizerGramUnit_fixed γ d hc) x) = (τ') (e x) := by
  dsimp only
  apply Subtype.ext
  let m := σ.centralizerGramUnit γ d hc
  have hm : Units.map (B).val.toMonoidHom m = σ.units d * d := centralizerGramUnit_val σ γ d hc
  have hleft : d * Units.map (B).val.toMonoidHom m⁻¹ = (σ.units d)⁻¹ := by
    rw [_root_.map_inv, hm, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hright : Units.map (B).val.toMonoidHom m * d⁻¹ = σ.units d := by
    rw [hm, mul_assoc, mul_inv_cancel, mul_one]
  change (d : A) * ((↑(Units.map (B).val.toMonoidHom m⁻¹) : A) * σ x.val *
      (↑(Units.map (B).val.toMonoidHom m) : A)) * (↑(d⁻¹ : Aˣ) : A) =
    σ ((d : A) * x.val * (↑(d⁻¹ : Aˣ) : A))
  rw [← mul_assoc, ← mul_assoc (d : A), mul_assoc ((d : A) * _ * _),
    ← Units.val_mul, hleft, ← Units.val_mul, hright, σ.apply_mul, σ.apply_mul]
  have hInv : σ (↑(d⁻¹ : Aˣ) : A) = (↑((σ.units d)⁻¹ : Aˣ) : A) :=
    congrArg Units.val (σ.units_inv d)
  rw [hInv, mul_assoc]
  rfl

section ScalarExtension

variable (R : Type*) [CommRing R] [Algebra k R] [Module.Flat k R]

local notation "AR" => R ⊗[k] A
local notation "s" => σ.baseChange R
local notation "gR" => extendUnit (F := k) R g
local notation "gR'" => extendUnit (F := k) R g'

/-- Conjugation of the extended units transports the scalar-extended
centralizer algebras. -/
def similitudeCentralizerBaseChangeConj (u : ARˣ) (hu : gR' = u * gR * u⁻¹) :
    (R ⊗[k] B) ≃ₐ[R] (R ⊗[k] B') :=
  (baseChangeElementCentralizer R (g : A)).trans
    ((elementCentralizerCongr (unitConjugationAlgEquiv (F := R) u)
      (congrArg Units.val hu.symm)).trans (baseChangeElementCentralizer R (g' : A)).symm)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem similitudeCentralizerInclusion_baseChangeConj (u : ARˣ) (hu : gR' = u * gR * u⁻¹)
    (x : R ⊗[k] B) :
    σ.similitudeCentralizerInclusion η R (σ.similitudeCentralizerBaseChangeConj γ η R u hu x) =
      unitConjugationAlgEquiv (F := R) u (σ.similitudeCentralizerInclusion γ R x) := by
  change (baseChangeElementCentralizer R (g' : A) ((baseChangeElementCentralizer R (g' : A)).symm
    (elementCentralizerCongr (unitConjugationAlgEquiv (F := R) u) (congrArg Units.val hu.symm)
      (baseChangeElementCentralizer R (g : A) x)))).val = _
  rw [(baseChangeElementCentralizer R (g' : A)).apply_symm_apply, elementCentralizerCongr_val]
  rfl

theorem similitudeCentralizerBaseChangeConj_involution (u : ARˣ)
    (hu : gR' = u * gR * u⁻¹)
    (huσ : ∀ a : AR, unitConjugationAlgEquiv (F := R) u (s a) =
      s (unitConjugationAlgEquiv (F := R) u a))
    (x : R ⊗[k] B) :
    σ.similitudeCentralizerBaseChangeConj γ η R u hu ((τ).baseChange R x) =
      (τ').baseChange R (σ.similitudeCentralizerBaseChangeConj γ η R u hu x) := by
  apply σ.similitudeCentralizerInclusion_injective η R
  rw [similitudeCentralizerInclusion_baseChangeConj, similitudeCentralizerInclusion_involution,
    huσ, similitudeCentralizerInclusion_involution, similitudeCentralizerInclusion_baseChangeConj]

/-- The algebra isomorphism from the twisted to the original centralizer
after a scalar extension where a similitude conjugates the two elements. -/
def similitudeCentralizerTwistIntertwiner (d : Aˣ) (hd : g' = d * g * d⁻¹)
    (u : ARˣ) (hu : gR' = u * gR * u⁻¹) : (R ⊗[k] B) ≃ₐ[R] (R ⊗[k] B) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R)
    (σ.similitudeCentralizerConj γ η d hd)).trans
      (σ.similitudeCentralizerBaseChangeConj γ η R u hu).symm

theorem similitudeCentralizerTwistIntertwiner_involution (d : Aˣ) (hd : g' = d * g * d⁻¹)
    (hc : Commute (σ.units d * d) g) (u : ARˣ) (hu : gR' = u * gR * u⁻¹)
    (huσ : ∀ a : AR, unitConjugationAlgEquiv (F := R) u (s a) =
      s (unitConjugationAlgEquiv (F := R) u a)) (x : R ⊗[k] B) :
    let m := σ.centralizerGramUnit γ d hc
    let e := σ.similitudeCentralizerTwistIntertwiner γ η R d hd u hu
    e (((τ).hermitianTwist m (σ.centralizerGramUnit_fixed γ d hc)).baseChange R x) =
      (τ).baseChange R (e x) := by
  let m := σ.centralizerGramUnit γ d hc
  let τm := (τ).hermitianTwist m (σ.centralizerGramUnit_fixed γ d hc)
  let c := Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R)
    (σ.similitudeCentralizerConj γ η d hd)
  let b := σ.similitudeCentralizerBaseChangeConj γ η R u hu
  have hc' (z : R ⊗[k] B) : c (τm.baseChange R z) = (τ').baseChange R (c z) := by
    induction z using TensorProduct.inductionOn with
    | tmul r y =>
      simp only [c, baseChange_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      exact congrArg (fun w : B' => r ⊗ₜ[k] w) (similitudeCentralizerConj_involution σ γ η d hd hc y)
    | add z w hz hw => simp only [_root_.map_add, hz, hw]
  change b.symm (c (τm.baseChange R x)) = (τ).baseChange R (b.symm (c x))
  rw [hc']
  exact equiv_symm_involution ((τ).baseChange R) ((τ').baseChange R) b
    (similitudeCentralizerBaseChangeConj_involution σ γ η R u hu huσ) (c x)

end ScalarExtension

end Langlands.Shimura.AlgebraInvolution
