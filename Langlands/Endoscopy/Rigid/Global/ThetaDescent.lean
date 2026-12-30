import Langlands.Endoscopy.Rigid.Global.ThetaResolution
import Langlands.Endoscopy.Rigid.LevelVanishing

/-! # Descent of a cochain through the permutation kernel -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta.Presentation

open Galois GaloisCohomology Multiplicative Filter _root_.Topology
open scoped Classical

universe u v

variable {F : Type u} [Field F] [NumberField F] {i : Index F}
  {A : Type v} [CommGroup A] {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]
  (R : Presentation i.level.Quot (AlgebraicClosure F) A i.level.order.val X)

local notation "Q" => i.level.Quot
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Extend prescribed kernel values to a functional on the entire lattice. -/
def extendValues (l : Q → Col A → Kˣ) : Multiplicative X →* Kˣ where
  toFun x := ∏ q : Q, ∏ j : Col A,
    (exists_pow_eq_of_isSepClosed i.level.order (l q j)).choose ^ R.coord x.toAdd q j
  map_one' := by simp
  map_mul' x y := by simp [zpow_add, Finset.prod_mul_distrib]

theorem extendValues_β (l : Q → Col A → Kˣ) (q : Q) (j : Col A) :
    R.extendValues l (ofAdd (R.β q j)) = l q j := by
  simpa [extendValues, R.entry] using
    (exists_pow_eq_of_isSepClosed i.level.order (l q j)).choose_spec

/-- Multiply by the coboundary of an extension to cancel a crossed homomorphism
on the permutation kernel. -/
def adjust (C : Q → Multiplicative X →* Kˣ) (u : Multiplicative X →* Kˣ)
    (σ : Γ) : Multiplicative X →* Kˣ where
  toFun x := C (i.quotient σ) x * (σ • u (ofAdd ((i.quotient σ)⁻¹ • x.toAdd))) / u x
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, toAdd_mul, smul_add, ofAdd_add, smul_mul', div_mul_div_comm]
    rw [mul_mul_mul_comm]

omit [NumberField F] in
theorem adjust_apply (C : Q → Multiplicative X →* Kˣ) (u : Multiplicative X →* Kˣ)
    (σ : Γ) (x : X) :
    adjust (i := i) C u σ (ofAdd x) = C (i.quotient σ) (ofAdd x) *
      (σ • u (ofAdd ((i.quotient σ)⁻¹ • x))) / u (ofAdd x) := rfl

private theorem adjust_trivial (a b : Γ × Γ → A) (C : Q → Multiplicative X →* Kˣ)
    (h : ∀ (σ τ : Γ) (x : X), R.char (ofAdd x) (a (σ, τ)) * C (i.quotient (σ * τ)) (ofAdd x) =
      C (i.quotient σ) (ofAdd x) * (σ • C (i.quotient τ) (ofAdd ((i.quotient σ)⁻¹ • x))) *
        R.char (ofAdd x) (b (σ, τ))) (σ : Γ) (q : Q) (j : Col A) :
    adjust (i := i) C (R.extendValues (fun r k => C r (ofAdd (R.β r k)))) σ
      (ofAdd (R.β q j)) = 1 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Γ, i.quotient τ = (i.quotient σ)⁻¹ * q :=
    QuotientGroup.mk_surjective _
  have e := h σ τ (R.β q j)
  rw [R.char_β, MonoidHom.one_apply, MonoidHom.one_apply, one_mul, mul_one,
    map_mul, hτ, mul_inv_cancel_left, R.smul_β] at e
  rw [adjust_apply, R.smul_β, R.extendValues_β, R.extendValues_β, div_eq_one]
  exact e.symm

private theorem cancel_adjust {G : Type*} [CommGroup G] (a b c d e f : G) :
    a * b * c * d / e = a * f / e * (b * d / f) * c := by
  rw [div_mul_div_comm, mul_comm a f, mul_assoc f, mul_comm e f, mul_div_mul_left_eq_div,
    div_mul_eq_mul_div]
  ac_rfl

omit [NumberField F] in
private theorem adjust_eq (a b : Γ × Γ → A) (C : Q → Multiplicative X →* Kˣ)
    (h : ∀ (σ τ : Γ) (x : X), R.char (ofAdd x) (a (σ, τ)) * C (i.quotient (σ * τ)) (ofAdd x) =
      C (i.quotient σ) (ofAdd x) * (σ • C (i.quotient τ) (ofAdd ((i.quotient σ)⁻¹ • x))) *
        R.char (ofAdd x) (b (σ, τ))) (u : Multiplicative X →* Kˣ) (σ τ : Γ) (x : X) :
    R.char (ofAdd x) (a (σ, τ)) * adjust (i := i) C u (σ * τ) (ofAdd x) =
      adjust (i := i) C u σ (ofAdd x) *
        (σ • adjust (i := i) C u τ (ofAdd ((i.quotient σ)⁻¹ • x))) *
        R.char (ofAdd x) (b (σ, τ)) := by
  rw [adjust_apply, adjust_apply, adjust_apply, ← mul_div_assoc, ← mul_assoc, h,
    map_mul i.quotient, mul_inv_rev, mul_smul, mul_smul, smul_div', smul_mul']
  exact cancel_adjust _ _ _ _ _ _

variable [Finite A]

private theorem descended_lc (C : Q → Multiplicative X →* Kˣ) (u : Multiplicative X →* Kˣ)
    (g : Γ → A) (hg : ∀ (σ : Γ) x, R.char (ofAdd x) (g σ) = adjust (i := i) C u σ (ofAdd x)) :
    IsLocallyConstant g := by
  have : Finite (A →* Kˣ) := Finite.of_injective _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A K).some.injective
  have hu (z : Kˣ) : IsLocallyConstant fun σ : Γ => σ • z :=
    (isLocallyConstant_apply (unitsModule F K) (Additive.ofMul z)).comp Additive.toMul
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have e : ∀ᶠ τ in 𝓝 σ, ∀ χ : A →* Kˣ, χ (g τ) = χ (g σ) := by
    apply eventually_all.mpr
    intro χ
    obtain ⟨x, rfl⟩ := R.onto χ
    change ∀ᶠ τ in 𝓝 σ, R.char (ofAdd x.toAdd) (g τ) = R.char (ofAdd x.toAdd) (g σ)
    filter_upwards [i.locallyConstant_quotient.eventually_eq σ,
      (hu (u (ofAdd ((i.quotient σ)⁻¹ • x.toAdd)))).eventually_eq σ] with τ hπ he
    rw [hg, hg, adjust_apply, adjust_apply, hπ, he]
  exact e.mono fun τ hτ => (CommGroup.forall_apply_eq_apply_iff A (M := K)).mp hτ

/-- A comparison cochain on the lattice factoring through the finite quotient
descends after modification to a locally constant cochain with finite values. -/
theorem descend_cochain [MulDistribMulAction Gal(AlgebraicClosure F/F) A]
    (hc : ∀ (σ : Γ) (x : X) (a : A),
      R.char (ofAdd (i.quotient σ • x)) (σ • a) = σ • R.char (ofAdd x) a)
    (a b : Γ × Γ → A) (C : Q → Multiplicative X →* Kˣ)
    (h : ∀ (σ τ : Γ) (x : X), R.char (ofAdd x) (a (σ, τ)) * C (i.quotient (σ * τ)) (ofAdd x) =
      C (i.quotient σ) (ofAdd x) * (σ • C (i.quotient τ) (ofAdd ((i.quotient σ)⁻¹ • x))) *
        R.char (ofAdd x) (b (σ, τ))) :
    ∃ g : Γ → A, IsLocallyConstant g ∧ ∀ σ τ,
      a (σ, τ) * g (σ * τ) = g σ * (σ • g τ) * b (σ, τ) := by
  let u := R.extendValues (fun q j => C q (ofAdd (R.β q j)))
  choose g hg using fun σ : Γ => R.descends (adjust (i := i) C u σ) (R.adjust_trivial a b C h σ)
  refine ⟨g, R.descended_lc C u g hg, fun σ τ => R.separates fun x => ?_⟩
  have eq : R.char (ofAdd x) (σ • g τ) = σ • R.char (ofAdd ((i.quotient σ)⁻¹ • x)) (g τ) := by
    rw [← hc, smul_inv_smul]
  rw [map_mul, map_mul, map_mul, eq, hg, hg, hg]
  exact R.adjust_eq a b C h u σ τ x

end Langlands.Endoscopy.Rigid.Global.Theta.Presentation
