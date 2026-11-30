import Langlands.Algebra.CentralSimple.LandherrQuadraticData
import Langlands.GroupScheme.Quaternionic.Involution
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Symmetric units of the form `x τ(x)` from hyperbolic idempotents -/

noncomputable section

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root Landherr
open scoped TensorProduct

universe u v w

section Abstract

variable {K : Type u} {A : Type v} [CommRing K] [Ring A] [Algebra K A]

/-- Let `σ` be an involution of `A`, `y` a `σ`-symmetric unit and `f` an idempotent commuting
with `y` with `σ f = 1 - f`. Then `y = x σ(x)` for the unit `x = y f + (1 - f)`. -/
theorem exists_eq_mul_involution_of_idempotent (σ : FirstKindInvolution K A) (y : Aˣ)
    (hσy : σ (y : A) = y) (f : A) (hf : f * f = f) (hσf : σ f = 1 - f)
    (hyf : (y : A) * f = f * y) :
    ∃ x : Aˣ, (y : A) = x * σ x := by
  set a : A := (y : A) with ha
  set b : A := ((y⁻¹ : Aˣ) : A) with hb
  set g : A := 1 - f with hg
  have hab : a * b = 1 := Units.mul_inv y
  have hba : b * a = 1 := Units.inv_mul y
  have hbf : b * f = f * b := by
    calc b * f = b * (f * (a * b)) := by rw [hab, mul_one]
      _ = b * ((a * f) * b) := by rw [hyf, mul_assoc]
      _ = (b * a) * f * b := by simp only [mul_assoc]
      _ = f * b := by rw [hba, one_mul]
  have hfg1 : f + g = 1 := by rw [hg, add_sub_cancel]
  have hfg : f * g = 0 := by rw [hg, mul_sub, mul_one, hf, sub_self]
  have hgf : g * f = 0 := by rw [hg, sub_mul, one_mul, hf, sub_self]
  have hgg : g * g = g := by rw [hg, sub_mul, one_mul, ← hg, hfg, sub_zero]
  have hag : a * g = g * a := by rw [hg, mul_sub, sub_mul, mul_one, one_mul, hyf]
  have hbg : b * g = g * b := by rw [hg, mul_sub, sub_mul, mul_one, one_mul, hbf]
  -- `(c f + g) (d f + g) = c d f + g` whenever `d` commutes with `f`.
  have key : ∀ c d : A, d * f = f * d → (c * f + g) * (d * f + g) = c * d * f + g := by
    intro c d hd
    have h1 : c * f * (d * f) = c * d * f := by
      calc c * f * (d * f) = c * (f * d) * f := by simp only [mul_assoc]
        _ = c * (d * f) * f := by rw [hd]
        _ = c * d * (f * f) := by simp only [mul_assoc]
        _ = c * d * f := by rw [hf]
    have h2 : c * f * g = 0 := by rw [mul_assoc, hfg, mul_zero]
    have h3 : g * (d * f) = 0 := by
      have hdg : d * g = g * d := by rw [hg, mul_sub, sub_mul, mul_one, one_mul, hd]
      rw [← mul_assoc, ← hdg, mul_assoc, hgf, mul_zero]
    rw [add_mul, mul_add, mul_add, h1, h2, h3, hgg, add_zero, zero_add]
  let x : Aˣ :=
    { val := a * f + g
      inv := b * f + g
      val_inv := by rw [key a b hbf, hab, one_mul, hfg1]
      inv_val := by rw [key b a hyf, hba, one_mul, hfg1] }
  refine ⟨x, ?_⟩
  have hσg : σ g = f := by rw [hg, FirstKindInvolution.map_sub, FirstKindInvolution.map_one, hσf,
    sub_sub_cancel]
  have hσx : σ (x : A) = g * a + f := by
    change σ (a * f + g) = _
    rw [FirstKindInvolution.map_add, FirstKindInvolution.map_mul, hσf, hσy, hσg]
  rw [hσx]
  change a = (a * f + g) * (g * a + f)
  have e1 : a * f * (g * a) = 0 := by rw [mul_assoc, ← mul_assoc f, hfg, zero_mul, mul_zero]
  have e2 : a * f * f = a * f := by rw [mul_assoc, hf]
  have e3 : g * (g * a) = a * g := by rw [← mul_assoc, hgg, hag]
  have e4 : g * f = 0 := hgf
  rw [add_mul, mul_add, mul_add, e1, e2, e3, e4, zero_add, add_zero, ← mul_add, hfg1, mul_one]

/-- Let `σ` be an involution of `A` and `y` a `σ`-symmetric unit, so that `a ↦ y σ(a) y⁻¹` is
again an involution. Suppose `f` is an idempotent with `σ f = 1 - f`, and its conjugate
`e = x f x⁻¹` satisfies `y σ(e) y⁻¹ = 1 - e`. Then `y = z σ(z)` for a unit `z`. -/
theorem exists_eq_mul_involution_of_conj_idempotent (σ : FirstKindInvolution K A) (y : Aˣ)
    (hσy : σ (y : A) = y) (f : A) (hf : f * f = f) (hσf : σ f = 1 - f) (x : Aˣ) (e : A)
    (hxe : (x : A) * f = e * x) (hye : (y : A) * σ e = (1 - e) * y) :
    ∃ z : Aˣ, (y : A) = z * σ z := by
  -- The unit `σ x` with inverse `σ x⁻¹`.
  let sx : Aˣ :=
    { val := σ (x : A)
      inv := σ ((x⁻¹ : Aˣ) : A)
      val_inv := by rw [← FirstKindInvolution.map_mul, Units.inv_mul, FirstKindInvolution.map_one]
      inv_val := by rw [← FirstKindInvolution.map_mul, Units.mul_inv, FirstKindInvolution.map_one] }
  have hsx : (sx : A) = σ (x : A) := rfl
  have hsxi : ((sx⁻¹ : Aˣ) : A) = σ ((x⁻¹ : Aˣ) : A) := rfl
  let y' : Aˣ := x⁻¹ * y * sx⁻¹
  have hy'σ : σ (y' : A) = y' := by
    change σ (((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A)) = ((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A)
    rw [hsxi, FirstKindInvolution.map_mul, FirstKindInvolution.map_mul,
      FirstKindInvolution.apply_apply, hσy, mul_assoc]
  -- `x⁻¹ e = f x⁻¹` and `σ e = σ(x)⁻¹ (1 - f) σ(x)`.
  have hxie : ((x⁻¹ : Aˣ) : A) * e = f * ((x⁻¹ : Aˣ) : A) := by
    calc ((x⁻¹ : Aˣ) : A) * e = ((x⁻¹ : Aˣ) : A) * (e * x) * ((x⁻¹ : Aˣ) : A) := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = ((x⁻¹ : Aˣ) : A) * ((x : A) * f) * ((x⁻¹ : Aˣ) : A) := by rw [hxe]
      _ = f * ((x⁻¹ : Aˣ) : A) := by simp only [← mul_assoc, Units.inv_mul, one_mul]
  have hσe : (sx : A) * σ e = (1 - f) * (sx : A) := by
    have h := congrArg σ hxe
    rw [FirstKindInvolution.map_mul, FirstKindInvolution.map_mul, hσf] at h
    rw [hsx]
    exact h.symm
  -- `y'` commutes with `1 - f`, hence with `f`.
  have hcomm : (y' : A) * (1 - f) = (1 - f) * y' := by
    change ((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A) * (1 - f) =
      (1 - f) * (((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A))
    have h1 : ((sx⁻¹ : Aˣ) : A) * (1 - f) = σ e * ((sx⁻¹ : Aˣ) : A) := by
      calc ((sx⁻¹ : Aˣ) : A) * (1 - f) =
            ((sx⁻¹ : Aˣ) : A) * ((1 - f) * (sx : A)) * ((sx⁻¹ : Aˣ) : A) := by
            simp only [mul_assoc, Units.mul_inv, mul_one]
        _ = ((sx⁻¹ : Aˣ) : A) * ((sx : A) * σ e) * ((sx⁻¹ : Aˣ) : A) := by rw [hσe]
        _ = σ e * ((sx⁻¹ : Aˣ) : A) := by simp only [← mul_assoc, Units.inv_mul, one_mul]
    have h2 : ((x⁻¹ : Aˣ) : A) * (1 - e) = (1 - f) * ((x⁻¹ : Aˣ) : A) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hxie]
    calc ((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A) * (1 - f)
        = ((x⁻¹ : Aˣ) : A) * ((y : A) * σ e) * ((sx⁻¹ : Aˣ) : A) := by
          rw [mul_assoc _ _ (1 - f), h1]; simp only [mul_assoc]
      _ = ((x⁻¹ : Aˣ) : A) * (1 - e) * y * ((sx⁻¹ : Aˣ) : A) := by
          rw [hye]; simp only [mul_assoc]
      _ = (1 - f) * (((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A)) := by
          rw [h2]; simp only [mul_assoc]
  have hfy' : (y' : A) * f = f * y' := by
    have h := hcomm
    rw [mul_sub, sub_mul, mul_one, one_mul] at h
    exact sub_right_injective h
  obtain ⟨w, hw⟩ := exists_eq_mul_involution_of_idempotent σ y' hy'σ f hf hσf hfy'
  refine ⟨x * w, ?_⟩
  have hy : (y : A) = x * y' * sx := by
    change (y : A) = x * (((x⁻¹ : Aˣ) : A) * y * ((sx⁻¹ : Aˣ) : A)) * sx
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [hy, hw, Units.val_mul, FirstKindInvolution.map_mul, hsx]
  simp only [mul_assoc]

end Abstract

section IdempotentConjugacy

open Module LinearMap

variable {L : Type u} [Field L] {V : Type v} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

/-- Two idempotent endomorphisms with ranges and kernels of equal dimensions are conjugate. -/
theorem exists_conj_of_finrank_eq {p q : Module.End L V} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h1 : finrank L (range p) = finrank L (range q))
    (h2 : finrank L (ker p) = finrank L (ker q)) :
    ∃ g : (Module.End L V)ˣ, (g : Module.End L V) * p = q * g := by
  let φ := Submodule.prodEquivOfIsCompl _ _ hp.isCompl
  let ψ := Submodule.prodEquivOfIsCompl _ _ hq.isCompl
  let α := LinearEquiv.ofFinrankEq _ _ h1
  let β := LinearEquiv.ofFinrankEq _ _ h2
  let G : V ≃ₗ[L] V := φ.symm ≪≫ₗ (α.prodCongr β) ≪≫ₗ ψ
  refine ⟨⟨G, G.symm, ?_, ?_⟩, ?_⟩
  · ext v; simp
  · ext v; simp
  · ext v
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl, -⟩ := (range p).existsUnique_add_of_isCompl hp.isCompl v
    have hpa : p a = a := hp.mem_range_iff.mp ha
    have hpb : p b = 0 := hb
    have hφa : φ.symm a = (⟨a, ha⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hp.isCompl (⟨a, ha⟩ : range p)
    have hφb : φ.symm b = (0, ⟨b, hb⟩) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right _ _ hp.isCompl (⟨b, hb⟩ : ker p)
    have hGa : G a = α ⟨a, ha⟩ := by
      simp only [G, ψ, LinearEquiv.trans_apply, hφa, LinearEquiv.prodCongr_apply, map_zero,
        Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    have hGb : G b = β ⟨b, hb⟩ := by
      simp only [G, ψ, LinearEquiv.trans_apply, hφb, LinearEquiv.prodCongr_apply, map_zero,
        Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
    have hqa : q (α ⟨a, ha⟩) = α ⟨a, ha⟩ := hq.mem_range_iff.mp (α ⟨a, ha⟩).2
    have hqb : q (β ⟨b, hb⟩) = 0 := (β ⟨b, hb⟩).2
    change G (p (a + b)) = q (G (a + b))
    rw [map_add p, hpa, hpb, add_zero, map_add G, hGa, hGb, map_add q, hqa, hqb, add_zero]

omit [FiniteDimensional L V] in
/-- Conjugation by a unit preserves the dimension of the range. -/
theorem finrank_range_eq_of_conj {p p' : Module.End L V} (a : (Module.End L V)ˣ)
    (h : (a : Module.End L V) * p = p' * a) : finrank L (range p') = finrank L (range p) := by
  have hsurj : range (a : Module.End L V) = ⊤ := by
    rw [range_eq_top]
    intro v
    refine ⟨((a⁻¹ : (Module.End L V)ˣ) : Module.End L V) v, ?_⟩
    change ((a : Module.End L V) * ((a⁻¹ : (Module.End L V)ˣ) : Module.End L V)) v = v
    rw [Units.mul_inv, Module.End.one_apply]
  have hinj : Function.Injective (a : Module.End L V) := by
    intro v w hvw
    have h' := congrArg ((a⁻¹ : (Module.End L V)ˣ) : Module.End L V) hvw
    change ((((a⁻¹ : (Module.End L V)ˣ) : Module.End L V) * (a : Module.End L V)) v) =
      ((((a⁻¹ : (Module.End L V)ˣ) : Module.End L V) * (a : Module.End L V)) w) at h'
    rwa [Units.inv_mul, Module.End.one_apply, Module.End.one_apply] at h'
  have hr : range p' = (range p).map (a : Module.End L V) := by
    rw [← range_comp, ← Module.End.mul_eq_comp, h, Module.End.mul_eq_comp,
      range_comp_of_range_eq_top _ hsurj]
  rw [hr]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (range p))).symm

omit [FiniteDimensional L V] in
/-- An idempotent conjugate to its complement has range and kernel of equal dimensions. -/
theorem finrank_range_eq_finrank_ker {p : Module.End L V} (hp : IsIdempotentElem p)
    (a : (Module.End L V)ˣ) (ha : (a : Module.End L V) * p = (1 - p) * a) :
    finrank L (range p) = finrank L (ker p) := by
  rw [hp.ker_eq_range_one_sub]
  exact (finrank_range_eq_of_conj a ha).symm

/-- In a ring isomorphic to the endomorphisms of a finite-dimensional vector space, two
idempotents each conjugate to their complement are conjugate to each other. -/
theorem exists_conj_of_conj_one_sub {A : Type w} [Ring A] (Φ : A ≃+* Module.End L V)
    {p q : A} (hp : p * p = p) (hq : q * q = q) (a b : Aˣ) (ha : (a : A) * p = (1 - p) * a)
    (hb : (b : A) * q = (1 - q) * b) :
    ∃ g : Aˣ, (g : A) * p = q * g := by
  have hp' : IsIdempotentElem (Φ p) := by
    change Φ p * Φ p = Φ p
    rw [← map_mul, hp]
  have hq' : IsIdempotentElem (Φ q) := by
    change Φ q * Φ q = Φ q
    rw [← map_mul, hq]
  have ha' : ((Units.map Φ.toMonoidHom a : (Module.End L V)ˣ) : Module.End L V) * Φ p =
      (1 - Φ p) * (Units.map Φ.toMonoidHom a : (Module.End L V)ˣ) := by
    change Φ a * Φ p = (1 - Φ p) * Φ a
    rw [← map_mul, ha, map_mul, map_sub, map_one]
  have hb' : ((Units.map Φ.toMonoidHom b : (Module.End L V)ˣ) : Module.End L V) * Φ q =
      (1 - Φ q) * (Units.map Φ.toMonoidHom b : (Module.End L V)ˣ) := by
    change Φ b * Φ q = (1 - Φ q) * Φ b
    rw [← map_mul, hb, map_mul, map_sub, map_one]
  have hp1 := finrank_range_eq_finrank_ker hp' _ ha'
  have hq1 := finrank_range_eq_finrank_ker hq' _ hb'
  have hp2 := finrank_range_add_finrank_ker (Φ p)
  have hq2 := finrank_range_add_finrank_ker (Φ q)
  obtain ⟨g, hg⟩ := exists_conj_of_finrank_eq hp' hq' (by omega) (by omega)
  refine ⟨Units.map Φ.symm.toMonoidHom g, ?_⟩
  apply Φ.injective
  change Φ (Φ.symm g * p) = Φ (q * Φ.symm g)
  rw [map_mul, map_mul, RingEquiv.apply_symm_apply, hg]

end IdempotentConjugacy

section Split

variable (F : Type u) (E : Type u) {B : Type v} [Field F] [CharZero F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]

omit [CharZero F] in
/-- Over a commutative `F`-algebra `k`, the involution `id ⊗ τ` of `k ⊗[F] B` acts on the
image of `k ⊗[F] E` through `id ⊗ conjugation`. -/
theorem baseChange_map_toAlgHom (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (k : Type w) [CommRing k] [Algebra F k] (r : k ⊗[F] E) :
    τ.baseChange k (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom F E B) r) =
      Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom F E B)
        (tensorConjugation F E k r) := by
  induction r using TensorProduct.inductionOn with
  | add r r' hr hr' => rw [map_add, FirstKindInvolution.map_add, hr, hr', map_add, map_add]
  | tmul a e =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      tensorConjugation_tmul, FirstKindInvolution.baseChange_tmul, hτ]

omit [CharZero F] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- The image of `k ⊗[F] E` in `k ⊗[F] B` commutes with `1 ⊗ b`. -/
theorem map_toAlgHom_mul_comm (k : Type w) [CommRing k] [Algebra F k] (r : k ⊗[F] E) (b : B) :
    Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom F E B) r *
        ((1 : k) ⊗ₜ[F] b) =
      ((1 : k) ⊗ₜ[F] b) *
        Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom F E B) r := by
  induction r using TensorProduct.inductionOn with
  | add r r' hr hr' => rw [map_add, add_mul, mul_add, hr, hr']
  | tmul a e =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes]

/-- **Split places.** If the discriminant `d = r²` of `E/F` is a square in a field `k`, then
every `τ`-symmetric unit `y` of `B` has the form `1 ⊗ y = x τ_k(x)` with `x` a unit of
`k ⊗[F] B`: the idempotent `(1 + s⁻¹ r)/2`, where `s² = d`, is central and exchanged with
its complement by `τ_k`. -/
theorem exists_eq_mul_baseChange_of_isSquare (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (k : Type w) [Field k] [Algebra F k] (hk : IsSquare (algebraMap F k (skewSq F E)))
    (y : Bˣ) (hy : τ (y : B) = y) :
    ∃ x : (k ⊗[F] B)ˣ, (1 : k) ⊗ₜ[F] (y : B) = x * τ.baseChange k x := by
  obtain ⟨s, hs⟩ := hk
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_eq_zero_iff _ (algebraMap F k).injective] at hs
    have h := algebraMap_skewSq F E
    rw [hs, map_zero] at h
    exact skewRoot_ne_zero F E (mul_self_eq_zero.mp h.symm)
  let A := algebraMap k (k ⊗[F] E)
  let ω : k ⊗[F] E := 1 ⊗ₜ skewRoot F E
  have hω : ω * ω = A s * A s := by
    rw [← map_mul, ← hs]
    change (1 : k) ⊗ₜ[F] skewRoot F E * (1 ⊗ₜ skewRoot F E) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← algebraMap_skewSq,
      ← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
    rfl
  have hsS : A s⁻¹ * A s = 1 := by rw [← map_mul, inv_mul_cancel₀ hs0, map_one]
  have h2 : A 2⁻¹ * 2 = 1 := by
    rw [show (2 : k ⊗[F] E) = A 2 by rw [map_ofNat], ← map_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
  let ε : k ⊗[F] E := A 2⁻¹ * (1 + A s⁻¹ * ω)
  have hε : ε * ε = ε := by
    change A 2⁻¹ * (1 + A s⁻¹ * ω) * (A 2⁻¹ * (1 + A s⁻¹ * ω)) = A 2⁻¹ * (1 + A s⁻¹ * ω)
    linear_combination (A 2⁻¹ ^ 2 * A s⁻¹ ^ 2) * hω + A 2⁻¹ ^ 2 * (A s⁻¹ * A s + 1) * hsS +
      (1 + A s⁻¹ * ω) * A 2⁻¹ * h2
  have hcω : tensorConjugation F E k ω = -ω := by
    change tensorConjugation F E k (1 ⊗ₜ skewRoot F E) = -(1 ⊗ₜ skewRoot F E)
    rw [tensorConjugation_tmul, conjugation_skewRoot, TensorProduct.tmul_neg]
  have hcε : tensorConjugation F E k ε = 1 - ε := by
    change tensorConjugation F E k (A 2⁻¹ * (1 + A s⁻¹ * ω)) = 1 - A 2⁻¹ * (1 + A s⁻¹ * ω)
    rw [map_mul, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, map_one, hcω]
    linear_combination h2
  let φ := Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom F E B)
  let y' : (k ⊗[F] B)ˣ :=
    Units.map (Algebra.TensorProduct.includeRight : B →ₐ[F] k ⊗[F] B).toMonoidHom y
  have hy' : (y' : k ⊗[F] B) = (1 : k) ⊗ₜ[F] (y : B) := rfl
  obtain ⟨x, hx⟩ := exists_eq_mul_involution_of_idempotent (τ.baseChange k) y'
    (by rw [hy', FirstKindInvolution.baseChange_tmul, hy]) (φ ε)
    (by rw [← map_mul, hε])
    (by rw [baseChange_map_toAlgHom F E τ hτ k, hcε, map_sub, map_one])
    (by rw [hy']; exact (map_toAlgHom_mul_comm F E k ε (y : B)).symm)
  exact ⟨x, by rw [← hy', hx]⟩

end Split

section Infinite

open NumberField

/-- At an infinite place of a totally complex number field, every element of the field is a
square in the completion, which is isomorphic to `ℂ`. -/
theorem isSquare_algebraMap_infinitePlace_completion {F : Type u} [Field F] [NumberField F]
    [IsTotallyComplex F] (w : InfinitePlace F) (a : F) :
    IsSquare (algebraMap F w.Completion a) := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e (algebraMap F w.Completion a)) two_pos
  refine ⟨e.symm z, e.injective ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply, ← hz, sq]

/-- **Infinite places.** Over a totally complex number field `F`, every `τ`-symmetric unit `y`
of `B` has the form `1 ⊗ y = x τ(x)` over the completion at each infinite place. -/
theorem exists_eq_mul_baseChange_infinitePlace (F E : Type u) {B : Type v} [Field F]
    [NumberField F] [IsTotallyComplex F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B] (τ : FirstKindInvolution F B)
    (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
    (w : InfinitePlace F) (y : Bˣ) (hy : τ (y : B) = y) :
    ∃ x : (w.Completion ⊗[F] B)ˣ,
      (1 : w.Completion) ⊗ₜ[F] (y : B) = x * τ.baseChange w.Completion x :=
  exists_eq_mul_baseChange_of_isSquare F E τ hτ w.Completion
    (isSquare_algebraMap_infinitePlace_completion w _) y hy

end Infinite

end Langlands.CentralSimple
