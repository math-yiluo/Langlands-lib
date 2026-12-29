import Langlands.Endoscopy.Rigid.Global.AdelicLevelDetection
import Langlands.Endoscopy.Rigid.Global.PermutationAdelicHilbert90
import Langlands.Endoscopy.Rigid.Global.PlaceRatios
import Langlands.Endoscopy.Rigid.LevelCoboundary
import Langlands.Cohomology.Profinite.OpenNormal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Transport of a local trivialization around a finite Galois quotient -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.AdelicLevel.Detection

open Galois Resolution

set_option maxHeartbeats 700000

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F
local notation "Q" => j.level.Quot

/-- Equality on the given basis detects equality of points. -/
theorem basis_ext {B I K : Type*} [AddCommGroup B] [CommRing K]
    (e : Module.Basis I ℤ B) {p q : Points B K}
    (h : ∀ a, p.eval (e a) = q.eval (e a)) : p = q := by
  let lin (t : Points B K) :=
    (MonoidHom.toAdditiveRight (show Multiplicative B →* Kˣ from t)).toIntLinearMap
  have he : lin p = lin q := e.ext fun a => congrArg Additive.ofMul (h a)
  exact Points.ext fun x => congrArg Additive.toMul (LinearMap.congr_fun he x)

theorem basis_exists {B I K : Type*} [AddCommGroup B] [CommRing K]
    (e : Module.Basis I ℤ B) (a : I → Kˣ) : ∃ p : Points B K, ∀ s, p.eval (e s) = a s := by
  let f := e.constr ℤ (fun s => Additive.ofMul (a s))
  refine ⟨AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom, fun s => ?_⟩
  exact congrArg Additive.toMul (e.constr_basis ℤ (fun s => Additive.ofMul (a s)) s)

/-- The kernel fixes the lattices. Both cochains including all their translates
are read on the quotient. -/
structure Factors (c : Cocycle ι i) (j : Index F) : Prop where
  sub : j.level.subgroup ≤ i.level.subgroup
  first : ∀ {x y g k h l : Γ}, j.quotient x = j.quotient y → j.quotient g = j.quotient k →
    j.quotient h = j.quotient l → x • c.a (g, h) = y • c.a (k, l)
  second : ∀ {x y g k : Γ}, j.quotient x = j.quotient y → j.quotient g = j.quotient k →
    x • c.b g = y • c.b k

theorem exists_factors (c : Cocycle ι i) : ∃ j, Factors c j := by
  let f (z : Fin 3 → Γ) := (z 0 • c.a (z 1, z 2), z 0 • c.b (z 1))
  have hf : Continuous f :=
    ((continuous_apply 0).smul (c.continuous_a.comp
      ((continuous_apply 1).prodMk (continuous_apply 2)))).prodMk
        ((continuous_apply 0).smul (c.continuous_b.comp (continuous_apply 1)))
  obtain ⟨N, hN⟩ := ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant
    ((IsLocallyConstant.iff_continuous f).mpr hf)
  let k : Index F := ⟨⟨N ⊓ i.level.subgroup, 1⟩, ∅⟩
  have he {x y : Γ} (h : k.quotient x = k.quotient y) : x⁻¹ * y ∈ N :=
    (show x⁻¹ * y ∈ k.level.subgroup from QuotientGroup.eq.mp h).1
  have hx {x y g k' h l : Γ} (e : k.quotient x = k.quotient y)
      (e' : k.quotient g = k.quotient k') (e'' : k.quotient h = k.quotient l) :
      f ![x, g, h] = f ![y, k', l] := by
    apply hN
    intro a
    fin_cases a
    · exact he e
    · exact he e'
    · exact he e''
  refine ⟨k, ⟨fun _ h => h.2, ?_, ?_⟩⟩
  · intro x y g k' h l e e' e''
    exact congrArg Prod.fst (hx e e' e'')
  · intro x y g k' e e'
    exact congrArg Prod.snd (hx e e' e')

variable (v : Place F)
local notation "D" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "L" => AlgebraicClosure (Completion v)
local notation "d" => decomp ι v
local notation "T" => TPoints ι i L
local notation "U" => UPoints ι i L

/-- Restriction to the kernel of the finite local quotient makes the lattice
action trivial, so Hilbert 90 applies separately to every basis vector. -/
private theorem kernel_fixed (hj : j.level.subgroup ≤ i.level.subgroup)
    (z : D → T) (hc : Continuous z)
    (hz : ∀ σ : D, d σ ∈ j.level.subgroup → ∀ τ, d τ ∈ j.level.subgroup → z (σ * τ) = z σ * σ • z τ) :
    ∃ b : T, ∀ σ : D, d σ ∈ j.level.subgroup → z σ * σ • b = b := by
  let H := (j.atPlace ι v).subgroup.toOpenSubgroup
  let e := Module.Free.chooseBasis ℤ (Y ι i)
  have ha (σ : D) (hσ : d σ ∈ j.level.subgroup) (p : T) (a : Y ι i) :
      (σ • p).eval a = σ • p.eval a := by
    change σ • p.eval (actY ι i (d σ)⁻¹ a) = _
    rw [actY_of_mem ι i (i.level.subgroup.inv_mem (hj hσ)), Module.End.one_apply]
  have aux (a : Y ι i) : ∃ x : Lˣ, ∀ σ : D, d σ ∈ j.level.subgroup →
      (z σ).eval a * (σ • x) = x := by
    obtain ⟨x, hx⟩ := exists_eq_of_crossedHom_openSubgroup H
      (fun σ => (z σ.val).eval a)
      ((((IsLocallyConstant.iff_continuous z).mpr hc).comp (fun p : T => p.eval a)).comp_continuous
        continuous_subtype_val) (by
          intro σ τ
          change (z (σ.val * τ.val)).eval a = _
          rw [hz σ.val σ.property τ.val τ.property, Points.mul_eval, ha σ.val σ.property]
          rfl)
    refine ⟨x⁻¹, fun σ hσ => ?_⟩
    have h : (z σ).eval a = (σ • x) * x⁻¹ := hx ⟨σ, hσ⟩
    rw [h, smul_inv', mul_comm (σ • x), mul_assoc, mul_inv_cancel, mul_one]
  choose x hx using fun a => aux (e a)
  obtain ⟨b, hb⟩ := basis_exists e x
  refine ⟨b, fun σ hσ => basis_ext e fun a => ?_⟩
  rw [Points.mul_eval, ha σ hσ, hb, hx a σ hσ]

section Local

variable (c : Cocycle ι i) (hj : Factors c j)

/-- Read the first cochain at the chosen lift, retaining global arguments. -/
def a (x g : Γ) : T := Points.specialize ι v (c.a (x, g))

/-- Read the second cochain at the chosen lift. -/
def b (x : Γ) : U := Points.specialize ι v (c.b x)

theorem closed (x g h : Γ) : a v c (x * g) h * a v c x g =
    Points.specialize ι v (x • c.a (g,h)) * a v c x (g * h) := by
  simpa only [a, map_mul] using congrArg (Points.specialize ι v) (c.closed x g h)

theorem compatible (x g : Γ) : isogeny ι i L (a v c x g) * b v c (x * g) =
    b v c x * Points.specialize ι v (x • c.b g) := by
  have h := congrArg (Points.specialize ι v) (c.compatible x g)
  rw [map_mul, map_mul] at h
  exact h

include hj in
theorem a_eq {x y g h : Γ} (ex : j.quotient x = j.quotient y) (eg : j.quotient g = j.quotient h) :
    a v c x g = a v c y h := by
  have e := hj.first (x := 1) rfl ex eg
  rw [one_smul, one_smul] at e
  exact congrArg (Points.specialize ι v) e

include hj in
theorem b_eq {x y : Γ} (ex : j.quotient x = j.quotient y) : b v c x = b v c y := by
  have e := hj.second (x := 1) rfl ex
  rw [one_smul, one_smul] at e
  exact congrArg (Points.specialize ι v) e

theorem closed_local (σ : D) (x g : Γ) : a v c (d σ * x) g * a v c (d σ) x =
    (σ • a v c x g) * a v c (d σ) (x * g) := by
  rw [closed, specialize_T_smul]
  rfl

theorem compatible_local (σ : D) (x : Γ) : isogeny ι i L (a v c (d σ) x) * b v c (d σ * x) =
    b v c (d σ) * (σ • b v c x) := by
  rw [compatible, specialize_U_smul]
  rfl

private theorem transport_law {G : Type*} [CommGroup G] {m n p r s t u : G}
    (h : m * r = p * s) (k : p * n = t * u) : n / s = t / m * (u / r) := by
  rw [div_mul_div_comm, ← k, h, div_eq_div_iff_mul_eq_mul]
  ac_rfl

variable (t : Gal(AlgebraicClosure (Completion v)/Completion v) →
    TPoints ι i (AlgebraicClosure (Completion v))) (ht : Continuous t)
    (ht₁ : ∀ σ τ, a v c (decomp ι v σ) (decomp ι v τ) * t (σ * τ) = t σ * σ • t τ)

include hj ht ht₁ in
private theorem transport : ∃ f : Γ → T,
    (∀ x y, j.quotient x = j.quotient y → f x = f y) ∧
    ∀ (σ : D) x, f (d σ * x) = t σ / a v c (d σ) x * (σ • f x) := by
  let δ := j.quotient.comp (decomp ι v).toMonoidHom
  let : MulAction D Q := MulAction.compHom Q δ
  let z (σ : D) (x : Γ) := t σ / a v c (d σ) x
  have hz (σ τ : D) (x : Γ) : z (σ * τ) x = z σ (d τ * x) * σ • z τ x := by
    unfold z
    rw [map_mul, smul_div']
    have e := closed_local v c σ (d τ) x
    apply transport_law _ (ht₁ σ τ)
    rw [mul_comm, ← e, mul_comm]
  have eqz (σ : D) {x y} (e : j.quotient x = j.quotient y) : z σ x = z σ y := by
    unfold z
    rw [a_eq v c hj (x := d σ) rfl e]
  obtain ⟨s, hs⟩ := (show Function.Surjective j.quotient from QuotientGroup.mk_surjective).hasRightInverse
  have ez (σ τ : D) (q : Q) : z (σ * τ) (s q) = z σ (s (τ • q)) * σ • z τ (s q) := by
    rw [hz, eqz σ (x := d τ * s q) (y := s (τ • q)) (by rw [map_mul, hs q, hs (τ • q)]; rfl)]
  let B (σ : D) (q : Q) (p : T) := z σ (s q) * σ • p
  have hm (σ τ : D) (q : Q) (p : T) : B (σ * τ) q p = B σ (τ • q) (B τ q p) := by
    unfold B
    rw [ez, mul_smul, smul_mul', mul_assoc]
  have hfix (q : Q) : ∃ p : T, ∀ σ : D, σ • q = q → B σ q p = p := by
    have hc : Continuous (fun σ : D => z σ (s q)) :=
      ht.div' (g := fun σ => a v c (d σ) (s q))
        ((continuous_of_discreteTopology (f := Points.specialize ι v)).comp
          (c.continuous_a.comp ((decomp ι v).continuous.prodMk continuous_const)))
    have hkernel (σ : D) (_ : d σ ∈ j.level.subgroup) (τ : D) (hτ : d τ ∈ j.level.subgroup) :
        z (σ * τ) (s q) = z σ (s q) * σ • z τ (s q) := by
      have hτ' : j.quotient (d τ) = 1 := (QuotientGroup.eq_one_iff _).mpr hτ
      rw [hz, eqz σ (x := d τ * s q) (y := s q) (by rw [map_mul, hτ', one_mul])]
    obtain ⟨p, hp⟩ := kernel_fixed v hj.sub (fun σ => z σ (s q)) hc hkernel
    refine ⟨p, fun σ hσ => hp σ ?_⟩
    exact (QuotientGroup.eq_one_iff _).mp (mul_right_cancel (b := q)
      (show j.quotient (d σ) * q = 1 * q from hσ.trans (one_mul q).symm))
  obtain ⟨p, hp⟩ := LevelFirst.exists_orbit_section B hm hfix
  refine ⟨fun x => p (j.quotient x), fun x y e => congrArg p e, fun σ x => ?_⟩
  dsimp only
  rw [map_mul]
  exact (hp σ (j.quotient x)).symm.trans (congrArg (fun u => u * σ • p (j.quotient x))
    (eqz σ (hs _)))

/-- The two families of conjugate coordinates before adjustment for integrality. -/
structure Coordinates (c : Cocycle ι i) (j : Index F) where
  first : Γ → Γ → T
  second : Γ → U
  first_eq : ∀ {g h x y}, j.quotient g = j.quotient h → j.quotient x = j.quotient y →
    first g x = first h y
  second_eq : ∀ {x y}, j.quotient x = j.quotient y → second x = second y
  first_equiv : ∀ g (σ : D) x, σ • first g x = first g (d σ * x)
  second_equiv : ∀ (σ : D) x, σ • second x = second (d σ * x)
  boundary : ∀ x g h, Points.specialize ι v (x • c.a (g,h)) * first (g*h) x =
    first g x * first h (x*g)
  comparison : ∀ x g, Points.specialize ι v (x • c.b g) * second (x*g) =
    isogeny ι i L (first g x) * second x

private theorem first_equiv_aux {G : Type*} [CommGroup G] {p q r s : G}
    (h : p * q = r * s) (t x y : G) :
    r * y / x = p * (t / s * y) / (t / q * x) := by
  rw [show r = p * q / s from (eq_div_iff_mul_eq'.mpr h.symm)]
  apply Additive.ofMul.injective
  simp only [div_eq_mul_inv, ofMul_mul, ofMul_inv]
  abel

private theorem second_equiv_aux {G : Type*} [CommGroup G] {p q r s t u w : G}
    (h : p * q = r * s) (k : r * w = t * u) (x : G) :
    x * w / s = t / p * x * u / q := by
  rw [show t = r * w / u from eq_div_iff_mul_eq'.mpr k.symm,
    show r = p * q / s from eq_div_iff_mul_eq'.mpr h.symm]
  apply Additive.ofMul.injective
  simp only [div_eq_mul_inv, ofMul_mul, ofMul_inv]
  abel

private theorem boundary_aux {G : Type*} [CommGroup G] {p q r s : G}
    (h : p * q = r * s) (x y z : G) : r * (s * z / x) = q * y / x * (p * z / y) := by
  rw [show r = p * q / s from eq_div_iff_mul_eq'.mpr h.symm]
  apply Additive.ofMul.injective
  simp only [div_eq_mul_inv, ofMul_mul, ofMul_inv]
  abel

private theorem comparison_aux {G : Type*} [CommGroup G] {p q r s : G}
    (h : p * q = r * s) (x y u : G) : s * (y * u / q) = p * y / x * (x * u / r) := by
  rw [show p = r * s / q from eq_div_iff_mul_eq'.mpr h]
  apply Additive.ofMul.injective
  simp only [div_eq_mul_inv, ofMul_mul, ofMul_inv]
  abel

include hj ht ht₁ in
theorem coordinates (u : U) (ht₂ : ∀ σ : D, b v c (d σ) * (σ • u) = isogeny ι i L (t σ) * u) :
    Nonempty (Coordinates v c j) := by
  obtain ⟨f, hf, hf'⟩ := transport v c hj t ht ht₁
  refine ⟨{ first := fun g x => a v c x g * f (x * g) / f x
            second := fun x => isogeny ι i L (f x) * u / b v c x
            first_eq := ?_, second_eq := ?_
            first_equiv := ?_, second_equiv := ?_
            boundary := ?_, comparison := ?_ }⟩
  · intro g h x y eg ex
    rw [a_eq v c hj ex eg, hf x y ex, hf (x*g) (y*h) (by rw [map_mul, map_mul, eg, ex])]
  · intro x y ex
    rw [hf x y ex, b_eq v c hj ex]
  · intro g σ x
    rw [smul_div', smul_mul', mul_assoc (d σ) x g, hf', hf']
    exact first_equiv_aux (closed_local v c σ x g) _ _ _
  · intro σ x
    rw [smul_div', smul_mul', hf', map_mul, map_div, local_isogeny_smul]
    exact second_equiv_aux (compatible_local v c σ x) (ht₂ σ) _
  · intro x g h
    rw [mul_assoc x g h]
    exact boundary_aux (closed v c x g h) _ _ _
  · intro x g
    rw [map_div, map_mul]
    exact comparison_aux (compatible v c x g) _ _ _

end Local

end Langlands.Endoscopy.Rigid.Global.AdelicLevel.Detection
