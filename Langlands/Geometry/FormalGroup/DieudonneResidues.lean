import Langlands.Geometry.FormalGroup.DieudonneReconstruct

/-! # Finite residues of integral linear forms -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ι" => algebraMap W L
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "φ" => WittVector.FractionRing.frobenius p k

/-- The level n residue of an integral value. -/
def residue (n : ℕ) : W →ₗ[W] TorsionValues p k :=
  fractionClass.comp (((p : L)^n)⁻¹ • Algebra.linearMap W L)

theorem residue_apply (n : ℕ) (x : W) :
    residue n x = fractionClass (ι x / (p : L)^n) := by
  rw [div_eq_inv_mul]
  rfl

theorem class_zero (z : L) : fractionClass z = 0 ↔ ∃ x : W, ι x = z := by
  unfold fractionClass
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

omit [PerfectRing k p] in
theorem frac_p_ne_zero : (p : L) ≠ 0 := by
  rw [← map_natCast (ι), map_ne_zero_iff _ (IsFractionRing.injective W L)]
  exact WittVector.p_nonzero p k

theorem residue_zero (n : ℕ) (x : W) :
    residue n x = 0 ↔ ∃ y : W, (p : W)^n • y = x := by
  rw [residue_apply, class_zero]
  apply exists_congr
  intro y
  rw [eq_div_iff (pow_ne_zero _ frac_p_ne_zero), smul_eq_mul, ← (IsFractionRing.injective W L).eq_iff
    (a := (p : W)^n * y), map_mul, map_pow, map_natCast, mul_comm]

theorem residue_range (n : ℕ) (z : TorsionValues p k) (h : (p : W)^n • z = 0) :
    z ∈ LinearMap.range (residue n) := by
  obtain ⟨t, rfl⟩ := (LinearMap.range (Algebra.linearMap W L)).mkQ_surjective z
  change (p : W)^n • fractionClass t = 0 at h
  rw [← map_smul, class_zero, Algebra.smul_def, map_pow, map_natCast] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [residue_apply, hb, mul_div_cancel_left₀ _ (pow_ne_zero n frac_p_ne_zero)]; rfl⟩

theorem residue_compat {m n : ℕ} (h : m ≤ n) (x : W) :
    residue n ((p : W)^(n-m) • x) = residue m x := by
  rw [residue_apply, residue_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
  congr 1
  rw [div_eq_div_iff (pow_ne_zero n frac_p_ne_zero) (pow_ne_zero m frac_p_ne_zero),
    mul_comm _ (ι x), mul_assoc, ← pow_add, Nat.sub_add_cancel h]

theorem frac_frob (n : ℕ) (x : W) :
    φ (ι x / (p : L)^n) = ι (σ x) / (p : L)^n := by
  rw [map_div₀, map_pow, map_natCast, WittVector.FractionRing.frobenius,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem frac_frob_inv (n : ℕ) (x : W) :
    (φ).symm (ι x / (p : L)^n) = ι ((σ).symm x) / (p : L)^n := by
  rw [RingEquiv.symm_apply_eq, frac_frob, RingEquiv.apply_symm_apply]

omit [CharP k p] [PerfectRing k p] in
/-- Lift a linear map from a free module when its values belong to the image. -/
theorem lift_range {X Y : Type u} [AddCommGroup X] [Module W X] [Module.Free W X]
    [AddCommGroup Y] [Module W Y] (q : W →ₗ[W] Y) (g : X →ₗ[W] Y)
    (hg : ∀ x, g x ∈ LinearMap.range q) : ∃ f : X →ₗ[W] W, ∀ x, q (f x) = g x := by
  obtain ⟨f, hf⟩ := Module.projective_lifting_property q.rangeRestrict
    (g.codRestrict _ hg) q.surjective_rangeRestrict
  exact ⟨f, fun x => congrArg Subtype.val (LinearMap.congr_fun hf x)⟩

variable (A : DieudonneSystem p k)

/-- The pairing induced at a fixed level by a form on the limit. -/
def finiteForm (n : ℕ) (f : Module.Dual W A.sections) : (A.M n).X →ₗ[W] TorsionValues p k :=
  DieudonneSystem.descend _ (A.ev_surjective n) ((residue n).comp f) (by
    intro x hx
    obtain ⟨z, rfl⟩ := (A.ev_eq_zero_iff n x).mp hx
    exact (residue_zero n _).mpr ⟨f z, (map_smul f _ z).symm⟩)

theorem finiteForm_ev (n : ℕ) (f : Module.Dual W A.sections) (x : A.sections) :
    finiteForm A n f (A.ev n x) = residue n (f x) := by
  unfold finiteForm
  rw [DieudonneSystem.descend_apply]
  rfl

theorem finiteForm_surj (n : ℕ) : Function.Surjective (finiteForm A n) := by
  let : Module.Free W A.sections := A.limit.free
  intro g
  obtain ⟨f, hf⟩ := lift_range (residue n) (g.comp (A.ev n)) (fun x =>
    residue_range n _ (by rw [LinearMap.comp_apply, ← map_smul, A.killed, map_zero]))
  refine ⟨f, LinearMap.ext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := A.ev_surjective n z
  rw [finiteForm_ev]
  exact hf x

theorem finiteForm_kernel (n : ℕ) (f : Module.Dual W A.sections) (h : finiteForm A n f = 0) :
    ∃ g : Module.Dual W A.sections, (p : W)^n • g = f := by
  let : Module.Free W A.sections := A.limit.free
  let q : W →ₗ[W] W := (p : W)^n • LinearMap.id
  obtain ⟨g, hg⟩ := lift_range q f (fun x => (residue_zero n _).mp
    (by rw [← finiteForm_ev A n f x, h, LinearMap.zero_apply]))
  exact ⟨g, LinearMap.ext hg⟩

variable (B : DieudonneSystem p k)
variable (e : ∀ n : ℕ, (B.M n).X ≃ₗ[WittVector p k]
  ((A.M n).X →ₗ[WittVector p k] TorsionValues p k))
variable (he : ∀ {m n : ℕ} (h : m ≤ n) (y : (B.M n).X),
  e m (B.res h y) = (e n y).comp (A.up h))

include he in
theorem paired_compat (f : Module.Dual W A.sections) {m n : ℕ} (h : m ≤ n) :
    B.res h ((e n).symm (finiteForm A n f)) = (e m).symm (finiteForm A m f) := by
  apply (e m).injective
  rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := A.ev_surjective m z
  rw [LinearMap.comp_apply, A.up_ev, map_smul, finiteForm_ev, finiteForm_ev,
    ← map_smul, residue_compat h]

/-- The levels of the second tower are separated by the pairings on representatives. -/
theorem paired_ext {y z : B.sections}
    (h : ∀ n x, e n (B.ev n y) (A.ev n x) = e n (B.ev n z) (A.ev n x)) : y = z := by
  apply B.ext
  intro n
  apply (e n).injective
  apply LinearMap.ext
  intro a
  obtain ⟨x, rfl⟩ := A.ev_surjective n a
  exact h n x

include he in
/-- The compatible finite pairings identify a functional with a section. -/
def paired : Module.Dual W A.sections →ₗ[W] B.sections where
  toFun f := ⟨fun n => (e n).symm (finiteForm A n f), fun h => paired_compat A B e he f h⟩
  map_add' f g := by
    apply paired_ext A B e
    intro n x
    change e n ((e n).symm (finiteForm A n (f + g))) _ =
      e n ((e n).symm (finiteForm A n f) + (e n).symm (finiteForm A n g)) _
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearMap.add_apply, finiteForm_ev, finiteForm_ev,
      finiteForm_ev, LinearMap.add_apply, map_add]
  map_smul' a f := by
    apply paired_ext A B e
    intro n x
    change e n ((e n).symm (finiteForm A n (a • f))) _ =
      e n (a • (e n).symm (finiteForm A n f)) _
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply, finiteForm_ev, finiteForm_ev, LinearMap.smul_apply, map_smul]

include he in
theorem paired_bijective : Function.Bijective (paired A B e he) := by
  let : Module.Free W A.sections := A.limit.free
  apply DieudonneSystem.bijective_of_mod
  · intro f hf
    have hz : finiteForm A 1 f = 0 := by
      apply (e 1).symm.injective
      rw [map_zero]
      exact congrArg (B.ev 1) hf
    simpa only [pow_one] using finiteForm_kernel A 1 f hz
  · intro y
    obtain ⟨f, hf⟩ := finiteForm_surj A 1 (e 1 (B.ev 1 y))
    refine ⟨f, ?_⟩
    have ht := B.ev_eq_zero_iff 1 (paired A B e he f - y)
    rw [pow_one] at ht
    apply ht.mp
    rw [map_sub, sub_eq_zero]
    exact (e 1).symm_apply_eq.mpr hf

include he in
def pairedEquiv : B.sections ≃ₗ[W] Module.Dual W A.sections :=
  (LinearEquiv.ofBijective _ (paired_bijective A B e he)).symm

include he in
theorem pairedEquiv_ev (y : B.sections) (n : ℕ) (x : A.sections) :
    e n (B.ev n y) (A.ev n x) = residue n (pairedEquiv A B e he y x) := by
  obtain ⟨f, rfl⟩ := (paired_bijective A B e he).2 y
  have h : pairedEquiv A B e he (paired A B e he f) = f :=
    (LinearEquiv.ofBijective _ (paired_bijective A B e he)).symm_apply_apply f
  rw [h]
  change e n ((e n).symm (finiteForm A n f)) _ = _
  rw [LinearEquiv.apply_symm_apply, finiteForm_ev]

/-- All residues together detect an integral value. -/
theorem residue_ext {x y : W} (h : ∀ n : ℕ, residue n x = residue n y) : x = y := by
  have hJ : Ideal.span {(p : W)} ≠ ⊤ := by
    rw [← (WittVector.irreducible p (k := k)).maximalIdeal_eq]
    exact Ideal.IsMaximal.ne_top inferInstance
  apply sub_eq_zero.mp
  apply (IsHausdorff.of_isLocalRing _ W hJ).haus'
  intro n
  rw [SModEq.sub_mem, sub_zero, DieudonneSystem.mem_pow, ← residue_zero, map_sub, h, sub_self]

end Langlands.FiniteDieudonneRealization
