import Langlands.Endoscopy.Weighted.GeometricRadical
import Langlands.Endoscopy.Weighted.RootLineDescent

/-! # Simultaneous normalization of two opposite root coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Opposite Matrix
open Langlands.GroupScheme.SplitExistence RationalLie GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace GeometricLie
section Matrices
variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Extension of matrices followed by conjugation by `diag(s,1)`.
This preserves the diagonal and scales the two root groups reciprocally. -/
def scaleSL2 (F : Type u) [Field F] [Algebra F K] (s : Kˣ) :
    SpecialLinearGroup (Fin 2) F →* SpecialLinearGroup (Fin 2) K :=
  let f := algebraMap F K
  { toFun := fun g => ⟨!![f (g 0 0), (s : K) * f (g 0 1);
        (↑s⁻¹ : K) * f (g 1 0), f (g 1 1)], by
      have h := congrArg f g.property
      rw [det_fin_two, map_sub, map_mul, map_mul, map_one] at h
      rw [det_fin_two]
      simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
      rw [mul_mul_mul_comm (s : K), Units.mul_inv, one_mul]
      exact h⟩
    map_one' := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f]
    map_mul' := by
      intro g h
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, f, mul_add,
          mul_left_comm, mul_comm] }

variable (s : Kˣ)

theorem scaleSL2_upper (t : F) : scaleSL2 F s (sl2Upper t) = sl2Upper ((s : K) * algebraMap F K t) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleSL2, sl2Upper]

theorem scaleSL2_lower (t : F) : scaleSL2 F s (sl2Lower t) = sl2Lower ((↑s⁻¹ : K) * algebraMap F K t) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleSL2, sl2Lower]

theorem scaleSL2_diag (t : Fˣ) : scaleSL2 F s (sl2Diag t) =
    sl2Diag (Units.map (algebraMap F K).toMonoidHom t) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaleSL2, sl2Diag, ← map_inv]

end Matrices

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {B : IntegralModel ↥𝒪[F] F G}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

/-- A pair of Galois stable lines with the relative normalization of a
linked pair of root vectors. The upper generator is primitive. -/
structure LinkedLines (B : IntegralModel ↥𝒪[F] F G) (x y : Additive (lieKernel G K)) : Prop where
  prim : LocalModel.Primitive B x
  nonzero : x ≠ 0
  double : ⁅⁅x, y⁆, x⁆ = x + x
  upper (σ : K ≃ₐ[F] K) : ∃ c : K, σ • x = c • x
  lower (σ : K ≃ₐ[F] K) : ∃ c : K, σ • y = c • y

namespace LinkedLines
theorem normalize {x y : Additive (lieKernel G K)} (L : LinkedLines B x y)
    (hB : B.IsSmooth) (h₂ : (2 : K) ≠ 0) :
    ∃ s : Kˣ, ν (s : K) = 0 ∧ ∀ σ : K ≃ₐ[F] K,
      σ • ((s : K) • x) = (s : K) • x ∧ σ • ((↑s⁻¹ : K) • y) = (↑s⁻¹ : K) • y := by
  obtain ⟨s, hs, hfixed⟩ := L.prim.exists_fixed hB L.upper
  refine ⟨s, hs, fun σ => ⟨hfixed σ, ?_⟩⟩
  obtain ⟨a, ha⟩ := L.upper σ
  obtain ⟨b, hb⟩ := L.lower σ
  change lieKernelMapLinear G σ.toAlgHom x = _ at ha
  change lieKernelMapLinear G σ.toAlgHom y = _ at hb
  have hsa : σ (s : K) * a = (s : K) := by
    apply smul_left_injective K L.nonzero
    have h : lieKernelMapLinear G σ.toAlgHom ((s : K) • x) = (s : K) • x := hfixed σ
    rw [map_smulₛₗ, ha, smul_smul] at h
    exact h
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsa
    exact s.ne_zero hsa.symm
  have h := congrArg (lieKernelMapLinear G σ.toAlgHom) L.double
  rw [Lie.lieKernelMapLinear_lie, Lie.lieKernelMapLinear_lie, map_add, ha, hb, smul_lie,
    lie_smul, smul_lie, lie_smul, smul_lie, L.double, ← smul_add] at h
  have hxx : x + x ≠ 0 := by
    rw [← two_smul K]
    exact smul_ne_zero h₂ L.nonzero
  rw [smul_smul, smul_smul] at h
  have hab := smul_left_injective K hxx h
  have hb' : σ (↑s⁻¹ : K) * b = (↑s⁻¹ : K) := by
    have hab' : a * b = 1 := by
      apply mul_left_cancel₀ ha₀
      simpa only [mul_one, mul_assoc] using hab
    apply mul_right_cancel₀ s.ne_zero
    rw [Units.inv_mul, ← hsa, mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one,
      one_mul, mul_comm, hab']
  change lieKernelMapLinear G σ.toAlgHom ((↑s⁻¹ : K) • y) = _
  rw [map_smulₛₗ, hb, smul_smul]
  exact congrArg (· • y) hb'

end LinkedLines

variable {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {z : Space G} {d : F}

/-- A geometric one-parameter subgroup inside a radical with linear
inverse adjoint displacement at the specified Lie point. -/
def RadicalDirection (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (z : Space G) (x : Additive (lieKernel G K)) (d : F) (f : K → Points K G) : Prop :=
  ∀ t, f t ∈ (Dynamic.unipotent χ).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) ∧
    (f t)⁻¹ • (extend K G z).val = (extend K G z).val + (t * algebraMap F K d) • x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType G.X.hom] in
theorem RadicalDirection.step {x : Additive (lieKernel G K)}
    {f : K → Points K G} (h : RadicalDirection χ z x d f)
    {r : K} (hr : ∀ σ : K ≃ₐ[F] K, σ • (r • x) = r • x) (t : F) :
    RadicalStep χ z (f (r * algebraMap F K t)) := by
  refine ⟨(h _).1, fun σ => ?_⟩
  rw [(h _).2, mul_assoc, mul_comm r, ← map_mul, mul_smul]
  have hz : lieKernelMapLinear G σ.toAlgHom (extend K G z).val = (extend K G z).val :=
    (extend K G z).property σ
  have hx : lieKernelMapLinear G σ.toAlgHom (r • x) = r • x := hr σ
  change lieKernelMapLinear G σ.toAlgHom _ = _
  rw [map_add, hz, map_smulₛₗ, hx]
  exact congrArg (fun a : K => (extend K G z).val + a • r • x) (σ.commutes (t * d))

theorem LinkedLines.descend {x y : Additive (lieKernel G K)}
    (L : LinkedLines B x y) (hB : B.IsSmooth) (h₂ : (2 : K) ≠ 0)
    (P : SpecialLinearGroup (Fin 2) K →* Points K G)
    (hs : StabilizerInLevi K χ z) (hs' : StabilizerInLevi K ψ z)
    (hu : RadicalDirection χ z x d fun t => P (sl2Upper t))
    (hl : RadicalDirection ψ z y (-d) fun t => P (sl2Lower t)) :
    ∃ (s : Kˣ) (p : SpecialLinearGroup (Fin 2) F →* rationalPoints G), ν (s : K) = 0 ∧
      (∀ g, sectionMap K G (p g) = P (scaleSL2 F s g)) ∧
      (∀ t, p (sl2Upper t) ∈ (Dynamic.unipotent χ).rationalPoints) ∧
      (∀ t, p (sl2Lower t) ∈ (Dynamic.unipotent ψ).rationalPoints) := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨s, hval, hfix⟩ := L.normalize hB h₂
  have hU (t : F) : RadicalStep χ z ((P.comp (scaleSL2 F s)) (sl2Upper t)) := by
    rw [MonoidHom.comp_apply, scaleSL2_upper]
    exact hu.step (r := (s : K)) (fun σ => (hfix σ).1) t
  have hL (t : F) : RadicalStep ψ z ((P.comp (scaleSL2 F s)) (sl2Lower t)) := by
    rw [MonoidHom.comp_apply, scaleSL2_lower]
    exact hl.step (r := (↑s⁻¹ : K)) (fun σ => (hfix σ).2) t
  obtain ⟨p, hp⟩ := descend_root_hom _ hs hs' hU hL
  exact ⟨s, p, hval, hp⟩

end GeometricLie
end Langlands.Endoscopy.Weighted
