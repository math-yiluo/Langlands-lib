import Langlands.Endoscopy.Weighted.DiagramConjugateTorus
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof

/-! # Galois density for the conjugate torus of an unramified diagram

For a subgroup `U` of a group `X` with a compatible action of a group `Γ`, the elements `τ`
such that conjugation by `g (τ g)⁻¹` preserves `U` form a subgroup of `Γ` (`goodSubgroup`).
For the points of a torus image over `F^sep` and an unramified integral point `g`, this
subgroup contains every Galois element fixing `g`. By the density of the powers of an
arithmetic Frobenius it is everything once it contains the Frobenius lift
(`map_conj_eq_of_frobenius`). -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramConjugateTorus

open GroupScheme LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology

universe u

section GroupLemma

variable {Γ X : Type*} [Group Γ] [Group X] [MulDistribMulAction Γ X]

/-- Conjugation by `n` preserves `U` exactly when `n` normalizes `U`. -/
theorem map_conj_eq_iff (U : Subgroup X) (n : X) :
    U.map (MulAut.conj n).toMonoidHom = U ↔ n ∈ (Subgroup.normalizer (U : Set X)) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = x := by
        simpa [MulAut.conj_apply] using hyx
      exact this ▸ hy
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).1 hx
    · intro hy
      refine ⟨n⁻¹ * y * n, (h _).2 ?_, ?_⟩
      · simpa [mul_assoc] using hy
      · simp [MulAut.conj_apply, mul_assoc]

variable (U : Subgroup X)

/-- The normalizer of an invariant subgroup is invariant. -/
theorem smul_mem_normalizer (hU : ∀ (τ : Γ) (x : X), τ • x ∈ U ↔ x ∈ U) (τ : Γ) {n : X}
    (hn : n ∈ (Subgroup.normalizer (U : Set X))) : τ • n ∈ (Subgroup.normalizer (U : Set X)) := by
  rw [Subgroup.mem_normalizer_iff] at hn ⊢
  intro h
  have key : τ • n * h * (τ • n)⁻¹ = τ • (n * (τ⁻¹ • h) * n⁻¹) := by
    rw [smul_mul', smul_mul', smul_inv', smul_inv_smul]
  rw [key, hU, ← hn, hU]

/-- The Galois elements `τ` for which conjugation by `g (τ g)⁻¹` preserves an invariant
subgroup `U` form a subgroup. -/
def goodSubgroup (hU : ∀ (τ : Γ) (x : X), τ • x ∈ U ↔ x ∈ U) (g : X) : Subgroup Γ where
  carrier := {τ | g * (τ • g)⁻¹ ∈ (Subgroup.normalizer (U : Set X))}
  one_mem' := by
    change g * ((1 : Γ) • g)⁻¹ ∈ (Subgroup.normalizer (U : Set X))
    rw [one_smul, mul_inv_cancel]
    exact (Subgroup.normalizer (U : Set X)).one_mem
  mul_mem' := by
    intro τ ρ hτ hρ
    change g * ((τ * ρ) • g)⁻¹ ∈ (Subgroup.normalizer (U : Set X))
    have key : g * ((τ * ρ) • g)⁻¹ = (g * (τ • g)⁻¹) * (τ • (g * (ρ • g)⁻¹)) := by
      rw [smul_mul', smul_inv', mul_smul]
      group
    rw [key]
    exact (Subgroup.normalizer (U : Set X)).mul_mem hτ (smul_mem_normalizer U hU τ hρ)
  inv_mem' := by
    intro τ hτ
    change g * (τ⁻¹ • g)⁻¹ ∈ (Subgroup.normalizer (U : Set X))
    have key : g * (τ⁻¹ • g)⁻¹ = (τ⁻¹ • (g * (τ • g)⁻¹))⁻¹ := by
      rw [smul_mul', smul_inv', inv_smul_smul]
      group
    rw [key]
    exact (Subgroup.normalizer (U : Set X)).inv_mem (smul_mem_normalizer U hU τ⁻¹ hτ)

/-- Membership in `goodSubgroup` as invariance of `U` under the conjugation. -/
theorem mem_goodSubgroup_iff (hU : ∀ (τ : Γ) (x : X), τ • x ∈ U ↔ x ∈ U) (g : X) (τ : Γ) :
    τ ∈ goodSubgroup U hU g ↔
      U.map (MulAut.conj (g * (τ • g)⁻¹)).toMonoidHom = U :=
  (map_conj_eq_iff U _).symm

/-- Every element fixing `g` lies in `goodSubgroup`. -/
theorem mem_goodSubgroup_of_smul_eq (hU : ∀ (τ : Γ) (x : X), τ • x ∈ U ↔ x ∈ U) (g : X)
    {τ : Γ} (hτ : τ • g = g) : τ ∈ goodSubgroup U hU g := by
  change g * (τ • g)⁻¹ ∈ (Subgroup.normalizer (U : Set X))
  rw [hτ, mul_inv_cancel]
  exact (Subgroup.normalizer (U : Set X)).one_mem

end GroupLemma

section Density

/-- The points of the image of a homomorphism form a Galois-invariant subgroup. -/
theorem smul_mem_range_iff {k L : Type u} [Field k] [Field L] [Algebra k L]
    {T G : GroupScheme (Spec (CommRingCat.of k))} (f : T ⟶ G) (τ : L ≃ₐ[k] L)
    (x : G.affinePoints (CommAlgCat.of k L)) :
    τ • x ∈ (T.affinePointsTarget f (CommAlgCat.of k L)).range ↔
      x ∈ (T.affinePointsTarget f (CommAlgCat.of k L)).range := by
  have key : ∀ (τ : L ≃ₐ[k] L) (x : G.affinePoints (CommAlgCat.of k L)),
      x ∈ (T.affinePointsTarget f (CommAlgCat.of k L)).range →
        τ • x ∈ (T.affinePointsTarget f (CommAlgCat.of k L)).range := by
    rintro τ _ ⟨y, rfl⟩
    refine ⟨τ • y, ?_⟩
    exact (DFunLike.congr_fun (T.affinePointsTarget_naturality f
      (CommAlgCat.ofHom τ.toAlgHom)) y).symm
  exact ⟨fun h => by simpa using key τ⁻¹ _ h, key τ x⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- A subgroup of `Gal(F^sep/F)` containing the Frobenius lift and every element fixing the
image of an unramified point is everything. -/
theorem eq_top_of_frobenius_mem (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (z : G.affinePoints (CommAlgCat.of F (inertiaFixedField F)))
    (H : Subgroup (SeparableClosure F ≃ₐ[F] SeparableClosure F))
    (hσ : diagramFrobenius F ∈ H)
    (hfix : ∀ τ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      τ • G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val) z =
        G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val) z → τ ∈ H) :
    H = ⊤ := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let L := inertiaFixedField F
  let K := SeparableClosure F
  obtain ⟨E, hE, hfixE⟩ := IdentityComponent.exists_finite_fixing_algHoms F L
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F G L z)
  let φ := (exists_fixedField_arithmeticFrobenius F).choose
  have hφ := (exists_fixedField_arithmeticFrobenius F).choose_spec.1
  rw [eq_top_iff]
  intro τ _
  obtain ⟨n, hn⟩ := hφ E hE (τ.restrictNormal L)
  let ρ := τ⁻¹ * diagramFrobenius F ^ n
  have hres : ρ.restrictNormal L = (τ.restrictNormal L)⁻¹ * φ ^ n := by
    change AlgEquiv.restrictNormalHom L ρ = _
    rw [map_mul, map_inv, map_zpow]
    change _ * (φ.liftNormal K).restrictNormal L ^ n = _
    rw [AlgEquiv.restrict_liftNormal]
    rfl
  have hρ : ρ ∈ H := by
    apply hfix ρ
    change GaloisPoint.conjugate F K G ρ _ = _
    apply (GaloisPoint.coordinates F G K).injective
    refine AlgHom.ext fun a => ?_
    rw [GaloisPoint.coordinates_conjugate, UnramifiedUnitLangProof.coordinates_affinePointMap]
    change ρ (algebraMap L K _) = algebraMap L K _
    rw [← AlgEquiv.restrictNormal_commutes]
    congr 1
    exact DFunLike.congr_fun (hfixE (ρ.restrictNormal L) (hres ▸ hn) PUnit.unit) a
  have hτ : τ = diagramFrobenius F ^ n * ρ⁻¹ := by simp [ρ]
  rw [hτ]
  exact H.mul_mem (H.zpow_mem hσ n) (H.inv_mem hρ)

/-- If conjugation by `g (σ g)⁻¹` preserves the points of a subgroup for the Frobenius lift
`σ` and an unramified integral point `g`, then so does `g (τ g)⁻¹` for every `τ`. -/
theorem map_conj_eq_of_frobenius {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (M : IntegralModel ↥𝒪[F] F G)
    {T : GroupScheme (Spec (CommRingCat.of F))} (t : T ⟶ G)
    (g : G.affinePoints (CommAlgCat.of F (SeparableClosure F))) (hg : g ∈ unramifiedUnit M)
    (hσ : (T.affinePointsTarget t (CommAlgCat.of F (SeparableClosure F))).range.map
        (MulAut.conj (g * (diagramFrobenius F • g)⁻¹)).toMonoidHom =
      (T.affinePointsTarget t (CommAlgCat.of F (SeparableClosure F))).range)
    (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    (T.affinePointsTarget t (CommAlgCat.of F (SeparableClosure F))).range.map
        (MulAut.conj (g * (τ • g)⁻¹)).toMonoidHom =
      (T.affinePointsTarget t (CommAlgCat.of F (SeparableClosure F))).range := by
  let U := (T.affinePointsTarget t (CommAlgCat.of F (SeparableClosure F))).range
  have hU : ∀ (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) x, τ • x ∈ U ↔ x ∈ U :=
    smul_mem_range_iff t
  obtain ⟨y, -, rfl⟩ := hg
  have htop := eq_top_of_frobenius_mem G
    (GaloisPointComparison.baseChangeCoeffEquiv F (inertiaFixedField F) G y) (goodSubgroup U hU _) ((mem_goodSubgroup_iff U hU _ _).2 hσ)
    (fun ρ hρ => mem_goodSubgroup_of_smul_eq U hU _ hρ)
  exact (mem_goodSubgroup_iff U hU _ τ).1 (htop ▸ Subgroup.mem_top τ)

end Density

end Langlands.Endoscopy.Weighted.DiagramConjugateTorus
