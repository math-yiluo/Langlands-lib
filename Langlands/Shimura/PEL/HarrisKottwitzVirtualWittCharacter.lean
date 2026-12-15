import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittQuadratic
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMGeometric
import Batteries.Tactic.OpenPrivate

/-! # Specializing the Lie character on the imaginary quadratic generator -/
noncomputable section
open NumberField IsLocalRing Polynomial AlgebraicGeometry CategoryTheory
open scoped Classical NumberField
open Langlands.AbelianScheme Langlands.Global
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal KottwitzUnramified CrystalPeriod VirtualForms

variable {M : Type} [Field M] [NumberField M] [IsCMField M]
    {K : Type} [Field K] [NumberField K] [Algebra K M] [Module.Finite K M]

theorem cmType_prod (Ψ : CMType M) {R : Type} [CommMonoid R] (f : (K →+* ℂ) → R) :
    (∏ i : {i : M →+* ℂ // i ∈ Ψ}, f (i.val.comp (algebraMap K M))) =
      ∏ j : K →+* ℂ, f j ^ cmMultiplicity Ψ j := by
  let g := fun i : M →+* ℂ => i.comp (algebraMap K M)
  let h := fun i : M →+* ℂ => if i ∈ Ψ then f (g i) else 1
  have he : (∏ i : {i : M →+* ℂ // i ∈ Ψ}, f (g i.val)) = ∏ i, h i := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ Ψ)]
    have hn : (∏ i : {i : M →+* ℂ // i ∉ Ψ}, h i.val) = 1 :=
      Finset.prod_eq_one fun i _ => ite_eq_right i.property
    rw [hn, mul_one]
    simp [h]
    congr 2
    exact Subsingleton.elim _ _
  rw [he, ← Fintype.prod_fiberwise g h]
  refine Finset.prod_congr rfl fun j _ => ?_
  let := j.toAlgebra
  let e : {i : M →+* ℂ // g i = j} ≃ (M →ₐ[K] ℂ) :=
    { toFun := fun i => { i.val with commutes' := fun x => DFunLike.congr_fun i.property x }
      invFun := fun i => ⟨i.toRingHom, RingHom.ext fun x => i.commutes x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold cmMultiplicity
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  change (if i.val ∈ Ψ then f (g i.val) else 1) = f j ^ (if i.val ∈ Ψ then 1 else 0 : ℕ)
  rw [i.property]
  split <;> simp

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {θ : ℂ ≃+* PadicAlgCl p} {Ψ : CMType M}
local notation "O" => geometricIntegers p

namespace WittClosure
open private Langlands.AbelianScheme.CM.residue_map from Langlands.AbelianScheme.CMType.Ranks
variable (D : WittClosure p k) (T : CMTypeTrait θ Ψ)

private theorem exists_traitResidue : ∃ g : ResidueField T.R →+* k,
    g.comp (residue T.R) = D.reduction.comp (T.embedding.codRestrict (O) T.integral) := by
  apply Langlands.AbelianScheme.CM.residue_map (p := p)
  rw [map_natCast, CharP.cast_eq_zero]

/-- The embedding of the model's residue field induced by the coefficient comparison. -/
def traitResidue : ResidueField T.R →+* k := (D.exists_traitResidue T).choose

theorem trait_character (x : 𝓞 M) :
    (CM.localAction T.special T.specialAction x).charpoly.map (D.traitResidue T) =
      ∏ i : {i : M →+* ℂ // i ∈ Ψ}, (X - C (D.reduction (cmIntegralEmbedding θ.toRingHom i.val x))) := by
  let j := T.embedding.codRestrict (O) T.integral
  have h : (CM.localAction T.model T.action x).charpoly.map j =
      ∏ i : {i : M →+* ℂ // i ∈ Ψ}, (X - C (cmIntegralEmbedding θ.toRingHom i.val x)) := by
    apply Polynomial.map_injective (O).subtype Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact T.character x
  rw [← CM.charpoly_baseChange (residue T.R) T.model T.action x, Polynomial.map_map,
    show (D.traitResidue T).comp (residue T.R) = D.reduction.comp j from
      (D.exists_traitResidue T).choose_spec, ← Polynomial.map_map, h, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

end WittClosure

variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ} {D : WittClosure p k}
local notation "Φ" => harrisCMSection E (algebraMap L K) τ₀
local notation "ρ" => (WittVector.constantCoeff : WittVector p k →+* k)
local notation "xmap" => RingOfIntegers.mapRingHom ((algebraMap K M).comp (algebraMap L K))

namespace WittQuadratic
variable (Q : WittQuadratic D θ.toRingHom τ₀)

theorem special_character (T : CMTypeTrait θ Ψ) :
    (CM.localAction T.special T.specialAction ((xmap) Q.x)).charpoly.map (D.traitResidue T) =
      (X - C (ρ Q.a)) ^ (∑ τ, cmMultiplicity Ψ (Φ τ)) *
      (X - C (ρ Q.b)) ^ (∑ τ, cmMultiplicity Ψ (ComplexEmbedding.conjugate (Φ τ))) := by
  let f := fun j : K →+* ℂ => X - C (D.reduction
    (cmIntegralEmbedding θ.toRingHom (j.comp (algebraMap L K)) Q.x))
  have hf (τ : E →+* ℝ) : f (Φ τ) = X - C (ρ Q.a) := by
    unfold f
    rw [harrisCMSection_comp, Q.reduction_first]
  have hg (τ : E →+* ℝ) : f (ComplexEmbedding.conjugate (Φ τ)) = X - C (ρ Q.b) := by
    unfold f
    rw [show (ComplexEmbedding.conjugate (Φ τ)).comp (algebraMap L K) =
        ComplexEmbedding.conjugate ((Φ τ).comp (algebraMap L K)) from rfl,
      harrisCMSection_comp, Q.reduction_second]
  rw [D.trait_character]
  change (∏ i : {i : M →+* ℂ // i ∈ Ψ}, f (i.val.comp (algebraMap K M))) = _
  rw [cmType_prod, ← Equiv.prod_comp (cmFactorEmbeddingEquiv (Φ)
    (isCMSection_harrisCMSection E (algebraMap L K) τ₀)), Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, cmFactorEmbeddingEquiv_apply, cmFactorEmbedding, ite_true,
    Bool.false_eq_true, ite_false, hf, hg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

variable {r : ℕ} {g : M} (T : VirtualCMModel θ r g)
local notation "s" => Spec.map (CommRingCat.ofHom (algebraMap (ResidueField T.trait.R) k))

theorem geometric_character [Algebra (ResidueField T.trait.R) k]
    (h : algebraMap (ResidueField T.trait.R) k = D.traitResidue T.trait) :
    (CM.localAction (T.geometric k) (baseChangeOrderAction (s) T.trait.special
      T.trait.specialAction) ((xmap) Q.x)).charpoly =
      (X - C (ρ Q.a)) ^ (∑ τ, cmMultiplicity T.Φ (Φ τ)) *
      (X - C (ρ Q.b)) ^ (∑ τ, cmMultiplicity T.Φ (ComplexEmbedding.conjugate (Φ τ))) := by
  rw [← CM.charpoly_baseChange (algebraMap (ResidueField T.trait.R) k) T.trait.special
    T.trait.specialAction ((xmap) Q.x), h]
  exact Q.special_character E T.trait

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
