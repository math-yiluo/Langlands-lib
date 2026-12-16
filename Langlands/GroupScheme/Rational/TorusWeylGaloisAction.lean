import Langlands.GroupScheme.Rational.TorusTransporterWeylCocycle
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.RelativeFieldComparison

/-! # Galois action on the Weyl quotient of a base-changed torus -/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme

section Quotient

variable {A H : Type*} [Group A] [Group H] (N : Subgroup H) [N.Normal]
  (a : A →* MulAut H) (h : ∀ σ, ∀ n ∈ N, a σ n ∈ N)

omit [N.Normal] in
include h in
private theorem map_stable_eq (σ : A) : N.map (a σ).toMonoidHom = N := by
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mpr (fun n hn => h σ n hn)
  intro n hn
  refine ⟨a σ⁻¹ n, h σ⁻¹ n hn, ?_⟩
  change (a σ * a σ⁻¹) n = n
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Descend an action by automorphisms to the quotient by a stable normal subgroup. -/
private def actionOnStableQuotient : A →* MulAut (H ⧸ N) where
  toFun σ := QuotientGroup.congr N N (a σ) (map_stable_eq N a h σ)
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    change (QuotientGroup.mk (a 1 n) : H ⧸ N) = QuotientGroup.mk n
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro x
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    change (QuotientGroup.mk (a (σ * τ) n) : H ⧸ N) = QuotientGroup.mk (a σ (a τ n))
    rw [map_mul]
    rfl

end Quotient

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap F K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "bc" => CategoryTheory.Functor.map (GroupScheme.baseChange b)
local notation "N_K" => normalizerPoints (T := T_K) (bc i)
local notation "Z_K" => centralizerPoints (T := T_K) (bc i)
local notation "W_K" => relativeWeylGroup (T := T_K) (bc i)

/-- Coefficient automorphisms preserve the centralizer of a descended morphism. -/
theorem rationalConjugate_mem_centralizerPoints (σ : K ≃ₐ[F] K)
    {n : rationalPoints G_K} (hn : n ∈ Z_K) : rationalConjugate F K G σ n ∈ Z_K := by
  change IsNormalizingPoint (T := T_K) (bc i) n (Iso.refl T_K) at hn
  have h := hn.rationalConjugate F K i σ
  rw [torusAutGaloisTransport, Functor.mapIso_refl, Iso.refl_trans, Iso.symm_self_id] at h
  exact h

/-- The Galois action on normalizer points modulo centralizer points over `K`. -/
def torusWeylGaloisAction : (K ≃ₐ[F] K) →* MulAut W_K :=
  actionOnStableQuotient ((Z_K).subgroupOf N_K) (normalizerGaloisAction F K i)
    (fun σ _ hn => rationalConjugate_mem_centralizerPoints F K i σ hn)

/-- The quotient projection intertwines the two actions. -/
theorem torusWeylGaloisAction_mk (σ : K ≃ₐ[F] K) (n : N_K) :
    torusWeylGaloisAction F K i σ (QuotientGroup.mk n) =
      QuotientGroup.mk (normalizerGaloisAction F K i σ n) := rfl

/-- Projecting the transporter differences gives a crossed homomorphism. -/
theorem torusTransporterWeylCocycle_mul (j : S.toGrp ⟶ G)
    {g : rationalPoints G_K} {e : T_K ≅ S_K}
    (hg : bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j)
    (σ τ : K ≃ₐ[F] K) :
    torusTransporterWeylCocycle F K i j hg (σ * τ) =
      torusTransporterWeylCocycle F K i j hg σ *
        torusWeylGaloisAction F K i σ (torusTransporterWeylCocycle F K i j hg τ) := by
  let c (s : K ≃ₐ[F] K) : N_K := ⟨g⁻¹ * rationalConjugate F K G s g,
    inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters F K i j s hg⟩
  have heq : c (σ * τ) = c σ * normalizerGaloisAction F K i σ (c τ) := by
    apply Subtype.ext
    change g⁻¹ * rationalConjugate F K G (σ * τ) g =
      g⁻¹ * rationalConjugate F K G σ g * rationalConjugate F K G σ
        (g⁻¹ * rationalConjugate F K G τ g)
    rw [rationalConjugate_mul, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  exact congrArg (fun n : N_K => (QuotientGroup.mk n : W_K)) heq

/-- A finite Weyl quotient acquires trivial action over a finite subextension. -/
theorem torusWeylGaloisAction_finite_fixing [Algebra.IsAlgebraic F K]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Finite W_K] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, torusWeylGaloisAction F K i σ = 1 := by
  choose r hr using (fun w : W_K => QuotientGroup.mk_surjective w)
  obtain ⟨E, hE, hfix⟩ := exists_finite_fixing_rationalPoints F K (G := G) (fun w => (r w).val)
  refine ⟨E, hE, fun σ hσ => ?_⟩
  apply MulEquiv.ext
  intro w
  have hn : normalizerGaloisAction F K i σ (r w) = r w := Subtype.ext (hfix σ hσ w)
  change torusWeylGaloisAction F K i σ w = w
  exact (congrArg (torusWeylGaloisAction F K i σ) (hr w).symm).trans
    ((torusWeylGaloisAction_mk F K i σ (r w)).trans
      ((congrArg (fun n : N_K => (QuotientGroup.mk n : W_K)) hn).trans (hr w)))

/-- Finiteness of the geometric Weyl quotient for a maximal torus defined over `F`. -/
theorem finite_geometricWeylGroup [IsAlgClosure F K] (hG : IsConnectedReductive G)
    (hi : IsMaximalTorus i) : Finite W_K := by
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  let := hG.isAffineHom
  let := hG.smooth
  have hiK := maximalTorusBaseChangeForward F K G T i hi
  have hGk := hG.baseChange_of_algebraicExtension (K := K)
  exact hGk.finite_relativeWeylGroup_of_isMaximalTorus (T := T_K) (bc i) hiK
    hiK.1.isRelativeTorus.isSplitTorus_of_isAlgClosed

end Langlands.GroupScheme
