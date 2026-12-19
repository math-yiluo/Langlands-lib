import Langlands.Endoscopy.Weighted.CentralizerDirection
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Langlands.GroupScheme.ConjugacyBaseChange
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Reflections and characters of centralizers of wall cocharacters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u w

namespace RootRealization

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R)

/-- Distinct cocharacters of the split torus `A₀` have distinct vectors. -/
theorem vector_injective : Function.Injective Rr.vector := by
  let := IsSplitTorus.torsionFree_cocharacterLattice Rr.split
  have hflat : Module.Flat ℤ (cocharacterLattice A₀) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
    exact (Submodule.isTorsionFree_iff_torsion_eq_bot).1 inferInstance
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := cocharacterLattice A₀)
    (Algebra.linearMap ℤ ℝ) (fun a b h => by
      simp only [Algebra.linearMap_apply, eq_intCast] at h
      exact_mod_cast h)
  intro ν ν' h
  have h1 : ((1 : ℝ) ⊗ₜ[ℤ] ν) = (1 : ℝ) ⊗ₜ[ℤ] ν' := Rr.equiv.injective (Subtype.ext h)
  have h2 : (TensorProduct.lid ℤ (cocharacterLattice A₀)).symm ν =
      (TensorProduct.lid ℤ (cocharacterLattice A₀)).symm ν' := by
    apply hinj
    simpa using h1
  exact (TensorProduct.lid ℤ (cocharacterLattice A₀)).symm.injective h2

omit [IsAffineHom G.X.hom] in
/-- A rational point normalizing `A₀` through an automorphism `σ` that fixes the cocharacter `ν₀`
lies in the centralizer of `ν₀`. -/
theorem mem_centralizer_of_isNormalizingPoint {n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
    {σ : A₀ ≅ A₀} (hn : IsNormalizingPoint i n σ) {ν₀ : cocharacterLattice A₀}
    (hfix : ν₀ ≫ σ.hom = ν₀) :
    n ∈ (Dynamic.centralizer (CommGroupScheme.groupHom ν₀ ≫ i)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
  have hμ : (CommGroupScheme.groupHom ν₀ ≫ i) ≫ (G.innerIso n).hom =
      CommGroupScheme.groupHom ν₀ ≫ i := by
    rw [Category.assoc, hn, ← Category.assoc]
    have hc : CommGroupScheme.groupHom ν₀ ≫ CommGroupScheme.groupHom σ.hom =
        CommGroupScheme.groupHom (ν₀ ≫ σ.hom) := rfl
    rw [hc, hfix]
  rw [← torusCentralizer_gm_eq_dynamicCentralizer, mem_torusCentralizer]
  intro V a t
  have hpt := congrArg (fun f => t ≫ f.hom.hom) hμ
  simp only [Grp.comp_hom_hom, ← Category.assoc] at hpt
  rw [comp_innerIso_hom] at hpt
  have ha : a ≫ n = G.constantPoint n V := by
    rw [GroupScheme.constantPoint]
    congr 1
    ext
    simpa using Over.w a
  rw [ha]
  exact (mul_inv_eq_iff_eq_mul.1 hpt)

omit [IsAffineHom G.X.hom] in
/-- Rational characters are invariant under inner automorphisms. -/
theorem innerIso_hom_comp_rationalCharacter {K : GroupScheme (Spec (CommRingCat.of F))}
    (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ K.X) (ψ : rationalCharacters K) :
    (K.innerIso n).hom ≫ ψ.toMul = ψ.toMul := by
  apply hom_ext_points
  intro V x
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  apply (Gm.pointsEquiv _ V).injective
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, map_mul, map_mul, map_inv,
    mul_comm (Gm.pointsEquiv _ V _), mul_assoc, mul_inv_cancel, mul_one]

/-- A vector of the realized subspace orthogonal to every cocharacter vector is zero. -/
theorem eq_zero_of_forall_inner_vector {x : E} (hx : x ∈ Rr.space)
    (h : ∀ ν : cocharacterLattice A₀, ⟪Rr.vector ν, x⟫ = 0) : x = 0 := by
  have key : ∀ t : ℝ ⊗[ℤ] cocharacterLattice A₀, ⟪(Rr.equiv t : E), x⟫ = 0 := by
    intro t
    induction t with
    | tmul r ν =>
      have hr : (r ⊗ₜ[ℤ] ν : ℝ ⊗[ℤ] cocharacterLattice A₀) = r • ((1 : ℝ) ⊗ₜ ν) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, Submodule.coe_smul, real_inner_smul_left]
      exact mul_eq_zero_of_right _ (h ν)
    | add a b ha hb => rw [map_add, Submodule.coe_add, inner_add_left, ha, hb, add_zero]
  have hx' := key (Rr.equiv.symm ⟨x, hx⟩)
  rw [LinearEquiv.apply_symm_apply] at hx'
  exact inner_self_eq_zero.1 hx'

/-- **Reflections kill centralizer characters.** Let `α` be a root of the realized subspace
orthogonal to the vector of a cocharacter `ν₀` of `A₀`, and let `Z → G` represent the centralizer of
`ν₀`, with `A₀ → Z` lifting `i`. If a vector `d` computes, by the inner product, the restriction to
`A₀` of a rational character of `Z`, then `d` is orthogonal to `α`: the reflection in `α` is
realized by a rational point of the normalizer of `A₀` which centralizes `ν₀`, hence lies in `Z`,
and characters of `Z` are invariant under its inner automorphisms. -/
theorem inner_eq_zero_of_centralizerCharacter (hR : Rr.RealizesReflections) {α : E} (hα : α ∈ R)
    (hαs : α ∈ Rr.space) {ν₀ : cocharacterLattice A₀} (hν₀ : ⟪Rr.vector ν₀, α⟫ = 0)
    {Z : GroupScheme (Spec (CommRingCat.of F))} {iZ : Z ⟶ G}
    (hZ : (Dynamic.centralizer (CommGroupScheme.groupHom ν₀ ≫ i)).IsRepresentedBy iZ)
    (s : A₀.toGrp ⟶ Z) (hsi : s ≫ iZ = i) (ψ : rationalCharacters Z) {d : E}
    (hd : ∀ ν : cocharacterLattice A₀,
      ⟪d, Rr.vector ν⟫ = (latticePairing A₀ (restrictCharacter s ψ) ν : ℝ)) :
    ⟪d, α⟫ = 0 := by
  obtain ⟨n, hn⟩ := hR α hα hαs
  have hσ : IsNormalizingPoint i n (normalizingAut i n) := isNormalizingPoint_normalizingAut i n
  have hfix : ν₀ ≫ (normalizingAut i n).hom = ν₀ := by
    apply Rr.vector_injective
    rw [hn ν₀, hν₀, mul_zero, zero_div, zero_smul, sub_zero]
  have hmem := mem_centralizer_of_isNormalizingPoint hσ hfix
  rw [← hZ.2] at hmem
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.1 hmem
  have hmono : Mono iZ.hom.hom := hZ.1
  have hsσ : CommGroupScheme.groupHom (normalizingAut i n).hom ≫ s = s ≫ (Z.innerIso z).hom := by
    have e1 : (CommGroupScheme.groupHom (normalizingAut i n).hom ≫ s) ≫ iZ =
        (s ≫ (Z.innerIso z).hom) ≫ iZ := by
      rw [Category.assoc, hsi, Category.assoc, innerIso_hom_comp iZ z, hz, ← Category.assoc, hsi]
      exact Eq.symm hσ
    have e2 := congrArg (fun f => f.hom.hom) e1
    simp only [Grp.comp_hom_hom] at e2
    have e3 := (cancel_mono iZ.hom.hom).1 e2
    apply hom_ext_points
    intro T x
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, e3]
  have hchar : (normalizingAut i n).hom ≫ restrictCharacter s ψ = restrictCharacter s ψ := by
    show Additive.ofMul (CommGroupScheme.groupHom (normalizingAut i n).hom ≫ s ≫ ψ.toMul) =
      Additive.ofMul (s ≫ ψ.toMul)
    rw [← Category.assoc, hsσ, Category.assoc, innerIso_hom_comp_rationalCharacter]
  have hν : ∀ ν : cocharacterLattice A₀,
      (2 * ⟪Rr.vector ν, α⟫ / ⟪α, α⟫) * ⟪d, α⟫ = 0 := by
    intro ν
    have h1 := hd (ν ≫ (normalizingAut i n).hom)
    rw [latticePairing_apply, Category.assoc, hchar, ← latticePairing_apply, ← hd ν, hn ν,
      inner_sub_right, real_inner_smul_right] at h1
    linarith
  by_contra hne
  have hall : ∀ ν : cocharacterLattice A₀, ⟪Rr.vector ν, α⟫ = 0 := by
    intro ν
    have h := hν ν
    rcases mul_eq_zero.1 h with h | h
    · rcases div_eq_zero_iff.1 h with h | h
      · linarith
      · exact absurd (inner_self_eq_zero.1 h ▸ inner_zero_right d) hne
    · exact absurd h hne
  exact hne (by rw [Rr.eq_zero_of_forall_inner_vector hαs hall, inner_zero_right])

end RootRealization

end Langlands.Endoscopy.Weighted
