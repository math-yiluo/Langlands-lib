import Langlands.Endoscopy.Rigid.TransferFactorStatement
import Langlands.Endoscopy.Rigid.SL2ConjugationReduction
import Langlands.Endoscopy.Rigid.InvariantWellDefinedProof

/-! # Proof: Kaletha's normalized factor (5.1) is invariant under conjugacy and isomorphisms -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

section StableConjugates

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] {W : UExtension F K}
  {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

omit [IsGalois F K] in
/-- The image in `H(K)` of a point of `H(F)` is fixed by `Γ`. -/
theorem smul_affinePointMap_ofId (H : GroupScheme (Spec (CommRingCat.of F))) (σ : K ≃ₐ[F] K)
    (x : H.affinePoints (CommAlgCat.of F F)) :
    σ • H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) x =
      H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) x :=
  GaloisPoint.conjugate_extend F K H σ x

omit [IsGalois F K] in
/-- For `x` fixed by `Γ`, `x⁻¹ σ(x) = 1` is central for every `σ ∈ Γ`. -/
theorem inv_mul_smul_mem_center_of_fixed {M : Type*} [Group M]
    [MulDistribMulAction (K ≃ₐ[F] K) M] {x : M} (hx : ∀ σ : K ≃ₐ[F] K, σ • x = x)
    (σ : K ≃ₐ[F] K) : x⁻¹ * σ • x ∈ Subgroup.center M := by
  rw [hx σ, inv_mul_cancel]
  exact Subgroup.one_mem _

omit [IsGalois F K] in
/-- For `x` fixed by `Γ`, the orbit map `σ ↦ σ • x` is constant. -/
theorem isLocallyConstant_smul_of_fixed {M : Type*} [MulAction (K ≃ₐ[F] K) M] {x : M}
    (hx : ∀ σ : K ≃ₐ[F] K, σ • x = x) : IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x := by
  have h : (fun σ : K ≃ₐ[F] K => σ • x) = fun _ => x := funext hx
  rw [h]
  exact IsLocallyConstant.const x

/-- Conjugating `δ'` by a `Γ`-fixed `x ∈ G'(K)` (`conjStable`, conjugating element `ψ⁻¹(x) g`)
does not change the invariant cocycle `w ↦ g⁻¹ z(w) w(g)`, hence not `inv(δ, δ')`. -/
theorem invariant_conjStable_of_fixed (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (t : RigidInnerTwist W G z) {δ : RationalPoint K G} (d : StableConjugate t δ)
    {x : t.target.affinePoints (CommAlgCat.of F K)} (hx : ∀ σ : K ≃ₐ[F] K, σ • x = x) :
    invariant hz hsurj (conjStable t d (inv_mul_smul_mem_center_of_fixed hx)
      (isLocallyConstant_smul_of_fixed hx)) = invariant hz hsurj d := by
  change RigidH1.mk W _ = RigidH1.mk W _
  congr 1
  refine Subtype.ext (Subtype.ext (funext fun w => Subtype.ext ?_))
  rw [invariantCocycle_conjStable, conjCochain, hx, inv_mul_cancel, map_one, one_mul]

/-- For an isomorphism `(f, g₁) : (ψ₁, z₁) → (ψ₂, z₂)`, `σ(g₁) = z₂(w)⁻¹ g₁ z₁(w)` for every
`w ∈ W` over `σ`: this is the relation `z₂(w) = g₁ z₁(w) w(g₁)⁻¹`. -/
theorem RigidInnerTwist.Iso.proj_smul_element {t₁ t₂ : RigidInnerTwist W G z}
    (e : RigidInnerTwist.Iso t₁ t₂) (w : W.carrier) :
    W.proj w • e.element = (t₂.cocycle.val.val w)⁻¹ * e.element * t₁.cocycle.val.val w := by
  rw [e.cocycle_eq w, smul_inv']
  group

/-- The image `f(δ̇')` under an isomorphism `(f, g₁) : (ψ₁, z₁) → (ψ₂, z₂)` of an object
`δ̇' = (G'₁, ψ₁, z₁, δ')` of `𝒞_Z(δ)` with conjugating element `g`: the point `f(δ')` of `G'₂`
with conjugating element `g₁ g`. -/
def RigidInnerTwist.Iso.stableConjugate {t₁ t₂ : RigidInnerTwist W G z}
    (e : RigidInnerTwist.Iso t₁ t₂) {δ : RationalPoint K G} (d : StableConjugate t₁ δ) :
    StableConjugate t₂ δ where
  point := t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d.point
  rational σ := by rw [← affinePointsTarget_smul, d.rational]
  conj := e.element * d.conj
  conj_eq := by
    rw [← d.conj_eq, ← e.comm]
    congr 1
    group
  smooth := by
    refine isLocallyConstant_of_comp_proj (W := W) _ ?_
    have hfun : ((fun σ : K ≃ₐ[F] K => σ • (e.element * d.conj)) ∘ W.proj) =
        fun w => (t₂.cocycle.val.val w)⁻¹ * e.element * t₁.cocycle.val.val w *
          W.proj w • d.conj := by
      funext w
      simp only [Function.comp_apply, smul_mul', e.proj_smul_element w]
    rw [hfun]
    have hz₁ : IsLocallyConstant t₁.cocycle.val.val := t₁.cocycle.property.1
    have hz₂ : IsLocallyConstant t₂.cocycle.val.val := t₂.cocycle.property.1
    exact ((hz₂.inv.mul (IsLocallyConstant.const _)).mul hz₁).mul
      (d.smooth.comp_continuous W.continuous_proj)

/-- The point of `RigidInnerTwist.Iso.stableConjugate e d` is `f` applied to the point of `d`. -/
theorem RigidInnerTwist.Iso.stableConjugate_point {t₁ t₂ : RigidInnerTwist W G z}
    (e : RigidInnerTwist.Iso t₁ t₂) {δ : RationalPoint K G} (d : StableConjugate t₁ δ) :
    (e.stableConjugate d).point =
      t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d.point := rfl

/-- `inv(δ, f(δ̇')) = inv(δ, δ̇')`: the case of `invariant_eq_of_iso` where the second object is
`RigidInnerTwist.Iso.stableConjugate e d`. -/
theorem RigidInnerTwist.Iso.invariant_stableConjugate (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t₁ t₂ : RigidInnerTwist W G z} (e : RigidInnerTwist.Iso t₁ t₂) {δ : RationalPoint K G}
    (d : StableConjugate t₁ δ) :
    invariant hz hsurj (e.stableConjugate d) = invariant hz hsurj d :=
  (invariant_eq_of_iso hz hsurj e d (e.stableConjugate d) rfl).symm

end StableConjugates

section Factor

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K}

/-- Terms `(a, b)` of (5.1) at `(γ, δ')` are terms at `(γ, x δ' x⁻¹)` for `x ∈ G'(F)`: replace
the object `δ̇'` of `𝒞_Z(δ)` by `conjStable` for the image of `x` in `G'(K)` and keep all other
data. -/
theorem isRigidFactorTerms_conj_rational (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH) (t : RigidInnerTwist W XG.G XG.z)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F))
    (δ' x : t.target.affinePoints (CommAlgCat.of F F)) (a : ℂ) (b : ℂˣ)
    (h : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b) :
    IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH (x * δ' * x⁻¹) a b := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  have hx : ∀ σ : K ≃ₐ[F] K,
      σ • t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) x =
        t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) x :=
    fun σ => smul_affinePointMap_ofId t.target σ x
  refine ⟨δ, δK, conjStable t d (inv_mul_smul_mem_center_of_fixed hx)
    (isLocallyConstant_smul_of_fixed hx), XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar,
    sS, h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, h16⟩
  · rw [conjStable_point, h2, map_mul, map_mul, map_inv]
  · rw [h12, invariant_conjStable_of_fixed hXG.central hsurj t d hx]

/-- Terms `(a, b)` of (5.1) for `(ψ₁, z₁)` at `(γ, δ')` are terms for `(ψ₂, z₂)` at
`(γ, f(δ'))`, for an isomorphism `(f, g₁) : (ψ₁, z₁) → (ψ₂, z₂)`: replace the object `δ̇'` of
`𝒞_Z(δ)` by `RigidInnerTwist.Iso.stableConjugate` and keep all other data. -/
theorem isRigidFactorTerms_iso (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH) (t₁ t₂ : RigidInnerTwist W XG.G XG.z)
    (e : RigidInnerTwist.Iso t₁ t₂)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F))
    (δ' : t₁.target.affinePoints (CommAlgCat.of F F)) (a : ℂ) (b : ℂˣ)
    (h : IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t₁ Δ gH δ' a b) :
    IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t₂ Δ gH
      (t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F F) δ') a b := by
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar, sS, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨δ, δK, e.stableConjugate d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, c, jbar,
    sS, h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, h16⟩
  · rw [RigidInnerTwist.Iso.stableConjugate_point, h2]
    simp only [affinePointMap_apply, affinePointsTarget_apply, Category.assoc]
  · rw [h12, RigidInnerTwist.Iso.invariant_stableConjugate]

end Factor

/-- **Kaletha 2016, Proposition 5.6 (invariance).** Values of (5.1) at `(γ, δ')` are values at
`(γ, x δ' x⁻¹)` for `x ∈ G'(F)`, and values for `(ψ₁, z₁)` at `(γ, δ')` are values for
`(ψ₂, z₂)` at `(γ, f(δ'))` for an isomorphism `(f, g) : (ψ₁, z₁) → (ψ₂, z₂)`. -/
theorem rigidFactorInvariance : RigidFactorInvarianceStatement.{u} := by
  intro F K _ _ _ _ _ _ W iotaT hsurj XG _ _ hXG dG XH _ _ _ hXH dH ℓ s Δ gH v
  refine ⟨fun t δ' x ⟨a, b, h, hv⟩ => ⟨a, b, ?_, hv⟩, fun t₁ t₂ e δ' ⟨a, b, h, hv⟩ =>
    ⟨a, b, ?_, hv⟩⟩
  · exact isRigidFactorTerms_conj_rational iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' x a b h
  · exact isRigidFactorTerms_iso iotaT hsurj XG hXG dG XH hXH dH ℓ s t₁ t₂ e Δ gH δ' a b h

end Langlands.Endoscopy.Rigid
