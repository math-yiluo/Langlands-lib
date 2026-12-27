import Langlands.Endoscopy.Rigid.DeltaIIIOneReduction
import Langlands.Endoscopy.TransferFactor.InnerForm

/-! # The rigid invariant on the torus of an admissible choice

Let `t = (ψ, z) : G → G'` be a rigid inner twist and `u : Γ → G_sc(K)` a cochain realizing the
same inner twist (`IsInnerTwistCochain`). Then `ζ(w) = π(u(σ_w))⁻¹ z(w)` is central in `G(K)`.
For a stable conjugate `δ'` of `δ ∈ G(F)` (with `g δ g⁻¹ = ψ⁻¹(δ')`), a maximal torus `S` with
`S(K)` the centralizer of `δ`, and an admissible choice with torus `T` and point `γ ∈ T(F)`,
this module writes a cocycle of the rigid class `inv(δ, δ')` in `S(K)` as
`φ(τ⁻¹ σ(τ) v̄(σ) Ā(σ)⁻¹) · Y(w)`: here `φ : T ≅ S` is induced by conjugation by `π(k)⁻¹`,
`v̄(σ)` and `Ā(σ)` are the images in `T(K)` of `h u(σ) σ(h)⁻¹` and `k σ(k)⁻¹` for the elements
`h`, `k` of `G_sc(K)` conjugating `ψ⁻¹(δ')` and `δ` to `γ`, and `Y(w) ∈ S(K)` has image `ζ(w)`.
Finally, two cocycles of this shape, mapped to a common torus `V` in which the parts `Y(w)`
agree, differ by an explicit Galois cocycle of `V` up to a coboundary.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.TransferFactor LocalDuality
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

/-- **The twist cocycle and the cochain `u` differ by a central element.** If `u` realizes the
inner twist `ψ⁻¹` of a rigid inner twist `t = (ψ, z)`, then `π(u(σ_w))⁻¹ z(w)` is central in
`G(K)`. -/
theorem coverPoints_inv_mul_cocycle_mem_center (a₀ : AlgebraicFundamentalGroup.Choice F G)
    (t : RigidInnerTwist W G z) {u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
    (hu : IsInnerTwistCochain F K a₀ (isoPoints t.iso).symm u) (w : W.carrier) :
    (coverPoints F K a₀ (u (W.proj w)))⁻¹ * t.cocycle.val.val w ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  have h2 := hu (W.proj w) g
  rw [MulEquiv.symm_symm, t.twist w g] at h2
  calc g * ((coverPoints F K a₀ (u (W.proj w)))⁻¹ * t.cocycle.val.val w) =
      (coverPoints F K a₀ (u (W.proj w)))⁻¹ *
        (coverPoints F K a₀ (u (W.proj w)) * g * (coverPoints F K a₀ (u (W.proj w)))⁻¹) *
          t.cocycle.val.val w := by group
    _ = (coverPoints F K a₀ (u (W.proj w)))⁻¹ *
        (t.cocycle.val.val w * g * (t.cocycle.val.val w)⁻¹) * t.cocycle.val.val w := by rw [h2]
    _ = _ := by group

/-- **The rigid invariant on the torus of an admissible choice.** Let `t = (ψ, z)` be a rigid
inner twist with `u` realizing `ψ⁻¹`, `d` a stable conjugate of `δ ∈ G(F)` with conjugator
`g` (`ψ(g δ g⁻¹) = δ'`), `κ : S(K) → G(K)_δ` the bijection given by `i_S`, and `cl` a class in
`H¹(u → W, Z → S)` with image `inv(δ, δ')`. Let `i : T → G` be a maximal torus whose centralizer
condition holds at `γ ∈ T(F)`, `h, k ∈ G_sc(K)` with `π(h) ψ⁻¹(δ') π(h)⁻¹ = γ` and
`π(k) δ π(k)⁻¹ = γ`, `x(σ)`, `A(σ)` points of `T_sc(K)` with images `h u(σ) σ(h)⁻¹` and
`k σ(k)⁻¹` in `G_sc(K)`, and `φ : T ≅ S` with `i_S(φ(τ)) = π(k)⁻¹ i(τ) π(k)`. Then `cl` has a
representative `C` with `C(w) = φ(τ⁻¹ σ(τ) x̄(σ) Ā(σ)⁻¹) · Y(w)` for some `τ ∈ T(K)`, where `x̄`,
`Ā` are the images in `T(K)`, `σ = σ_w`, and `i_S(Y(w)) = π(u(σ))⁻¹ z(w)`. -/
theorem exists_rigidCocycle_eq_torusPoints (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (a₀ : AlgebraicFundamentalGroup.Choice F G) (t : RigidInnerTwist W G z)
    {u : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
    (hu : IsInnerTwistCochain F K a₀ (isoPoints t.iso).symm u)
    {δK : RationalPoint K G} (d : StableConjugate t δK)
    {XS : TorusObject F} {iS : XS.S.toGrp ⟶ G}
    {κ : affinePoints XS.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val)}
    {hκσ : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints XS.S.toGrp (CommAlgCat.of F K)),
      κ (σ • x) = σ • κ x}
    {hκZ : ∀ x ∈ pointSubgroup K XS.z,
      κ x ∈ (pointSubgroup K z).subgroupOf (pointCentralizer δK.val)}
    (hκ : Function.Bijective κ)
    (hκS : ∀ x, (κ x : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) x)
    {cl : SchemeRigidH1 W XS.z} (hcl : RigidH1.map W κ hκσ hκZ cl = invariant hz hsurj d)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    {γT : affinePoints T.toGrp (CommAlgCat.of F F)}
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ i hi) γT)
    (h : affinePoints a₀.cover (CommAlgCat.of F K))
    (hh : coverPoints F K a₀ h * (isoPoints t.iso).symm d.point * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT))
    (x : (K ≃ₐ[F] K) →
      affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (hx : ∀ σ, scTorusPoints F K (choiceWithTorus a₀ i hi) (x σ) = h * u σ * (σ • h)⁻¹)
    (k : affinePoints a₀.cover (CommAlgCat.of F K))
    (hk : coverPoints F K a₀ k * δK.val * (coverPoints F K a₀ k)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT))
    (A : (K ≃ₐ[F] K) →
      affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K))
    (hA : ∀ σ, scTorusPoints F K (choiceWithTorus a₀ i hi) (A σ) = k * (σ • k)⁻¹)
    (φ : T ≅ XS.S)
    (hφ : ∀ τ : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) τ) =
        (coverPoints F K a₀ k)⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) τ *
          coverPoints F K a₀ k) :
    ∃ (C : RigidCocycle W (affinePoints XS.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K XS.z))
      (τ : affinePoints T.toGrp (CommAlgCat.of F K))
      (Y : W.carrier → affinePoints XS.S.toGrp (CommAlgCat.of F K)),
      RigidH1.mk W C = cl ∧
      (∀ w, affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) (Y w) =
        (coverPoints F K a₀ (u (W.proj w)))⁻¹ * t.cocycle.val.val w) ∧
      ∀ w, C.val.val w =
        affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
          (τ⁻¹ * W.proj w • τ *
            affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
              (CommAlgCat.of F K) (x (W.proj w)) *
            (affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
              (CommAlgCat.of F K) (A (W.proj w)))⁻¹) * Y w := by
  classical
  set p := coverPoints F K a₀ k with hp_def
  set incl := affinePointsTarget T.toGrp i (CommAlgCat.of F K) with hincl_def
  have hψ : (isoPoints t.iso).symm d.point = d.conj * δK.val * d.conj⁻¹ := by
    rw [← d.conj_eq, MulEquiv.symm_apply_apply]
  -- `i_S` is injective on `K`-points
  have hinj : ∀ s s' : affinePoints XS.S.toGrp (CommAlgCat.of F K),
      affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) s =
        affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) s' → s = s' := by
    intro s s' hss
    apply hκ.1
    apply Subtype.ext
    rw [hκS, hκS, hss]
  -- `τ₁ ∈ T(K)` with `i(τ₁) = π(h) g π(k)⁻¹`
  obtain ⟨τ₁, hτ₁⟩ : coverPoints F K a₀ h * d.conj * p⁻¹ ∈
      (torusPoints F K (choiceWithTorus a₀ i hi)).range := by
    apply hcent
    have e1 : p⁻¹ * torusPoints F K (choiceWithTorus a₀ i hi)
        (GaloisPoint.extend F K T.toGrp γT) * p = δK.val := by
      rw [← hk]; group
    have e2 : coverPoints F K a₀ h * (d.conj * δK.val * d.conj⁻¹) *
        (coverPoints F K a₀ h)⁻¹ =
          torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT) := by
      rw [← hψ]; exact hh
    calc coverPoints F K a₀ h * d.conj * p⁻¹ *
          torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT) =
        coverPoints F K a₀ h * d.conj * (p⁻¹ * torusPoints F K (choiceWithTorus a₀ i hi)
          (GaloisPoint.extend F K T.toGrp γT) * p) * p⁻¹ := by group
      _ = (coverPoints F K a₀ h * (d.conj * δK.val * d.conj⁻¹) * (coverPoints F K a₀ h)⁻¹) *
          (coverPoints F K a₀ h * d.conj * p⁻¹) := by rw [e1]; group
      _ = _ := by rw [e2]
  have hτ₁' : incl τ₁ = coverPoints F K a₀ h * d.conj * p⁻¹ := hτ₁
  -- a representative of `cl` and the comparison with the invariant cocycle
  obtain ⟨C₀, rfl⟩ := Quotient.exists_rep cl
  have hcl' : RigidH1.mk W (mapRigidCocycle W κ hκσ hκZ C₀) =
      RigidH1.mk W (invariantCocycle hz hsurj d) := hcl
  obtain ⟨a, ha⟩ := Quotient.exact hcl'
  have ha' : ∀ w, d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj =
      a.val⁻¹ * affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) (C₀.val.val w) *
        W.proj w • a.val := by
    intro w
    have e := congrArg Subtype.val (ha w)
    rw [← hκS]
    exact e
  -- `a = i_S(φ(τ_a))`
  obtain ⟨sa, hsa⟩ := hκ.2 a
  set τa := affinePointsTarget XS.S.toGrp (CommGroupScheme.groupHom φ.inv) (CommAlgCat.of F K)
    sa with hτa_def
  have hφτa : affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
      τa = sa := by
    rw [hτa_def]
    simp only [affinePointsTarget_apply]
    rw [← comp_groupHom_comp, Iso.inv_hom_id]
    exact Category.comp_id sa
  have hinclτa : incl τa = p * a.val * p⁻¹ := by
    have e := hφ τa
    rw [hφτa, ← hκS, hsa] at e
    rw [e]; group
  -- the central elements `ζ(w)` and their preimages `Y(w)`
  have hζC : ∀ w, (coverPoints F K a₀ (u (W.proj w)))⁻¹ * t.cocycle.val.val w ∈
      pointCentralizer δK.val := fun w => by
    rw [pointCentralizer, Subgroup.mem_centralizer_iff]
    intro y _
    exact (Subgroup.mem_center_iff.mp (coverPoints_inv_mul_cocycle_mem_center a₀ t hu w) y)
  let Y : W.carrier → affinePoints XS.S.toGrp (CommAlgCat.of F K) := fun w =>
    Classical.choose (hκ.2 ⟨_, hζC w⟩)
  have hY : ∀ w, affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) (Y w) =
      (coverPoints F K a₀ (u (W.proj w)))⁻¹ * t.cocycle.val.val w := fun w => by
    rw [← hκS, Classical.choose_spec (hκ.2 ⟨_, hζC w⟩)]
  refine ⟨C₀, τ₁ * τa⁻¹, Y, rfl, hY, fun w => ?_⟩
  apply hinj
  -- the images in `T(K)` of `x(σ)` and `A(σ)`
  have hinclx : ∀ σ, incl (affinePointsTarget _
      (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus) (CommAlgCat.of F K)
        (x σ)) = coverPoints F K a₀ h * coverPoints F K a₀ (u σ) *
          (σ • coverPoints F K a₀ h)⁻¹ := by
    intro σ
    have e := torusPoints_scToTorus (K := K) (choiceWithTorus a₀ i hi) (x σ)
    rw [hx σ, map_mul, map_mul, map_inv] at e
    rw [← Langlands.Endoscopy.Rigid.affinePointsTarget_smul]
    exact e
  have hinclA : ∀ σ, incl (affinePointsTarget _
      (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus) (CommAlgCat.of F K)
        (A σ)) = p * (σ • p)⁻¹ := by
    intro σ
    have e := torusPoints_scToTorus (K := K) (choiceWithTorus a₀ i hi) (A σ)
    rw [hA σ, map_mul, map_inv] at e
    rw [hp_def, ← Langlands.Endoscopy.Rigid.affinePointsTarget_smul]
    exact e
  set σ := W.proj w with hσ
  set ζw := (coverPoints F K a₀ (u σ))⁻¹ * t.cocycle.val.val w with hζw
  have hζc := Subgroup.mem_center_iff.mp (coverPoints_inv_mul_cocycle_mem_center a₀ t hu w)
  have hz_eq : t.cocycle.val.val w = coverPoints F K a₀ (u σ) * ζw := by
    rw [hζw, mul_inv_cancel_left]
  have hM : (τ₁ * τa⁻¹)⁻¹ * σ • (τ₁ * τa⁻¹) *
      affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
        (CommAlgCat.of F K) (x σ) *
      (affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
        (CommAlgCat.of F K) (A σ))⁻¹ =
      τa * τ₁⁻¹ *
        affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
          (CommAlgCat.of F K) (x σ) * σ • τ₁ * (σ • τa)⁻¹ *
        (affinePointsTarget _ (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus)
          (CommAlgCat.of F K) (A σ))⁻¹ := by
    have hc : Commute (σ • τ₁ * (σ • τa)⁻¹) (affinePointsTarget _
        (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus) (CommAlgCat.of F K)
          (x σ)) := by
      let : CommGroup (affinePoints T.toGrp (CommAlgCat.of F K)) := Hom.commGroup
      exact Commute.all _ _
    rw [smul_mul', smul_inv', mul_inv_rev, inv_inv, mul_assoc (τa * τ₁⁻¹), hc.eq]
    simp only [mul_assoc]
  have hC : affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) (C₀.val.val w) =
      a.val * (d.conj⁻¹ * t.cocycle.val.val w * σ • d.conj) * (σ • a.val)⁻¹ := by
    rw [ha' w, ← hσ]; group
  rw [map_mul, hφ, hY, hM, hC]
  simp only [map_mul, map_inv]
  rw [Langlands.Endoscopy.Rigid.affinePointsTarget_smul,
    Langlands.Endoscopy.Rigid.affinePointsTarget_smul]
  change a.val * (d.conj⁻¹ * t.cocycle.val.val w * σ • d.conj) * (σ • a.val)⁻¹ =
    p⁻¹ * (incl τa * (incl τ₁)⁻¹ * incl (affinePointsTarget _
      (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus) (CommAlgCat.of F K)
        (x σ)) * σ • incl τ₁ * (σ • incl τa)⁻¹ * (incl (affinePointsTarget _
      (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus) (CommAlgCat.of F K)
        (A σ)))⁻¹) * p * ζw
  rw [hinclx, hinclA, hinclτa, hτ₁', hz_eq]
  calc a.val * (d.conj⁻¹ * (coverPoints F K a₀ (u σ) * ζw) * σ • d.conj) * (σ • a.val)⁻¹ =
      a.val * d.conj⁻¹ * coverPoints F K a₀ (u σ) * (ζw * (σ • d.conj * (σ • a.val)⁻¹)) := by
        group
    _ = a.val * d.conj⁻¹ * coverPoints F K a₀ (u σ) * ((σ • d.conj * (σ • a.val)⁻¹) * ζw) := by
        rw [hζc]
    _ = _ := by
        simp only [smul_mul', smul_inv']
        group

/-- An identity in a commutative group used for the comparison of two torus cocycles. -/
private theorem comparison_identity {M : Type*} [CommGroup M] (a₁ a₂ b₁ b₂ X₁ X₂ P₁ P₂ Y : M) :
    a₂⁻¹ * b₂ * X₂ * P₂⁻¹ * Y =
      (a₁⁻¹ * a₂)⁻¹ * (a₁⁻¹ * b₁ * X₁ * P₁⁻¹ * Y * (X₁⁻¹ * X₂ * P₁ * P₂⁻¹)) * (b₁⁻¹ * b₂) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- **Comparison of two torus cocycles in a common torus.** Let `scᵢ : T_{i,sc} → Tᵢ`,
`φᵢ : Tᵢ → Sᵢ`, `fᵢ : Sᵢ → V` and `m : U → V` with `left ≫ m = sc₁ ≫ φ₁ ≫ f₁` and
`right ≫ m = sc₂ ≫ φ₂ ≫ f₂`. Suppose `Cᵢ(w) = φᵢ(τᵢ⁻¹ σ(τᵢ) x̄ᵢ(σ) Āᵢ(σ)⁻¹) Yᵢ(w)` with
`σ = σ_w`, where bars denote images under `scᵢ`, and `f₁(Y₁(w)) = f₂(Y₂(w))`. If
`B(σ) = left(x₁(σ))⁻¹ right(x₂(σ))` and `e(σ) = m(B(σ)) F₁(A₁(σ)) F₂(A₂(σ))⁻¹` with
`Fᵢ = scᵢ ≫ φᵢ ≫ fᵢ`, then `f₂(C₂(w)) = t⁻¹ f₁(C₁(w)) e(σ) σ(t)` for
`t = f₁(φ₁(τ₁))⁻¹ f₂(φ₂(τ₂))`. -/
theorem torusCocycle_comparison {W : UExtension F K}
    {Tsc₁ T₁ S₁ Tsc₂ T₂ S₂ U V : CommGroupScheme (Spec (CommRingCat.of F))}
    (sc₁ : Tsc₁ ⟶ T₁) (sc₂ : Tsc₂ ⟶ T₂) (φ₁ : T₁ ⟶ S₁) (φ₂ : T₂ ⟶ S₂)
    (f₁ : S₁ ⟶ V) (f₂ : S₂ ⟶ V) (left : Tsc₁ ⟶ U) (right : Tsc₂ ⟶ U) (m : U ⟶ V)
    (hm₁ : left ≫ m = sc₁ ≫ φ₁ ≫ f₁) (hm₂ : right ≫ m = sc₂ ≫ φ₂ ≫ f₂)
    (x₁ A₁ : (K ≃ₐ[F] K) → affinePoints Tsc₁.toGrp (CommAlgCat.of F K))
    (x₂ A₂ : (K ≃ₐ[F] K) → affinePoints Tsc₂.toGrp (CommAlgCat.of F K))
    (B : (K ≃ₐ[F] K) → affinePoints U.toGrp (CommAlgCat.of F K))
    (hB : ∀ σ, B σ =
      (affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom left) (CommAlgCat.of F K)
        (x₁ σ))⁻¹ *
        affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom right) (CommAlgCat.of F K)
          (x₂ σ))
    (τ₁ : affinePoints T₁.toGrp (CommAlgCat.of F K))
    (τ₂ : affinePoints T₂.toGrp (CommAlgCat.of F K))
    (C₁ Y₁ : W.carrier → affinePoints S₁.toGrp (CommAlgCat.of F K))
    (C₂ Y₂ : W.carrier → affinePoints S₂.toGrp (CommAlgCat.of F K))
    (hC₁ : ∀ w, C₁ w =
      affinePointsTarget T₁.toGrp (CommGroupScheme.groupHom φ₁) (CommAlgCat.of F K)
        (τ₁⁻¹ * W.proj w • τ₁ *
          affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom sc₁) (CommAlgCat.of F K)
            (x₁ (W.proj w)) *
          (affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom sc₁) (CommAlgCat.of F K)
            (A₁ (W.proj w)))⁻¹) * Y₁ w)
    (hC₂ : ∀ w, C₂ w =
      affinePointsTarget T₂.toGrp (CommGroupScheme.groupHom φ₂) (CommAlgCat.of F K)
        (τ₂⁻¹ * W.proj w • τ₂ *
          affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom sc₂) (CommAlgCat.of F K)
            (x₂ (W.proj w)) *
          (affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom sc₂) (CommAlgCat.of F K)
            (A₂ (W.proj w)))⁻¹) * Y₂ w)
    (hY : ∀ w, affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K)
        (Y₁ w) =
      affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K) (Y₂ w))
    (e : (K ≃ₐ[F] K) → affinePoints V.toGrp (CommAlgCat.of F K))
    (he : ∀ σ, e σ =
      affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K) (B σ) *
        affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom (sc₁ ≫ φ₁ ≫ f₁))
          (CommAlgCat.of F K) (A₁ σ) *
        (affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom (sc₂ ≫ φ₂ ≫ f₂))
          (CommAlgCat.of F K) (A₂ σ))⁻¹)
    (w : W.carrier) :
    affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K) (C₂ w) =
      ((affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K)
          (affinePointsTarget T₁.toGrp (CommGroupScheme.groupHom φ₁) (CommAlgCat.of F K) τ₁))⁻¹ *
        affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K)
          (affinePointsTarget T₂.toGrp (CommGroupScheme.groupHom φ₂) (CommAlgCat.of F K) τ₂))⁻¹ *
        (affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K) (C₁ w) *
          e (W.proj w)) *
        W.proj w • ((affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K)
          (affinePointsTarget T₁.toGrp (CommGroupScheme.groupHom φ₁) (CommAlgCat.of F K) τ₁))⁻¹ *
        affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K)
          (affinePointsTarget T₂.toGrp (CommGroupScheme.groupHom φ₂) (CommAlgCat.of F K) τ₂)) := by
  have hc : ∀ {X Y Z : CommGroupScheme (Spec (CommRingCat.of F))} (f : X ⟶ Y) (g : Y ⟶ Z)
      (p : affinePoints X.toGrp (CommAlgCat.of F K)),
      affinePointsTarget Y.toGrp (CommGroupScheme.groupHom g) (CommAlgCat.of F K)
          (affinePointsTarget X.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) p) =
        affinePointsTarget X.toGrp (CommGroupScheme.groupHom (f ≫ g)) (CommAlgCat.of F K) p := by
    intro X Y Z f g p
    simp only [affinePointsTarget_apply, comp_groupHom_comp]
  have h₁ : ∀ p, affinePointsTarget S₁.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K)
      (affinePointsTarget T₁.toGrp (CommGroupScheme.groupHom φ₁) (CommAlgCat.of F K)
        (affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom sc₁) (CommAlgCat.of F K) p)) =
      affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom (sc₁ ≫ φ₁ ≫ f₁))
        (CommAlgCat.of F K) p := by
    intro p; rw [hc, hc]
  have h₂ : ∀ p, affinePointsTarget S₂.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K)
      (affinePointsTarget T₂.toGrp (CommGroupScheme.groupHom φ₂) (CommAlgCat.of F K)
        (affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom sc₂) (CommAlgCat.of F K) p)) =
      affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom (sc₂ ≫ φ₂ ≫ f₂))
        (CommAlgCat.of F K) p := by
    intro p; rw [hc, hc]
  have hm₁' : ∀ p, affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K)
      (affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom left) (CommAlgCat.of F K) p) =
      affinePointsTarget Tsc₁.toGrp (CommGroupScheme.groupHom (sc₁ ≫ φ₁ ≫ f₁))
        (CommAlgCat.of F K) p := by
    intro p; rw [hc, hm₁]
  have hm₂' : ∀ p, affinePointsTarget U.toGrp (CommGroupScheme.groupHom m) (CommAlgCat.of F K)
      (affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom right) (CommAlgCat.of F K) p) =
      affinePointsTarget Tsc₂.toGrp (CommGroupScheme.groupHom (sc₂ ≫ φ₂ ≫ f₂))
        (CommAlgCat.of F K) p := by
    intro p; rw [hc, hm₂]
  rw [hC₁ w, hC₂ w, he (W.proj w), hB (W.proj w)]
  simp only [map_mul, map_inv, Langlands.Endoscopy.Rigid.affinePointsTarget_smul, h₁, h₂, hm₁',
    hm₂', smul_mul', smul_inv', hY w]
  let : CommGroup (affinePoints V.toGrp (CommAlgCat.of F K)) := Hom.commGroup
  exact comparison_identity _ _ _ _ _ _ _ _ _

end Langlands.Endoscopy.Rigid
