import Langlands.Endoscopy.Rigid.SL2RigidRestriction
import Langlands.Endoscopy.Rigid.DerivedCentreFirstInjective
import Langlands.Endoscopy.Rigid.Global.LocalFactorSet
import Langlands.GroupScheme.SpecialLinearCentralScalars
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # Rigid `SL₂` cocycles with the same restriction to `u` are cohomologous -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.SL2

open GroupScheme TwistedConjugacy

section Twisted

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "𝔸" => CommAlgCat.of F K

/-- Kneser's theorem for a twisted cocycle. Let `C` be simply connected over a `p`-adic field,
`y` a rigid cocycle of `[Z_C → C]`, and `b` a locally constant function `Γ → C(K)` that is a
cocycle for the action twisted by `y`: `b(στ) = b(σ) · y(w) σ(b(τ)) y(w)⁻¹` for `w ↦ σ`. Then
`b(σ) = h⁻¹ y(w) σ(h) y(w)⁻¹`: transported to the inner form `C'` of `C` defined by `y`, `b`
becomes a locally constant cocycle of `C'`, a coboundary by Kneser's theorem for `C'`. -/
theorem exists_twisted_coboundary_of_twistedCocycle [IsGalois F K] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (W : UExtension F K)
    {C Zc : GroupScheme (Spec (CommRingCat.of F))} {zc : Zc ⟶ C} [Mono zc.hom.hom]
    [IsAffineHom C.X.hom] [IsAffineHom Zc.X.hom] (hC : IsSimplyConnected C) (hzc : IsCentral zc)
    (y : RigidCocycle W (C.affinePoints 𝔸) (pointSubgroup K zc))
    (b : (K ≃ₐ[F] K) → C.affinePoints 𝔸) (hb : IsLocallyConstant b)
    (hby : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), b (W.proj w * τ) =
      b (W.proj w) * (y.val.val w * W.proj w • b τ * (y.val.val w)⁻¹)) :
    ∃ h : C.affinePoints 𝔸, ∀ w : W.carrier,
      b (W.proj w) = h⁻¹ * y.val.val w * W.proj w • h * (y.val.val w)⁻¹ := by
  obtain ⟨t, htA, hty⟩ := exists_rigidInnerTwist_of_cocycle W inferInstance inferInstance hzc y
  have : IsAffineHom t.target.X.hom := htA
  have hC' : IsSimplyConnected t.target := isSimplyConnected_of_localGroupIso t.iso hC
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = isoPoints t.iso := ⟨_, rfl⟩
  have htw : ∀ (w : W.carrier) (g : C.affinePoints 𝔸),
      ψ (y.val.val w * (W.proj w • g) * (y.val.val w)⁻¹) = W.proj w • ψ g := by
    intro w g
    have h1 := t.twist w (W.proj w • g)
    rw [inv_smul_smul, hty, ← hψ] at h1
    rw [← h1, MulEquiv.apply_symm_apply]
  let c' : Cocycle (K ≃ₐ[F] K) (t.target.affinePoints 𝔸) :=
    ⟨fun σ => ψ (b σ), fun σ τ => by
      obtain ⟨w, rfl⟩ := W.surjective_proj σ
      dsimp only
      rw [hby, map_mul, htw]⟩
  have hlc : IsLocallyConstant c'.val := hb.comp ψ
  obtain ⟨a, ha⟩ := Quotient.exact (LocalDuality.simplyConnectedH1 F K t.target hC' c' hlc)
  refine ⟨(ψ.symm a)⁻¹, fun w => ?_⟩
  apply ψ.injective
  have h1 : (1 : t.target.affinePoints 𝔸) = a⁻¹ * ψ (b (W.proj w)) * W.proj w • a :=
    ha (W.proj w)
  have h2 := htw w (ψ.symm a)
  rw [MulEquiv.apply_symm_apply] at h2
  rw [smul_inv', inv_inv, show ψ.symm a * y.val.val w * (W.proj w • ψ.symm a)⁻¹ *
      (y.val.val w)⁻¹ = ψ.symm a * (y.val.val w * W.proj w • ψ.symm a * (y.val.val w)⁻¹)⁻¹ by
      group, map_mul, map_inv, h2, MulEquiv.apply_symm_apply]
  calc ψ (b (W.proj w)) =
      a * (a⁻¹ * ψ (b (W.proj w)) * W.proj w • a) * (W.proj w • a)⁻¹ := by group
    _ = a * (W.proj w • a)⁻¹ := by rw [← h1, mul_one]

end Twisted

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "𝔸" => CommAlgCat.of F K

variable (F K) in
/-- The `K`-points of the scheme `SL₂` over `F`, as matrices. -/
abbrev slPoints :
    (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)).affinePoints 𝔸 ≃*
      Matrix.SpecialLinearGroup (Fin 2) K :=
  specialLinearPointsEquiv (Iso.refl _)

theorem slPoints_smul (σ : K ≃ₐ[F] K) (p : (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)).affinePoints 𝔸) :
    slPoints F K (σ • p) = σ • slPoints F K p :=
  specialLinearPointsEquiv_smul _ σ p

theorem slPoints_symm_smul (σ : K ≃ₐ[F] K) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (slPoints F K).symm (σ • g) = σ • (slPoints F K).symm g := by
  apply (slPoints F K).injective
  rw [slPoints_smul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The scalar roots of unity form a subobject of `SL₂`. -/
theorem mono_scalarRootsOfUnityHom : Mono (SpecialLinear.scalarRootsOfUnityHom 2 (CommRingCat.of F)).hom.hom :=
  ⟨fun g h hgh => SpecialLinear.scalarRootPoints_injective 2 _ (by norm_num) _ (by
    rw [← SpecialLinear.comp_scalarRootsOfUnityHom, ← SpecialLinear.comp_scalarRootsOfUnityHom]
    exact hgh)⟩

theorem isAffineHom_mu : IsAffineHom (mu (Spec (CommRingCat.of F)) 2).toGrp.X.hom := by
  change IsAffineHom (torsion (Gm (Spec (CommRingCat.of F))).toGrp 2).X.hom
  rw [← Over.w (torsionι (Gm (Spec (CommRingCat.of F))).toGrp 2).hom.hom]
  infer_instance

theorem slPoints_apply
    (p : (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)).affinePoints 𝔸) :
    slPoints F K p = SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) 𝔸 p := by
  have h : affinePointsTarget (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))
      (Iso.refl (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))).hom 𝔸 p = p := by
    rw [affinePointsTarget_apply]
    exact Category.comp_id p
  conv_rhs => rw [← h]
  rfl

variable (F K) in
/-- The ring map `K → Γ(Spec K)` comparing affine points with points over `Spec K`. -/
abbrev sectionsMap : K →+* Γ((pointTest F K).left, ⊤) :=
  (Corepresented.affineSectionsIso (R := CommRingCat.of F) 𝔸).inv.hom.toRingHom

theorem sectionsMap_injective : Function.Injective (sectionsMap F K) := fun a c h => by
  have e := congrArg (Corepresented.affineSectionsIso (R := CommRingCat.of F) 𝔸).hom.hom h
  change ((Corepresented.affineSectionsIso (R := CommRingCat.of F) 𝔸).inv ≫
    (Corepresented.affineSectionsIso (R := CommRingCat.of F) 𝔸).hom).hom a =
    ((Corepresented.affineSectionsIso (R := CommRingCat.of F) 𝔸).inv ≫
    (Corepresented.affineSectionsIso (R := CommRingCat.of F) 𝔸).hom).hom c at e
  simpa only [Iso.inv_hom_id, CommAlgCat.hom_id, AlgHom.id_apply] using e

theorem pointsEquiv_eq_map_slPoints
    (p : (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)).affinePoints 𝔸) :
    SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) (pointTest F K) p =
      Matrix.SpecialLinearGroup.map (sectionsMap F K) (slPoints F K p) := by
  rw [slPoints_apply]
  exact Corepresented.pointsEquiv_eq_affinePointsEquiv (SpecialLinear.functor (Fin 2)
    (CommRingCat.of F)) (SpecialLinear.corepresentableBy (Fin 2) (CommRingCat.of F)) 𝔸 p

/-- A central element of `SL₂(K)` is the image of a `K`-point of `μ₂`. -/
theorem slPoints_symm_mem_pointSubgroup {g : Matrix.SpecialLinearGroup (Fin 2) K} (hg : g ∈ center) :
    (slPoints F K).symm g ∈ pointSubgroup K (SpecialLinear.scalarRootsOfUnityHom 2 (CommRingCat.of F)) := by
  obtain ⟨r, hr, hgr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have hφ : Function.Injective (sectionsMap F K) := sectionsMap_injective
  obtain ⟨ζK, hζK⟩ : ∃ ζK : rootsOfUnity 2 K, ((ζK : Kˣ) : K) = r :=
    ⟨rootsOfUnity.mkOfPowEq r (by simpa using hr), rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : rootsOfUnity 2 Γ((pointTest F K).left, ⊤),
      restrictRootsOfUnity (sectionsMap F K) 2 ζK = ζ := ⟨_, rfl⟩
  refine ⟨(mu.pointsEquiv (Spec (CommRingCat.of F)) 2 (pointTest F K)).symm ζ, ?_⟩
  apply (slPoints F K).injective
  rw [MulEquiv.apply_symm_apply]
  obtain ⟨q, hq⟩ : ∃ q, affinePointsTarget (mu (Spec (CommRingCat.of F)) 2).toGrp
      (SpecialLinear.scalarRootsOfUnityHom 2 (CommRingCat.of F)) 𝔸
      ((mu.pointsEquiv (Spec (CommRingCat.of F)) 2 (pointTest F K)).symm ζ) = q := ⟨_, rfl⟩
  rw [hq]
  have h2 := pointsEquiv_eq_map_slPoints (F := F) (K := K) q
  have h3 : SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of F) (pointTest F K) q =
      SpecialLinear.scalarRootMatrix 2 ζ := by
    rw [← hq, affinePointsTarget_apply, SpecialLinear.comp_scalarRootsOfUnityHom,
      SpecialLinear.pointsEquiv_scalarRootPoints, MulEquiv.apply_symm_apply]
  have h4 : SpecialLinear.scalarRootMatrix 2 ζ =
      Matrix.SpecialLinearGroup.map (sectionsMap F K) g := by
    rw [← hζ, ← SpecialLinear.scalarRootMatrix_map]
    congr 1
    apply Subtype.ext
    rw [SpecialLinear.scalarRootMatrix_coe, ← hgr, hζK]
  have h5 := h2.symm.trans (h3.trans h4)
  apply Subtype.ext
  ext i j
  apply hφ
  have := congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) Γ((pointTest F K).left, ⊤) =>
    (m : Matrix (Fin 2) (Fin 2) Γ((pointTest F K).left, ⊤)) i j) h5
  simpa only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply] using this

end Points

section Uniqueness

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K

/-- On the image of `u`, which acts trivially on `SL₂(K)`, a cocycle is multiplicative:
`z(x v) = z(x) z(v)`. -/
theorem cocycle_incl_mul {W : UExtension F K} {Z : Subgroup SL₂}
    (z : RigidCocycle W SL₂ Z) (x : U F K) (v : W.carrier) :
    z.val.val (W.incl x * v) = z.val.val (W.incl x) * z.val.val v := by
  rw [z.val.property, W.smul_def, W.proj_incl, one_smul]

/-- If two rigid cocycles have the same restriction to `u`, then `w ↦ z₂(w) z₁(w)⁻¹` is constant
on the fibres of `W → Γ`: the common restriction takes central values. -/
theorem fibre_congr {W : UExtension F K} (z₁ z₂ : RigidCocycle W SL₂ (Subgroup.center SL₂))
    (h : restrictCocycle W z₁ = restrictCocycle W z₂) {v w : W.carrier}
    (hvw : W.proj v = W.proj w) :
    z₂.val.val v * (z₁.val.val v)⁻¹ = z₂.val.val w * (z₁.val.val w)⁻¹ := by
  have hker : v * w⁻¹ ∈ W.incl.range := by
    rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hvw, mul_inv_cancel]
  obtain ⟨x, hx⟩ := hker
  have hv : v = W.incl x * w := by rw [hx, inv_mul_cancel_right]
  have hc : z₁.val.val (W.incl x) ∈ Subgroup.center SL₂ := restrictCocycle_mem W z₁ x
  have h₂ : z₂.val.val (W.incl x) = z₁.val.val (W.incl x) := by
    rw [← restrictCocycle_apply, ← restrictCocycle_apply, h]
  rw [hv, cocycle_incl_mul, cocycle_incl_mul, h₂, _root_.mul_inv_rev]
  have hcomm := Subgroup.mem_center_iff.mp hc (z₂.val.val w * (z₁.val.val w)⁻¹)
  calc z₁.val.val (W.incl x) * z₂.val.val w * ((z₁.val.val w)⁻¹ * (z₁.val.val (W.incl x))⁻¹)
      = (z₁.val.val (W.incl x) * (z₂.val.val w * (z₁.val.val w)⁻¹)) *
          (z₁.val.val (W.incl x))⁻¹ := by group
    _ = _ := by rw [← hcomm]; group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Uniqueness.** Two rigid cocycles of `[μ₂ → SL₂]` with the same restriction to `u` are
cohomologous. The quotient `b(σ) = z₂(w) z₁(w)⁻¹` (`w ↦ σ`) is a locally constant cocycle of `Γ`
for the action twisted by `z₁`, hence a coboundary by Kneser's theorem for the inner form of
`SL₂` defined by `z₁`. -/
theorem rigidH1_mk_eq_of_restrictCocycle_eq {W : UExtension F K}
    (z₁ z₂ : RigidCocycle W SL₂ (Subgroup.center SL₂))
    (h : restrictCocycle W z₁ = restrictCocycle W z₂) :
    RigidH1.mk W z₁ = RigidH1.mk W z₂ := by
  obtain ⟨s⟩ := Global.LocalSection.nonempty W
  let e := slPoints F K
  have he : ∀ (σ : K ≃ₐ[F] K) p, e (σ • p) = σ • e p := fun σ p => slPoints_smul σ p
  let B : W.carrier → SL₂ := fun w => z₂.val.val w * (z₁.val.val w)⁻¹
  have hB : ∀ w, B (s.s (W.proj w)) = B w := fun w => fibre_congr z₁ z₂ h (s.proj _)
  have hBmul : ∀ v w, B (v * w) =
      B v * (z₁.val.val v * W.proj v • B w * (z₁.val.val v)⁻¹) := by
    intro v w
    simp only [B, z₁.val.property v w, z₂.val.property v w, W.smul_def, smul_mul', smul_inv']
    group
  let y := mapRigidCocycle W e.symm.toMonoidHom slPoints_symm_smul
    (fun g hg => slPoints_symm_mem_pointSubgroup hg) z₁
  have hy : ∀ w, y.val.val w = e.symm (z₁.val.val w) := fun w => rfl
  let b : (K ≃ₐ[F] K) → _ := fun σ => e.symm (B (s.s σ))
  have hb : IsLocallyConstant b := by
    have h1 : IsLocallyConstant B :=
      IsLocallyConstant.comp₂ z₂.property.1 z₁.property.1 (fun a c => a * c⁻¹)
    exact (h1.comp_continuous s.continuous).comp e.symm
  have hby : ∀ (w : W.carrier) (τ : K ≃ₐ[F] K), b (W.proj w * τ) =
      b (W.proj w) * (y.val.val w * W.proj w • b τ * (y.val.val w)⁻¹) := by
    intro w τ
    obtain ⟨v, rfl⟩ := W.surjective_proj τ
    apply e.injective
    simp only [b, hy, map_mul, map_inv, MulEquiv.apply_symm_apply, he]
    rw [← map_mul, hB, hB, hB, hBmul]
  have := mono_scalarRootsOfUnityHom (F := F)
  have := isAffineHom_mu (F := F)
  obtain ⟨g, hg⟩ := exists_twisted_coboundary_of_twistedCocycle W
    (SpecialLinear.isSimplyConnected (Fin 2) F)
    (SpecialLinear.isCentral_scalarRootsOfUnityHom 2 _) y b hb hby
  refine Quotient.sound ⟨e g, fun w => ?_⟩
  change z₂.val.val w = (e g)⁻¹ * z₁.val.val w * w • e g
  have h1 := congrArg e (hg w)
  simp only [b, hy, map_mul, map_inv, MulEquiv.apply_symm_apply, he, hB] at h1
  rw [W.smul_def]
  calc z₂.val.val w = B w * z₁.val.val w := by simp only [B, inv_mul_cancel_right]
    _ = _ := by rw [h1]; group

end Uniqueness

end Langlands.Endoscopy.Rigid.SL2
