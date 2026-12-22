import Langlands.Stabilization.Elliptic.FirstObstructionCocycle

/-! # Existence and uniqueness of the first obstruction class -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.RegularDatum

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy Endoscopy.LocalDuality

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- If `γA` and `ψ(γ₀)` are conjugate over `𝔸 ⊗ F̄`, then `γA` is conjugated to the diagonal
image of `ψ(γ₀)` by the image of a point of the derived group over `F̄ ⊗ 𝔸`. -/
theorem exists_conjugates (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup r.d)
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    (γA : AdelicGroupPoints F G)
    (hγ : fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass) :
    ∃ g, r.Conjugates γA g := by
  have hγ' : ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)) γA) =
      ConjClasses.mk (G.affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : K →ₐ[F] GeometricAdeles F)) r.geometricPoint) :=
    hγ
  obtain ⟨c, hc'⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hγ')
  let e : Adeles F ⊗[F] K →ₐ[F] B := (Algebra.TensorProduct.comm F (Adeles F) K).toAlgHom
  have key := congrArg (Lie.affineMap G e) hc'
  rw [map_mul, map_mul, map_inv] at key
  have e1 : Lie.affineMap G e (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)) γA) =
      TensorGaloisPoint.extend F K (Adeles F) G γA :=
    (Lie.affineMap_comp G _ _ γA).symm
  have e2 : Lie.affineMap G e (G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : K →ₐ[F] GeometricAdeles F)) r.geometricPoint) =
      geometricDiagonal F G r.geometricPoint :=
    (Lie.affineMap_comp G _ _ _).symm
  rw [e1, e2] at key
  set g' := Lie.affineMap G e c
  obtain ⟨t, y, hty⟩ := r.exists_torus_mul_derived (adelicStructure F) (r.adelicIso.symm g')
  obtain ⟨g, hg⟩ := (r.exists_derived_iff hG hd (adelicStructure F)
    (y ≫ r.a.derivedInclusion.hom.hom)).1 ⟨y, rfl⟩
  refine ⟨g, ?_⟩
  have hW := (r.commute_geometricPoint_iff hc
    (r.adelicIso (t ≫ r.a.inclusion.hom.hom))).2 ⟨t, rfl⟩
  have hsplit : r.derivedImage g = (r.adelicIso (t ≫ r.a.inclusion.hom.hom))⁻¹ * g' := by
    have : g' = r.adelicIso (t ≫ r.a.inclusion.hom.hom) *
        r.adelicIso (y ≫ r.a.derivedInclusion.hom.hom) := by
      rw [← map_mul, hty, MulEquiv.apply_symm_apply]
    rw [this, derivedImage_apply, hg, inv_mul_cancel_left]
    rfl
  unfold Conjugates
  rw [hsplit]
  calc _ = (r.adelicIso (t ≫ r.a.inclusion.hom.hom))⁻¹ *
        (g' * TensorGaloisPoint.extend F K (Adeles F) G γA * g'⁻¹) *
          r.adelicIso (t ≫ r.a.inclusion.hom.hom) := by group
    _ = _ := by rw [key, mul_assoc, ← hW, inv_mul_cancel_left]

/-- Existence of the first obstruction class (Kottwitz 1986, §6.2). -/
theorem exists_hasFirstClass (hr : r.IsRegularElliptic) (γA : AdelicGroupPoints F G)
    (hγ : fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass) :
    ∃ y, r.HasFirstClass γA y := by
  obtain ⟨-, hG, hsc, hd, -, hc, -, hdisc⟩ := hr
  obtain ⟨g, hg⟩ := r.exists_conjugates hG hd hc γA hγ
  choose h hh using hdisc
  choose t ht using fun σ => r.exists_transport_eq hsc hG hd hc _ (r.defect_commute hg (hh σ))
  let q : OverAdeles F r.a.scTorus.toGrp →* TorusAdeleQuotient F r.a.scTorus :=
    QuotientGroup.mk' _
  have hcoc : ∀ σ τ : Γ, q (t (σ * τ)) = q (t σ) * σ • q (t τ) := by
    intro σ τ
    obtain ⟨s, hs⟩ := r.exists_geometricDiagonal_cocycle hsc hG hd hc (hh σ) (hh τ)
      (hh (σ * τ)) (ht σ) (ht τ) (ht (σ * τ))
    change _ = q (t σ) *
      q (TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ (t τ))
    rw [← map_mul]
    exact (QuotientGroup.mk'_eq_mk' _).2 ⟨_, ⟨s, rfl⟩, by rw [hs, mul_inv_cancel_left]⟩
  let z : TwistedConjugacy.Cocycle Γ (TorusAdeleQuotient F r.a.scTorus) :=
    ⟨fun σ => q (t σ), hcoc⟩
  have : IsClosedImmersion r.d.hom.hom.left := hd.1
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hDhom : r.D.X.hom = r.d.hom.hom.left ≫ G.X.hom := (Over.w r.d.hom.hom).symm
  have : IsAffineHom r.D.X.hom := by rw [hDhom]; infer_instance
  have : LocallyOfFiniteType r.D.X.hom := by rw [hDhom]; infer_instance
  have : IsAffine r.D.X.left := isAffine_of_isAffineHom r.D.X.hom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, hE, hfix⟩ := TensorGaloisPoint.exists_conjugate_eq F K (Adeles F) r.D g
  have hz1 : ∀ τ ∈ (E.fixingSubgroup : Set Γ), z.val τ = 1 := by
    intro τ hτ
    have ht' : r.transport (t τ) = r.derivedImage (geometricDiagonal F r.D (h τ)) := by
      rw [ht τ, defect, hfix τ hτ, mul_inv_cancel, one_mul]
    have hcomm := r.transport_commute hc (t τ)
    rw [ht', derivedImage_geometricDiagonal, ← map_mul, ← map_mul] at hcomm
    obtain ⟨s, hs⟩ := r.exists_transport_geometricDiagonal hsc hG hd hc (h τ)
      (geometricDiagonal_injective G hcomm)
    have hts : geometricDiagonal F _ s = t τ := r.transport_injective hsc (by rw [hs, ht'])
    exact (QuotientGroup.eq_one_iff (t τ)).2 ⟨s, hts⟩
  have : FiniteDimensional F E := hE
  have hz : IsLocallyConstant z.val :=
    TwistedConjugacy.isLocallyConstant_of_eq_one z _ E.fixingSubgroup_isOpen
      E.fixingSubgroup.one_mem hz1
  exact ⟨lcClass z hz, g, z, hz, hg, rfl, fun σ => ⟨h σ, t σ, hh σ, ht σ, rfl⟩⟩

/-- Uniqueness of the first obstruction class (Kottwitz 1986, §6.2). -/
theorem hasFirstClass_unique (hr : r.IsRegularElliptic) (γA : AdelicGroupPoints F G)
    {y y' : TorusAdeleH1 F r.a.scTorus} (hy : r.HasFirstClass γA y)
    (hy' : r.HasFirstClass γA y') : y = y' := by
  obtain ⟨-, hG, hsc, hd, -, hc, -, -⟩ := hr
  obtain ⟨g, z, hz, hg, rfl, hzσ⟩ := hy
  obtain ⟨g', z', hz', hg', rfl, hzσ'⟩ := hy'
  have hcomm : r.derivedImage (g' * g⁻¹) * geometricDiagonal F G r.geometricPoint =
      geometricDiagonal F G r.geometricPoint * r.derivedImage (g' * g⁻¹) := by
    rw [map_mul, map_inv]
    calc _ = r.derivedImage g' * (r.derivedImage g)⁻¹ * (r.derivedImage g *
          TensorGaloisPoint.extend F K (Adeles F) G γA * (r.derivedImage g)⁻¹) := by rw [hg]
      _ = (r.derivedImage g' * TensorGaloisPoint.extend F K (Adeles F) G γA *
          (r.derivedImage g')⁻¹) * (r.derivedImage g' * (r.derivedImage g)⁻¹) := by group
      _ = _ := by rw [hg']
  obtain ⟨s, hs⟩ := r.exists_transport_eq hsc hG hd hc _ hcomm
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨(QuotientGroup.mk' _ s)⁻¹, fun σ => ?_⟩
  obtain ⟨h, t, hh, ht, htz⟩ := hzσ σ
  obtain ⟨h', t', hh', ht', htz'⟩ := hzσ' σ
  obtain ⟨c, hc'⟩ := r.exists_geometricDiagonal_coboundary hsc hG hd hc hh hh' hs ht ht'
  rw [← htz, ← htz', smul_inv', inv_inv]
  change _ = QuotientGroup.mk' _ s * QuotientGroup.mk' _ t *
    (QuotientGroup.mk' _ (TensorGaloisPoint.conjugate F K (Adeles F) r.a.scTorus.toGrp σ s))⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  exact (QuotientGroup.mk'_eq_mk' _).2 ⟨_, ⟨c, rfl⟩, by rw [hc', mul_inv_cancel_left]⟩

/-- The first obstruction class exists and is unique. -/
theorem existsUnique_hasFirstClass (hr : r.IsRegularElliptic) (γA : AdelicGroupPoints F G)
    (hγ : fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass) :
    ∃! y, r.HasFirstClass γA y := by
  obtain ⟨y, hy⟩ := r.exists_hasFirstClass hr γA hγ
  exact ⟨y, hy, fun y' hy' => r.hasFirstClass_unique hr γA hy' hy⟩

end Langlands.Stabilization.Elliptic.RegularDatum
