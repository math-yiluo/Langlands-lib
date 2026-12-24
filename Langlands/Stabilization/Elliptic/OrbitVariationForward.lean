import Langlands.Stabilization.Elliptic.GeometricAdeleGalois
import Langlands.Stabilization.Elliptic.TorusVariation

/-! # The first classes of adelic conjugates are torus variations -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Two conjugations of an element to the same point produce an element commuting with it. -/
theorem mul_conj_commute_of_eq {M : Type*} [Group M] {a a' e x p : M} (hg : a * x * a⁻¹ = p)
    (hg' : a' * (e * x * e⁻¹) * a'⁻¹ = p) : a' * e * a⁻¹ * p = p * (a' * e * a⁻¹) := by
  subst hg
  calc a' * e * a⁻¹ * (a * x * a⁻¹) = a' * (e * x * e⁻¹) * a'⁻¹ * (a' * e * a⁻¹) := by group
    _ = _ := by rw [hg']

/-- The group identity behind the variation of the first class: `T⁻¹ T' Tₑ⁻¹ = X W⁻¹`. -/
theorem inv_mul_mul_inv_eq_of_conj {M : Type*} [Group M]
    {Dg Dg' Sg Sg' E Dh Dh' T T' Te X W : M}
    (hX : X = Dg' * E * Dg⁻¹) (hW : Dh * W * Dh⁻¹ = Sg' * E * Sg⁻¹)
    (hT : T = Dg * Sg⁻¹ * Dh) (hT' : T' = Dg' * Sg'⁻¹ * Dh') (hTe : Dh⁻¹ * Dh' = Te)
    (hc : X * T = T * X) : T⁻¹ * T' * Te⁻¹ = X * W⁻¹ := by
  have hW' : W = Dh⁻¹ * (Sg' * E * Sg⁻¹) * Dh := by rw [← hW]; group
  have hc' : X * T⁻¹ = T⁻¹ * X := (Commute.inv_right hc).eq
  have h1 : X * W⁻¹ = X * T⁻¹ * X⁻¹ * (T' * Te⁻¹) := by
    rw [hW', hX, hT, hT', ← hTe]
    group
  rw [h1, hc']
  group

namespace RegularDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- Two charts of `γ` and of `k γ k⁻¹` differ by the image of a point of the maximal torus. -/
theorem exists_torusImage_eq (hr : r.IsRegularElliptic) {γA k : AdelicGroupPoints F G}
    {g g' : OverAdeles F r.D}
    (hg : r.derivedImage g * TensorGaloisPoint.extend F K (Adeles F) G γA *
      (r.derivedImage g)⁻¹ = geometricDiagonal F G r.geometricPoint)
    (hg' : r.derivedImage g' * TensorGaloisPoint.extend F K (Adeles F) G (k * γA * k⁻¹) *
      (r.derivedImage g')⁻¹ = geometricDiagonal F G r.geometricPoint) :
    ∃ w : OverAdeles F r.a.torus.toGrp, r.torusImage w =
      r.derivedImage g' * TensorGaloisPoint.extend F K (Adeles F) G k *
        (r.derivedImage g)⁻¹ := by
  simp only [map_mul, map_inv] at hg'
  exact (r.commute_geometricPoint_iff hr.2.2.2.2.2.1 _).1 (mul_conj_commute_of_eq hg hg')

/-- Comparison of the transport terms of the two charts at one Galois automorphism. -/
theorem exists_transport_variation (hr : r.IsRegularElliptic) {g g' : OverAdeles F r.D}
    {E : OverAdeles F G} (hE : ∀ σ : Γ, TensorGaloisPoint.conjugate F K (Adeles F) G σ E = E)
    {w : OverAdeles F r.a.torus.toGrp}
    (hw : r.torusImage w = r.derivedImage g' * E * (r.derivedImage g)⁻¹)
    {σ : Γ} {h h' : Lie.AffinePoints r.D K} {t t' : OverAdeles F r.a.scTorus.toGrp}
    (hh : r.IsDiscrepancy σ h) (hh' : r.IsDiscrepancy σ h')
    (ht : r.transport t = r.derivedImage (g * (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ g)⁻¹ *
      geometricDiagonal F r.D h))
    (ht' : r.transport t' = r.derivedImage
      (g' * (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ g')⁻¹ * geometricDiagonal F r.D h')) :
    ∃ ε : Lie.AffinePoints r.a.scTorus.toGrp K,
      r.transport (t⁻¹ * t' * (geometricDiagonal F r.a.scTorus.toGrp ε)⁻¹) =
        r.torusImage (w * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ w)⁻¹) := by
  obtain ⟨ε, hε⟩ := r.exists_transport_eq_of_isDiscrepancy hr hh hh'
  refine ⟨ε, ?_⟩
  have hσ : r.derivedImage (geometricDiagonal F r.D h) *
      r.torusImage (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ w) *
      (r.derivedImage (geometricDiagonal F r.D h))⁻¹ =
      r.derivedImage (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ g') * E *
        (r.derivedImage (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ g))⁻¹ := by
    rw [← r.conjugate_torusImage hr.2.1 hh, hw, map_mul, map_mul, map_inv, hE,
      r.conjugate_derivedImage, r.conjugate_derivedImage]
  have hc : r.torusImage w * r.transport t = r.transport t * r.torusImage w := by
    rw [r.transport_eq_torusImage]
    exact r.torusImage_commute _ _
  simp only [map_mul, map_inv] at ht ht' ⊢
  exact inv_mul_mul_inv_eq_of_conj hw hσ ht ht' hε hc

/-- A cocycle in the quotient coefficients lifted, through the transport, to the coboundary of a
point of the maximal torus is a torus variation. -/
theorem isTorusVariation_of_transport (hr : r.IsRegularElliptic) (w : OverAdeles F r.a.torus.toGrp)
    (z : TwistedConjugacy.Cocycle Γ (TorusAdeleQuotient F r.a.scTorus))
    (hz : IsLocallyConstant z.val)
    (hvar : ∀ σ : Γ, ∃ s : OverAdeles F r.a.scTorus.toGrp,
      r.transport s =
        r.torusImage (w * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ w)⁻¹) ∧
      QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range s = z.val σ) :
    IsTorusVariation r.a (lcClass z hz) := by
  have hinj : Function.Injective (GroupScheme.affinePointsTarget r.a.scTorus.toGrp
      (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B)) := by
    intro s₁ s₂ hs
    apply r.transport_injective hr.2.2.1
    rw [r.transport_eq_torusImage, r.transport_eq_torusImage, hs]
  have hvar' : ∀ σ : Γ, ∃ s : OverAdeles F r.a.scTorus.toGrp,
      GroupScheme.affinePointsTarget r.a.scTorus.toGrp
        (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B) s =
        w * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ w)⁻¹ ∧
      QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range s = z.val σ := by
    intro σ
    obtain ⟨s, hs, hzs⟩ := hvar σ
    exact ⟨s, r.torusImage_injective ((r.transport_eq_torusImage s).symm.trans hs), hzs⟩
  choose b hb hbz using hvar'
  have hb' : b = fun σ => Function.invFun (GroupScheme.affinePointsTarget r.a.scTorus.toGrp
      (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B))
        (w * (TensorGaloisPoint.conjugate F K (Adeles F) r.a.torus.toGrp σ w)⁻¹) := by
    funext σ
    rw [← hb σ]
    exact (Function.leftInverse_invFun hinj (b σ)).symm
  have : IsAffineHom r.G₀.X.hom := hr.1.isConnectedReductive.isAffineHom
  have : IsAffine r.G₀.X.left := isAffine_of_isAffineHom r.G₀.X.hom
  have : IsClosedImmersion r.a.inclusion.hom.hom.left := r.a.isMaximal.2.1
  have : IsAffine r.a.torus.toGrp.X.left := isAffine_of_isAffineHom r.a.inclusion.hom.hom.left
  have : LocallyOfFiniteType r.a.torus.toGrp.X.hom := by
    have : Smooth r.G₀.X.hom := hr.1.isConnectedReductive.smooth
    rw [← Over.w r.a.inclusion.hom.hom]
    infer_instance
  refine ⟨w, b, z, hz, ?_, fun σ τ => ?_, hb, hbz, rfl⟩
  · rw [hb']
    exact (TensorGaloisPoint.conjugate_isLocallyConstant F K (Adeles F) r.a.torus.toGrp w).comp
      (fun v => Function.invFun (GroupScheme.affinePointsTarget r.a.scTorus.toGrp
        (CommGroupScheme.groupHom r.a.scToTorus) (CommAlgCat.of F B)) (w * v⁻¹))
  · apply hinj
    rw [map_mul, ← conjugate_affinePointsTarget, hb, hb, hb, map_mul, map_inv,
      TensorGaloisPoint.conjugate_mul]
    group

/-- The forward half of the orbit criterion (Kottwitz 1986, proof of Theorem 6.6): the ratio of
the first classes of `γ` and of an adelic conjugate `k γ k⁻¹` is a torus variation. -/
theorem isTorusVariation_of_hasFirstClass (hr : r.IsRegularElliptic)
    {γA k : AdelicGroupPoints F G} {y y' : TorusAdeleH1 F r.a.scTorus}
    (hy : r.HasFirstClass γA y) (hy' : r.HasFirstClass (k * γA * k⁻¹) y') :
    IsTorusVariation r.a (y' / y) := by
  obtain ⟨g, z, hz, hg, rfl, hσ⟩ := hy
  obtain ⟨g', z', hz', hg', rfl, hσ'⟩ := hy'
  obtain ⟨w, hw⟩ := r.exists_torusImage_eq hr hg hg'
  have hz'' : IsLocallyConstant (mulCocycle z' (invCocycle z)).val := hz'.mul hz.inv
  have key := r.isTorusVariation_of_transport hr w (mulCocycle z' (invCocycle z)) hz''
    (fun σ => by
      obtain ⟨h, t, hh, ht, hzt⟩ := hσ σ
      obtain ⟨h', t', hh', ht', hzt'⟩ := hσ' σ
      obtain ⟨ε, hε⟩ := r.exists_transport_variation hr
        (fun τ => TensorGaloisPoint.conjugate_extend F K (Adeles F) G τ k) hw hh hh' ht ht'
      refine ⟨_, hε, ?_⟩
      have h1 : QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range
          (geometricDiagonal F r.a.scTorus.toGrp ε) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨ε, rfl⟩)
      rw [map_mul, map_mul, map_inv, map_inv, hzt, hzt', h1, inv_one, mul_one]
      exact mul_comm _ _)
  have hcl : lcClass (mulCocycle z' (invCocycle z)) hz'' = lcClass z' hz' / lcClass z hz := rfl
  rwa [hcl] at key

end RegularDatum

end Langlands.Stabilization.Elliptic
