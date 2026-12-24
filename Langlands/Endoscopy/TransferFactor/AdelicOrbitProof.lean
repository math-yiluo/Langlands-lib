import Langlands.Endoscopy.TransferFactor.AdelicOrbitStatement
import Mathlib.Tactic.Group

/-! # Comparison of single-torus adelic cocycles -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace OrbitProof

section Group
variable {D : Type*} [Group D]

private lemma commute_of_conj {a b x y t : D} (ha : a * x * a⁻¹ = t)
    (hb : b * y * b⁻¹ = t) {u : D} (hu : x = u * y * u⁻¹) :
    a * u * b⁻¹ * t = t * (a * u * b⁻¹) := by
  calc
    _ = a * u * b⁻¹ * (b * y * b⁻¹) := by rw [hb]
    _ = a * (u * y * u⁻¹) * a⁻¹ * (a * u * b⁻¹) := by group
    _ = _ := by rw [← hu, ha]

private lemma defect_mul {d : D} (hd : d ∈ Subgroup.center D)
    (a u v w b c : D) (he : d = u * v * w⁻¹) :
    a * u * b⁻¹ * (b * v * c⁻¹) = d * (a * w * c⁻¹) := by
  rw [← mul_assoc d, ← mul_assoc d, ← Subgroup.mem_center_iff.mp hd a, he]
  group

end Group

variable {F : Type} [Field F] [NumberField F]
    {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    {p : LiftedTwist F G G₀} {a : Maximal F G₀} {t : Lie.AffinePoints a.T.toGrp F}

local notation "K" => AlgebraicClosure F
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "σact" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)
private abbrev proj (p : LiftedTwist F G G₀) (a : Maximal F G₀) :=
  QuotientGroup.mk' (geometricDiagonal F (p.choice a).scTorus.toGrp).range

local notation "πQ" => proj p a

private lemma act_diag (G : GroupScheme (Spec (CommRingCat.of F))) (σ : Γ)
    (k : Lie.AffinePoints G K) : σact G σ (geometricDiagonal F G k) =
    geometricDiagonal F G (GaloisPoint.conjugate F K G σ k) := by
  change _ = geometricDiagonal F G (Lie.affineMap G σ.toAlgHom k)
  unfold geometricDiagonal TensorGaloisPoint.conjugate
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 1

private lemma act_cover (σ : Γ) (h : OverAdeles F p.cover) :
    p.coverMap (σact p.cover σ h) = σact G₀ σ (p.coverMap h) := by
  simp only [LiftedTwist.coverMap, TensorGaloisPoint.conjugate, Lie.affineMap_apply,
    GroupScheme.affinePointsTarget_apply, Category.assoc]

private lemma act_sc (σ : Γ) (z : OverAdeles F (p.choice a).scTorus.toGrp) :
    scOver p a (σact (p.choice a).scTorus.toGrp σ z) = σact p.cover σ (scOver p a z) := by
  simp only [scOver, TensorGaloisPoint.conjugate, Lie.affineMap_apply,
    GroupScheme.affinePointsTarget_apply, Category.assoc]

private lemma act_torus (σ : Γ) (z : OverAdeles F a.T.toGrp) :
    a.over (σact a.T.toGrp σ z) = σact G₀ σ (a.over z) := by
  simp only [Maximal.over, TensorGaloisPoint.conjugate, Lie.affineMap_apply,
    GroupScheme.affinePointsTarget_apply, Category.assoc]

private lemma over_sc (z : OverAdeles F (p.choice a).scTorus.toGrp) :
    a.over (torusMap (p.choice a).scToTorus B z) = p.coverMap (scOver p a z) := by
  have e : (p.choice a).scInclusion ≫ p.covering ≫ p.derivedInclusion =
      CommGroupScheme.groupHom (p.choice a).scToTorus ≫ a.i :=
    subgroupIntersection_condition (p.covering ≫ p.derivedInclusion) a.i
  simp only [Maximal.over, torusMap, LiftedTwist.coverMap, scOver,
    GroupScheme.affinePointsTarget_apply, Category.assoc]
  exact congrArg (fun f : (p.choice a).scTorus.toGrp ⟶ G₀ => z ≫ f.hom.hom) e.symm

private lemma defect_diagonal (p : LiftedTwist F G G₀) (σ τ : Γ) :
    p.defect σ τ ∈ (geometricDiagonal F p.cover).range := by
  unfold LiftedTwist.defect
  simp only [Function.comp_apply, act_diag]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩) (Subgroup.inv_mem _ ⟨_, rfl⟩)

private lemma cochain_mul (hp : IsAdelicTwist p) (h : OverAdeles F p.cover) (σ τ : Γ) :
    p.cochain h σ * σact p.cover σ (p.cochain h τ) = p.defect σ τ * p.cochain h (σ * τ) := by
  simp only [LiftedTwist.cochain, map_mul, map_inv, TensorGaloisPoint.conjugate_mul]
  exact defect_mul (hp.central σ τ) _ _ _ _ _ _ rfl

private lemma cochain_range (hp : IsAdelicTwist p) (hg : OrbitGeometry p a t)
    {δ : AdelicGroupPoints F G} {h : OverAdeles F p.cover} (hh : ConjugatesTo p a t δ h)
    (σ : Γ) : p.cochain h σ ∈ (scOver p a).range := by
  have hh' := congrArg (σact G₀ σ) hh
  unfold ConjugatesTo at hh
  simp only [map_mul, map_inv, act_diag, GaloisPoint.conjugate_extend] at hh'
  apply hg.preimage
  rw [LiftedTwist.cochain, map_mul, map_mul, map_inv, act_cover]
  exact commute_of_conj hh hh' (hp.realizes δ σ)

private lemma lift_cochain (hp : IsAdelicTwist p) (hg : OrbitGeometry p a t)
    {δ : AdelicGroupPoints F G} {h : OverAdeles F p.cover} (hh : ConjugatesTo p a t δ h) :
    ∃ c : Γ → OverAdeles F (p.choice a).scTorus.toGrp, IsLocallyConstant c ∧
      (∀ σ, scOver p a (c σ) = p.cochain h σ) ∧
      ∀ σ τ, scOver p a (c σ * σact (p.choice a).scTorus.toGrp σ (c τ)) = p.defect σ τ * scOver p a (c (σ * τ)) := by
  choose c hc using cochain_range hp hg hh
  have he : Function.invFun (scOver p a) ∘ p.cochain h = c := by
    funext σ
    rw [Function.comp_apply, ← hc σ, Function.leftInverse_invFun hg.scMono (c σ)]
  refine ⟨c, he ▸ (hp.continuous h).comp (Function.invFun (scOver p a)), hc, ?_⟩
  intro σ τ
  rw [map_mul, act_sc, hc, hc, hc, cochain_mul hp]

private lemma quotient_eq (hg : OrbitGeometry p a t) (x y : OverAdeles F (p.choice a).scTorus.toGrp)
    (he : scOver p a x * (scOver p a y)⁻¹ ∈ (geometricDiagonal F p.cover).range) :
    πQ x = πQ y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (hg.reflectsDiagonal _ (by rw [map_mul, map_inv]; exact he))

private lemma exists_mu (hp : IsAdelicTwist p) (hg : OrbitGeometry p a t)
    (δ : AdelicGroupPoints F G) (hi : IsAdelicImageAt p a t δ) : ∃ y, HasMuT p a t δ y := by
  obtain ⟨h, hh⟩ := hi
  obtain ⟨c, hl, hc, hm⟩ := lift_cochain hp hg hh
  have hz : ∀ σ τ, πQ (c (σ * τ)) = πQ (c σ) * σ • πQ (c τ) := by
    intro σ τ
    change _ = πQ (c σ) * πQ (σact (p.choice a).scTorus.toGrp σ (c τ))
    rw [← map_mul]
    symm
    apply quotient_eq hg
    rw [hm, mul_inv_cancel_right]
    exact defect_diagonal p σ τ
  let z : Cocycle Γ (TorusAdeleQuotient F (p.choice a).scTorus) := ⟨πQ ∘ c, hz⟩
  exact ⟨_, h, z, hl.comp πQ, hh, rfl, fun σ => ⟨c σ, hc σ, rfl⟩⟩

private lemma rational_mu (hp : IsAdelicTwist p) (hg : OrbitGeometry p a t)
    (δ : Lie.AffinePoints G F) (hi : IsAdelicImageAt p a t (diagonal F G δ)) :
    HasMuT p a t (diagonal F G δ) 1 := by
  obtain ⟨h, hh⟩ := hi
  obtain ⟨k, hk⟩ := hg.specialize δ h hh
  let z : Cocycle Γ (TorusAdeleQuotient F (p.choice a).scTorus) := ⟨1, fun σ τ => by simp⟩
  refine ⟨_, z, IsLocallyConstant.one, hk, rfl, fun σ => ?_⟩
  obtain ⟨u, hu⟩ := cochain_range hp hg hk σ
  refine ⟨u, hu, (QuotientGroup.eq_one_iff u).mpr (hg.reflectsDiagonal u ?_)⟩
  rw [hu, LiftedTwist.cochain, act_diag]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩) (Subgroup.inv_mem _ ⟨_, rfl⟩)

private lemma conjugate_image (hg : OrbitGeometry p a t) (δ x : AdelicGroupPoints F G)
    (hi : IsAdelicImageAt p a t δ) : IsAdelicImageAt p a t (x * δ * x⁻¹) := by
  obtain ⟨h, hh⟩ := hi
  apply hg.lift _ (p.coverMap h * (p.twistedPoint x)⁻¹)
  rw [map_mul, map_mul, map_inv]
  exact Eq.trans (by group : _ = p.coverMap h * p.twistedPoint δ * (p.coverMap h)⁻¹) hh

private lemma variation (hp : IsAdelicTwist p) (hg : OrbitGeometry p a t)
    (δ x : AdelicGroupPoints F G) (y y' : TorusAdeleH1 F (p.choice a).scTorus)
    (hy : HasMuT p a t δ y) (hy' : HasMuT p a t (x * δ * x⁻¹) y') :
    IsTorusVariation (p.choice a) (y' * y⁻¹) := by
  obtain ⟨h, z, hl, hh, rfl, hz⟩ := hy
  obtain ⟨k, z', hl', hk, rfl, hz'⟩ := hy'
  have hx : p.twistedPoint (x * δ * x⁻¹) = p.twistedPoint x * p.twistedPoint δ *
      (p.twistedPoint x)⁻¹ := by rw [map_mul, map_mul, map_inv]
  obtain ⟨q, hq⟩ := hg.centralizer _ (commute_of_conj hk hh hx)
  obtain ⟨c, hc, hco, hm⟩ := lift_cochain hp hg hh
  obtain ⟨c', hc', hco', hm'⟩ := lift_cochain hp hg hk
  let b := fun σ => c' σ * (c σ)⁻¹
  refine ⟨q, b, mulCocycle z' (invCocycle z), hl'.mul hl.inv, hc'.mul hc.inv, ?_, ?_, ?_, rfl⟩
  · intro σ τ
    dsimp only [b]
    rw [map_mul, map_inv, mul_mul_mul_comm, ← mul_inv]
    apply hg.scMono
    rw [map_mul, map_inv, map_mul, map_inv, hm', hm]
    rw [← Subgroup.mem_center_iff.mp (hp.central σ τ) (scOver p a (c' (σ * τ))),
      ← Subgroup.mem_center_iff.mp (hp.central σ τ) (scOver p a (c (σ * τ)))]
    group
  · intro σ
    change torusMap (p.choice a).scToTorus B (b σ) = q * (σact a.T.toGrp σ q)⁻¹
    have he : torusMap (p.choice a).scToTorus B (c' σ) =
        q * torusMap (p.choice a).scToTorus B (c σ) * (σact a.T.toGrp σ q)⁻¹ := by
      apply hg.mono
      rw [over_sc, map_mul a.over, map_mul a.over, over_sc, map_inv a.over, act_torus,
        hq, hco', hco]
      simp only [LiftedTwist.cochain, map_mul, map_inv, act_cover]
      have re := hp.realizes x σ
      dsimp only at re
      conv_rhs => lhs; rw [re]
      group
    dsimp only [b]
    rw [map_mul, map_inv, he, mul_right_comm, mul_inv_cancel_right]
  · intro σ
    obtain ⟨u, hu, hu'⟩ := hz σ
    obtain ⟨v, hv, hv'⟩ := hz' σ
    have eq : c σ = u := hg.scMono ((hco σ).trans hu.symm)
    have eq' : c' σ = v := hg.scMono ((hco' σ).trans hv.symm)
    change πQ (c' σ * (c σ)⁻¹) = z'.val σ * (z.val σ)⁻¹
    rw [eq, eq', map_mul, map_inv]
    exact congrArg₂ (· * ·) hv' (congrArg Inv.inv hu')

private lemma transport (hp : IsAdelicTwist p)
    (b : Maximal F G₀) (t' : Lie.AffinePoints b.T.toGrp F) (hb : OrbitGeometry p b t')
    (r : OrbitTransport p a t b t') (δ : AdelicGroupPoints F G)
    (y : TorusAdeleH1 F (p.choice a).scTorus) (hy : HasMuT p a t δ y) :
    HasMuT p b t' δ (mapAdeleH1 r.e.hom y) := by
  obtain ⟨h, z, hl, hh, rfl, hz⟩ := hy
  let k := geometricDiagonal F p.cover r.k
  have hkh : ConjugatesTo p b t' δ (k * h) := by
    change p.coverMap (k * h) * p.twistedPoint δ * (p.coverMap (k * h))⁻¹ = b.target t'
    rw [map_mul]
    calc
      _ = p.coverMap k * (p.coverMap h * p.twistedPoint δ * (p.coverMap h)⁻¹) *
          (p.coverMap k)⁻¹ := by group
      _ = _ := by rw [hh]; exact r.conjugate
  refine ⟨k * h, mapCocycle (mapAdeleQuotient r.e.hom) (mapAdeleQuotient_smul r.e.hom) z,
    hl.comp _, hkh, rfl, fun σ => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hz σ
  obtain ⟨v, hv⟩ := cochain_range hp hb hkh σ
  refine ⟨v, hv, ?_⟩
  change proj p b v = mapAdeleQuotient r.e.hom (z.val σ)
  rw [← hu']
  change proj p b v = proj p b (torusMap r.e.hom B u)
  have htr : scOver p b (torusMap r.e.hom B u) = k * p.cochain h σ * k⁻¹ := by
    rw [← hu]
    exact r.transport u
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply hb.reflectsDiagonal
  rw [map_mul, map_inv, hv, htr, LiftedTwist.cochain, LiftedTwist.cochain, map_mul]
  have e : (k * h * geometricDiagonal F p.cover (p.u σ) *
      (σact p.cover σ k * σact p.cover σ h)⁻¹)⁻¹ *
      (k * (h * geometricDiagonal F p.cover (p.u σ) * (σact p.cover σ h)⁻¹) * k⁻¹) =
      σact p.cover σ k * k⁻¹ := by group
  rw [e]
  unfold k
  rw [act_diag]
  exact Subgroup.mul_mem _ ⟨_, rfl⟩ (Subgroup.inv_mem _ ⟨_, rfl⟩)

end OrbitProof

open OrbitProof in
/-- The single-torus cocycle comparison used in LS Lemma 6.3.B. -/
theorem adelicOrbit : AdelicOrbitStatement := by
  intro F _ _ G G₀ p hp a t hg
  exact ⟨exists_mu hp hg, rational_mu hp hg, conjugate_image hg, variation hp hg, transport hp⟩

end Langlands.Endoscopy.TransferFactor.Global
