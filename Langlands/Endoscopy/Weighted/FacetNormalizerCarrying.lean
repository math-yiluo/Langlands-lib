import Langlands.Endoscopy.Weighted.FacetCellCoveringReduction
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Lie.ScalarExtension
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.Endoscopy.Weighted.FacetSplitApartmentProof
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetSubsystemMotion
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof

/-! # Motion of a special compact normalizer on the fixed apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace NormalizerCarrying

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v₀ v v' : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "𝔤" => Additive (lieKernel C.G K)

attribute [local instance] rootsFinite

section Bounds

/-- Relative to a single apartment cocharacter, toral vectors have weight zero
and each absolute root line has the indicated integral weight. -/
private def Diagonal (C : Chart R P) (z : ℤ → K) (ξ : D.X →ₗ[ℤ] ℤ)
    (L : Module.End K (Additive (lieKernel C.G K))) : Prop :=
  ∀ X : Additive (lieKernel C.G K), C.expand.symm (L X) =
    (z 0 • (C.expand.symm X).1, fun a : R => z (ξ (D.datum.root a)) * (C.expand.symm X).2 a)

variable {ξ ξ' : D.X →ₗ[ℤ] ℤ}

private theorem diagonal_of_inApartment {z : ℤ → K}
    {ψ : (GmF).toGrp ⟶ C.G} (hψ : C.InApartment ψ ξ)
    (s : Lie.AffinePoints (GmF).toGrp K)
    (hz : ∀ j, (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) j) s : K) = z j)
    (hz₀ : z 0 = 1) :
    Diagonal C z ξ (adjoint C.G K (s ≫ ψ.hom.hom)) := by
  obtain ⟨b, hb, hχ⟩ := hψ s
  intro X
  obtain ⟨⟨H, y⟩, rfl⟩ := C.expand.surjective X
  rw [hb, C.adjoint_point_expand, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    hz₀, one_smul]
  simp only [hχ, hz]

/-- On an eigenvector of weight `j` the base depth is shifted by `δ * j`. -/
private theorem bound_eigen {z : ℤ → K} {L : Module.End K 𝔤}
    (hz : Function.Injective z) (hL : Diagonal C z ξ L)
    {δ : ℚ} (hv : ∀ a : R, v (D.datum.root a) =
      v₀ (D.datum.root a) + δ * ξ (D.datum.root a))
    {X : 𝔤} {j : ℤ} (hX : L X = z j • X) (d : ℚ) :
    C.splitBound v d X ↔ C.splitBound v₀ (d - δ * j) X := by
  have he := hL X
  rw [hX, map_smul] at he
  unfold Chart.splitBound
  apply and_congr
  · apply forall_congr'
    intro χ
    by_cases hj : j = 0
    · simp [hj]
    have e : z j * (C.expand.symm X).1 χ = z 0 * (C.expand.symm X).1 χ :=
      congrArg (fun p : ToralPoint D K × (R → K) => p.1 χ) he
    have h0 : (C.expand.symm X).1 χ = 0 := by
      by_contra h
      exact hj (hz (mul_right_cancel₀ h e))
    simp [h0, AddValuation.map_zero]
  · apply forall_congr'
    intro a
    by_cases hj : j = ξ (D.datum.root a)
    · have e : rootDepth v d a = rootDepth v₀ (d - δ * j) a := by
        unfold rootDepth
        rw [hv, hj]
        ring
      rw [e]
    have e : z j * (C.expand.symm X).2 a =
        z (ξ (D.datum.root a)) * (C.expand.symm X).2 a :=
      congrArg (fun p : ToralPoint D K × (R → K) => p.2 a) he
    have h0 : (C.expand.symm X).2 a = 0 := by
      by_contra h
      exact hj (hz (mul_right_cancel₀ h e))
    simp [h0, AddValuation.map_zero]

/-- An intertwiner preserving every base bound transports the bounds at the two
translated positions. Apply the depth shift separately to the torus and each root. -/
private theorem bound_map {z : ℤ → K} {L L' : Module.End K 𝔤}
    (hz : Function.Injective z) (hL : Diagonal C z ξ L)
    (hL' : Diagonal C z ξ' L') (f : Module.End K 𝔤) (hf : ∀ X : 𝔤, L' (f X) = f (L X))
    (hbase : ∀ d X, C.splitBound v₀ d X → C.splitBound v₀ d (f X))
    {δ : ℚ} (hv : ∀ a : R, v (D.datum.root a) =
      v₀ (D.datum.root a) + δ * ξ (D.datum.root a))
    (hv' : ∀ a : R, v' (D.datum.root a) = v₀ (D.datum.root a) + δ * ξ' (D.datum.root a))
    (d : ℚ) (X : 𝔤) (hX : C.splitBound v d X) : C.splitBound v' d (f X) := by
  classical
  have aux (j : ℤ) (Y : 𝔤) (hY : L Y = z j • Y) (h : C.splitBound v d Y) :
      C.splitBound v' d (f Y) := by
    have e : L' (f Y) = z j • f Y := by rw [hf, hY, map_smul]
    exact (bound_eigen hz hL' hv' e d).mpr (hbase _ _ ((bound_eigen hz hL hv hY d).mp h))
  obtain ⟨⟨H, y⟩, rfl⟩ := C.expand.surjective X
  rw [Chart.splitBound, LinearEquiv.symm_apply_apply] at hX
  have hsum : C.expand (H, y) = C.expand (H, 0) + ∑ a : R, y a • C.root a := by
    rw [show ∑ a : R, y a • C.root a = C.expand (0, y) from (C.roots y).symm, ← map_add]
    simp
  rw [hsum, map_add, map_sum]
  apply C.splitBound_add_vectors
  · apply aux 0
    · apply C.expand.symm.injective
      rw [hL _, map_smul, LinearEquiv.symm_apply_apply]
      simp
      rfl
    · rw [Chart.splitBound, LinearEquiv.symm_apply_apply]
      exact ⟨hX.1, fun _ => by simp [AddValuation.map_zero]⟩
  · refine C.splitBound_sum Finset.univ (fun a : R => f (y a • C.root a)) fun a _ =>
      aux (ξ (D.datum.root a)) (y a • C.root a) ?_
        ((C.splitBound_smul_root_iff v d (y a) a).mpr (hX.2 a))
    have he : L (C.root a) = z (ξ (D.datum.root a)) • C.root a := by
      apply C.expand.symm.injective
      rw [hL _, map_smul, Denominator.expand_symm_root]
      refine Prod.ext (by simp) (funext fun b => ?_)
      by_cases hb : b = a
      · subst b
        rfl
      · simp [Pi.single_eq_of_ne hb]
    rw [map_smul, he, smul_comm]

/-- Apply the intertwining argument in both directions at the same base point. -/
private theorem bounds_of_conjugate {n : rationalPoints C.G} (hn : C.Fixes v₀ n)
    {ψ ψ' : (GmF).toGrp ⟶ C.G} (hψ : C.InApartment ψ ξ) (hψ' : C.InApartment ψ' ξ')
    (hconj : ψ ≫ (C.G.innerIso n).hom = ψ')
    {δ : ℚ} (hv : ∀ a : R, v (D.datum.root a) = v₀ (D.datum.root a) + δ * ξ (D.datum.root a))
    (hv' : ∀ a : R, v' (D.datum.root a) = v₀ (D.datum.root a) + δ * ξ' (D.datum.root a)) :
    C.CarriesBounds v v' n := by
  let c : Kˣ := Units.map (algebraMap F K).toMonoidHom (ClassFieldTheory.Local.localUniformizer F)
  let z : ℤ → K := fun j => (c ^ j : Kˣ)
  have hz : Function.Injective z := fun _ _ h =>
    injective_zpow_iff_not_isOfFinOrder.mpr
      (Chart.not_isOfFinOrder_uniformizer (F := F)) (Units.ext h)
  have hz₀ : z 0 = 1 := by simp [z]
  let s : Lie.AffinePoints (GmF).toGrp K :=
    (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F K))).hom).symm c
  have hs (j : ℤ) : (Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) j) s : K) = z j := by
    rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    exact congrArg (fun u : Kˣ => ((u ^ j : Kˣ) : K)) (MulEquiv.apply_symm_apply _ c)
  let L := adjoint C.G K (s ≫ ψ.hom.hom)
  let L' := adjoint C.G K (s ≫ ψ'.hom.hom)
  have hL : Diagonal C z ξ L := diagonal_of_inApartment hψ s hs hz₀
  have hL' : Diagonal C z ξ' L' := diagonal_of_inApartment hψ' s hs hz₀
  have hcoeff : AffineWeil.sectionsCoeffEquiv F C.G n = C.G.constantPoint n _ := by
    change (ringTestSelfIso F).hom ≫ n = _
    unfold constantPoint
    congr 1
    apply Over.OverMorphism.ext
    change 𝟙 _ = Spec.map (𝟙 (CommRingCat.of F))
    simp
  have hgeo : C.geometricAdjoint n = adjoint C.G K
      (C.G.constantPoint n ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)))) := by
    change adjoint C.G K (Lie.affineMap C.G (Algebra.ofId F K)
      (AffineWeil.sectionsCoeffEquiv F C.G n)) = _
    rw [hcoeff, Lie.affineMap_apply, constantPoint_naturality]
  have hf (X : 𝔤) : L' (C.geometricAdjoint n X) = C.geometricAdjoint n (L X) := by
    dsimp only [L', L]
    rw [← hconj, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, hgeo,
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have hinv (X : 𝔤) : C.geometricAdjoint n⁻¹ (C.geometricAdjoint n X) = X := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hinv' (X : 𝔤) : C.geometricAdjoint n (C.geometricAdjoint n⁻¹ X) = X := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hg (X : 𝔤) : L (C.geometricAdjoint n⁻¹ X) = C.geometricAdjoint n⁻¹ (L' X) := by
    have h := congrArg (C.geometricAdjoint n⁻¹) (hf (C.geometricAdjoint n⁻¹ X))
    rw [hinv', hinv] at h
    exact h.symm
  have hb := ((C.fixes_iff _ _).mp hn).2
  intro d X
  change C.splitBound v' d (C.geometricAdjoint n X) ↔ C.splitBound v d X
  refine ⟨fun h => ?_, bound_map hz hL hL' (C.geometricAdjoint n) hf
    (fun e Y => (hb e Y).mpr) hv hv' d X⟩
  have hbase (e : ℚ) (Y : 𝔤) (hY : C.splitBound v₀ e Y) :
      C.splitBound v₀ e (C.geometricAdjoint n⁻¹ Y) :=
    (hb e _).mp (by rw [hinv']; exact hY)
  simpa only [hinv] using bound_map hz hL' hL (C.geometricAdjoint n⁻¹) hg hbase hv' hv d
    (C.geometricAdjoint n X) h

end Bounds

/-- Averaging a difference of positions retains its values on roots. -/
private theorem averaged_difference (ht : C.Realizes t) (hv₀ : t.Position v₀)
    (hv : t.Position v) :
    ∃ l : ToralPoint D ℚ, (∀ τ χ, l (t.weight τ χ) = l χ) ∧
      ∀ a : R, l (D.datum.root a) = (v - v₀) (D.datum.root a) := by
  classical
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let := Fintype.ofFinite H
  let l : ToralPoint D ℚ := (Fintype.card H : ℚ)⁻¹ • ∑ g : H, (v - v₀).comp g.val.toLinearMap
  have hl (χ : D.X) : l χ = (Fintype.card H : ℚ)⁻¹ * ∑ g : H, (v - v₀) (g.val χ) := by
    simp [l, LinearMap.sum_apply]
  refine ⟨l, fun τ χ => ?_, fun a => ?_⟩
  · have hmem : t.weight τ ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩
    rw [hl, hl]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight (⟨t.weight τ, hmem⟩ : H))
      (fun g : H => (v - v₀) (g.val χ))
  · have he (g : H) : (v - v₀) (g.val (D.datum.root a)) = (v - v₀) (D.datum.root a) := by
      have hg : g.val ∈ (H : Set (D.X ≃ₗ[ℤ] D.X)) := g.property
      rw [hH] at hg
      obtain ⟨τ, hτ⟩ := hg
      rw [← hτ, t.root, LinearMap.sub_apply, LinearMap.sub_apply]
      linarith only [hv τ a, hv₀ τ a]
    rw [hl]
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [inv_mul_cancel_left₀ hcard]

/-- For a functional prime-integral on the roots, every Weyl displacement is
prime-integral on *all* characters. -/
private theorem tame_difference {p : ℕ} (hp : p.Prime) {l : ToralPoint D ℚ}
    (hl : ∀ a : R, ¬ p ∣ (l (D.datum.root a)).den)
    {b : D.X ≃ₗ[ℤ] D.X} (hb : b ∈ leviWeyl D R) : ∀ χ, ¬ p ∣ (l (b χ) - l χ).den := by
  induction hb using Subgroup.closure_induction with
  | mem b hb =>
    obtain ⟨a, ha, rfl⟩ := hb
    intro χ
    rw [RootPairing.reflection_apply, map_sub, map_smul, zsmul_eq_mul, sub_right_comm, sub_self]
    exact primeDen_sub hp (by simpa using hp.not_dvd_one)
      (primeDen_mul hp (by simpa using hp.not_dvd_one) (hl ⟨a, ha⟩))
  | one => intro χ; simpa using hp.not_dvd_one
  | mul a b _ _ ha hb =>
    intro χ
    rw [LinearEquiv.mul_apply, ← sub_add_sub_cancel (l (a (b χ))) (l (b χ)) (l χ)]
    exact primeDen_add hp (ha _) (hb _)
  | inv a _ ha =>
    intro χ
    have h := primeDen_sub hp (a := 0) (by simpa using hp.not_dvd_one) (ha (a.symm χ))
    change ¬ p ∣ (l (a.symm χ) - l χ).den
    simpa only [LinearEquiv.apply_symm_apply, zero_sub, neg_sub] using h

private theorem fixes_character (C : Chart R P) {b : D.X ≃ₗ[ℤ] D.X}
    (hb : b ∈ leviWeyl D R) (χ : rationalCharacters C.G) :
    b (LeviHeight.restrict C.p C.L χ) = LeviHeight.restrict C.p C.L χ := by
  induction hb using Subgroup.closure_induction with
  | mem b hb =>
    obtain ⟨a, ha, rfl⟩ := hb
    exact C.reflection_character ⟨a, ha⟩ χ
  | one => rfl
  | mul a b _ _ ha hb => exact (congrArg a hb).trans ha
  | inv a _ ha => exact a.symm_apply_eq.mpr ha.symm

/-- An invariant rational functional and its transform by the normalizer are
a common rational multiple of two conjugate apartment cocharacters. -/
private theorem conjugate_directions (ht : C.Realizes t)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {a : T.toGrp ⟶ C.G} (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    {n : rationalPoints C.G}
    (hn : n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G)))
    {l : ToralPoint D ℚ} (hl : ∀ τ χ, l (t.weight τ χ) = l χ) :
    ∃ b ∈ leviWeyl D R, ∃ (δ : ℚ) (ξ ξ' : D.X →ₗ[ℤ] ℤ) (ψ : (GmF).toGrp ⟶ C.G),
      C.InApartment ψ ξ ∧ C.InApartment (ψ ≫ (C.G.innerIso n).hom) ξ' ∧
      (∀ χ, l χ = δ * ξ χ) ∧ ∀ χ, l (b χ) = δ * ξ' χ := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have hnN : n ∈ normalizerPoints a := by
    rw [(normalizerPointsInfiniteField F C.G C.redG T a ha.isSplitSubtorus).1]
    exact hn
  obtain ⟨σ, hσ⟩ := hnN
  obtain ⟨b, hb, hres⟩ := C.exists_leviWeyl_restrict ha hs hσ.inv
  have hres' (χ : D.X) : C.restrict ha hs (b χ) = σ.hom ≫ C.restrict ha hs χ := hres χ
  obtain ⟨M, hM, ξ, hξ⟩ := SpecialTame.exists_int_multiple l
  have hfix (τ : TameOperator k) (χ : D.X) : ξ (t.weight τ χ) = ξ χ := by
    have h := hξ (t.weight τ χ)
    rw [hl, ← hξ χ] at h
    exact_mod_cast h
  obtain ⟨ψ, hψ⟩ := ht.exists_inApartment ξ hfix
  obtain ⟨ν, hν⟩ := hψ.exists_cocharacter ha hs
  let ξ' := latticeCopairing T (C.restrict ha hs) (ν ≫ σ.hom)
  have hξ' (χ : D.X) : ξ' χ = ξ (b χ) := by
    rw [← hν]
    simp only [ξ', latticeCopairing_apply, hres', latticePairing_apply, Category.assoc]
  have he (χ : D.X) : l χ = (M : ℚ)⁻¹ * ξ χ := by
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [hξ, inv_mul_cancel_left₀ hne]
  refine ⟨b, hb, (M : ℚ)⁻¹, ξ, ξ', CommGroupScheme.groupHom ν ≫ a, ?_, ?_, he, fun χ => ?_⟩
  · rw [← hν]
    exact C.inApartment_restrict ha hs ν
  · unfold IsNormalizingPoint at hσ
    rw [Category.assoc, hσ, ← Category.assoc]
    exact C.inApartment_restrict ha hs (ν ≫ σ.hom)
  · rw [hξ', ← he]

section Enclosing

variable {R₀ S : Set D.I} {E : Chart R₀ P} {h : R ⊆ R₀} {j : C.G ⟶ E.G}
  {T H : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
  {a₀ : T.toGrp ⟶ E.G} {a : H.toGrp ⟶ C.G}

/-- The common Levi has the same dimension in either chart. The parabolic
cocharacter realizes it as a centralizer in the enclosing group. -/
private theorem centralizer_le_range (hj : E.Restricts C h j)
    {M M₀ : Chart S P} {s : S ⊆ R} {s₀ : S ⊆ R₀} {i : M.G ⟶ C.G} {i₀ : M₀.G ⟶ E.G}
    (hi : C.Restricts M s i) (hi₀ : E.Restricts M₀ s₀ i₀)
    {Bm : IntegralModel ↥𝒪[F] F E.G} (Q : LocalParabolic Bm i₀)
    (ha₀ : IsMaximalSplitTorus a₀)
    (hs₀ : ∀ x : GeometricLie.Points K T.toGrp, ∃ b, x ≫ a₀.hom.hom = E.point b) :
    torusCentralizer a₀ ≤ SubgroupFunctor.range j := by
  obtain ⟨ν, w, hν, -, hc⟩ := hi₀.exists_direction Q
  obtain ⟨p, hp⟩ := ha₀.exists_factor_of_commute isSplitTorus_gm ν (hν.commute_special ha₀ hs₀)
  have hz := torusCentralizer_le_dynamicCentralizer a₀ p
  rw [hp, hc] at hz
  have hij := hj.trans hi
  have hle : SubgroupFunctor.range (i ≫ j) ≤ SubgroupFunctor.range i₀ := by
    rw [← hc]
    apply hij.le_centralizer hν
    intro b
    exact (hi₀.pairing_eq_zero_iff hν hc ⟨b.val, s₀ b.property⟩).mpr b.property
  have rep : (SubgroupFunctor.range i₀).IsRepresentedBy i₀ := ⟨hi₀.closed.mono_overHom, rfl⟩
  let f := rep.factorHom (i ≫ j) hle
  have hf : f ≫ i₀ = i ≫ j := rep.factorHom_comp (i ≫ j) hle
  have hcl : IsClosedSubgroup f := IsClosedSubgroup.of_comp hi₀.closed (by rw [hf]; exact hij.closed)
  have hd : Lie.dimension M.G = Lie.dimension M₀.G := by
    have he := (M.expand.symm.trans M₀.expand).finrank_eq
    rw [← (Lie.kernelScalarExtension M.G K).finrank_eq,
      ← (Lie.kernelScalarExtension M₀.G K).finrank_eq, Module.finrank_baseChange,
      Module.finrank_baseChange] at he
    exact he
  have : ConnectedSpace M₀.G.X.left := M₀.redG.connectedSpace
  have : IsIso f := by
    by_contra hproper
    exact (Lie.dimension_lt_of_proper_closedSubgroup f hcl hproper).ne hd
  have he : (inv f ≫ i) ≫ j = i₀ := by rw [Category.assoc, ← hf, IsIso.inv_hom_id_assoc]
  refine hz.trans ?_
  rw [← he]
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_range.mpr ⟨y ≫ (inv f ≫ i).hom.hom, by
    simp only [Grp.comp_hom_hom, Category.assoc]⟩

/-- Identify the two split tori by lifting the enclosing one and checking
commutation inside the geometric chart torus. -/
private theorem identify (hj : E.Restricts C h j)
    (ha : IsMaximalSplitTorus a)
    (hs : ∀ x : GeometricLie.Points K H.toGrp, ∃ b, x ≫ a.hom.hom = C.point b)
    (ha₀ : IsMaximalSplitTorus a₀)
    (hs₀ : ∀ x : GeometricLie.Points K T.toGrp, ∃ b, x ≫ a₀.hom.hom = E.point b)
    (hz : torusCentralizer a₀ ≤ SubgroupFunctor.range j) :
    ∃ e : T.toGrp ≅ H.toGrp, e.hom ≫ a ≫ j = a₀ := by
  obtain ⟨b, hb, hbj⟩ := ha₀.1.factorInClosedSubgroup hj.closed ((range_le_torusCentralizer a₀).trans hz)
  have hbs : ∀ x : GeometricLie.Points K T.toGrp, ∃ c, x ≫ b.hom.hom = C.point c := by
    have : Mono j.hom.hom := hj.closed.mono_overHom
    intro x
    obtain ⟨z, hx⟩ := hs₀ x
    obtain ⟨c, hc, -⟩ := hj.torus z
    refine ⟨c, (cancel_mono j.hom.hom).mp ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hbj, hx, hc]
  have hcomm (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T.toGrp.X) (y : U ⟶ H.toGrp.X) :
      Commute (x ≫ b.hom.hom) (y ≫ a.hom.hom) := by
    let := GaloisCocharacterDescent.faithful_algebraPullback F K
    obtain ⟨d, hd⟩ := C.exists_torusFactor b hb.1 hbs
    have e₁ : (Over.pullback (algebraBaseMap F K)).map (x ≫ b.hom.hom) =
        ((Over.pullback (algebraBaseMap F K)).map x ≫ d.hom.hom) ≫ C.torusIncl.hom.hom := by
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (fun q => (Over.pullback (algebraBaseMap F K)).map x ≫ q.hom.hom) hd.symm
    have e₂ : (Over.pullback (algebraBaseMap F K)).map (y ≫ a.hom.hom) =
        ((Over.pullback (algebraBaseMap F K)).map y ≫ (C.torusFactorHom ha hs).hom.hom) ≫
          C.torusIncl.hom.hom := by
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (fun q => (Over.pullback (algebraBaseMap F K)).map y ≫ q.hom.hom)
        (C.torusFactorHom_comp ha hs).symm
    apply (Over.pullback (algebraBaseMap F K)).map_injective
    rw [Functor.map_mul, Functor.map_mul, e₁, e₂]
    exact (Chart.commute_comp_hom C.torusIncl _ _).eq
  obtain ⟨f, hf⟩ := ha.exists_factor_of_commute hb.1 b hcomm
  have he : f ≫ a ≫ j = a₀ := by rw [← Category.assoc, hf, hbj]
  have : IsIso f := ha₀.2 H (a ≫ j) (ha.1.comp hj.closed) f he
  exact ⟨asIso f, he⟩

/-- Lift an enclosing special representative. Its conjugation agrees with the
original conjugation on every apartment cocharacter in the smaller group. -/
private theorem representative (hj : E.Restricts C h j)
    {M M₀ : Chart S P} {s : S ⊆ R} {s₀ : S ⊆ R₀} {i : M.G ⟶ C.G} {i₀ : M₀.G ⟶ E.G}
    (hi : C.Restricts M s i) (hi₀ : E.Restricts M₀ s₀ i₀)
    {Bm : IntegralModel ↥𝒪[F] F E.G} (Q : LocalParabolic Bm i₀)
    (hsp : E.Special v₀) (ha : IsMaximalSplitTorus a)
    (hs : ∀ x : GeometricLie.Points K H.toGrp, ∃ b, x ≫ a.hom.hom = C.point b)
    {n : rationalPoints C.G}
    (hn : n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G))) :
    ∃ g : rationalPoints C.G, E.Fixes v₀ (rationalPoints.map j g) ∧
      ∀ {ψ : (GmF).toGrp ⟶ C.G} {ξ : D.X →ₗ[ℤ] ℤ}, C.InApartment ψ ξ →
        (ψ ≫ j) ≫ (E.G.innerIso (rationalPoints.map j g)).hom = (ψ ≫ (C.G.innerIso n).hom) ≫ j := by
  obtain ⟨T₀, hT₀, a', ha', hs', hnorm⟩ := hsp
  have hz := centralizer_le_range hj hi hi₀ Q ha' hs'
  obtain ⟨e, he⟩ := identify hj ha hs ha' hs' hz
  let J := rationalPoints.map j
  have hR : (rationalPoints.map a').range = (rationalPoints.map a).range.map J := by
    have eq : SubgroupFunctor.range a' = SubgroupFunctor.range (a ≫ j) := by
      rw [← he, SubgroupFunctor.range_iso_comp]
    trans (rationalPoints.map (a ≫ j)).range
    · exact congrArg (fun q : SubgroupFunctor E.G => q.carrier (Over.mk (𝟙 _))) eq
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, by simp only [J, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, by simp only [J, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]⟩
  have hm : J n ∈ Subgroup.normalizer ((rationalPoints.map a').range : Set (rationalPoints E.G)) := by
    rw [hR]
    exact Subgroup.le_normalizer_map J ⟨n, hn, rfl⟩
  obtain ⟨g₀, -, hg₀, hact⟩ := hnorm _ hm
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have hc : (J n)⁻¹ * g₀ ∈ centralizerPoints a' := by
    rw [(normalizerPointsInfiniteField F E.G E.redG T₀ a' ha'.1).2, Subgroup.mem_centralizer_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    change rationalPoints.map a' y * ((J n)⁻¹ * g₀) = (J n)⁻¹ * g₀ * rationalPoints.map a' y
    calc
      _ = (J n)⁻¹ * (J n * rationalPoints.map a' y * (J n)⁻¹) * g₀ := by group
      _ = _ := by rw [hact y]; group
  obtain ⟨z, hzj⟩ := SubgroupFunctor.mem_range.mp (hz _ (centralizerPoints_le_torusCentralizer a' hc))
  change J z = (J n)⁻¹ * g₀ at hzj
  have hg : J (n * z) = g₀ := by rw [map_mul, hzj, mul_inv_cancel_left]
  refine ⟨n * z, ?_, ?_⟩
  · change E.Fixes v₀ (J (n * z))
    rwa [hg]
  intro ψ ξ hψ
  have hψ' := hj.inApartment_comp hψ
  obtain ⟨p, hp⟩ := ha'.exists_factor_of_commute isSplitTorus_gm (ψ ≫ j) (hψ'.commute_special ha' hs')
  have heq : (ψ ≫ j) ≫ (E.G.innerIso (J z)).hom = ψ ≫ j := by
    rw [← hp, Category.assoc, hzj, (mem_centralizerPoints a').mp hc]
  change (ψ ≫ j) ≫ (E.G.innerIso (J (n * z))).hom = _
  rw [map_mul, innerIso_mul_hom, ← Category.assoc, heq, Category.assoc, Category.assoc,
    innerIso_hom_comp]
  rfl

end Enclosing
end NormalizerCarrying

open NormalizerCarrying in
/-- Simultaneous carrying by a representative of the same vertex coset. -/
theorem normalizerCarryingStatement : NormalizerCarryingStatement.{i,x,y,r,u,w} := by
  intro D I R R₀ S k _ _ F _ _ _ _ A B P V _ _ _ e W t₀ t v₀ v N hp hr _ h₀v₀ h₀v _ hv₀ hv
    Y Y₀ Z Z₀ U₀ U i H hH a ha hs n hn hnK
  have hn₀ := (Y.base.points n).mp hnK
  obtain ⟨g, hg₀, hg⟩ := representative i.restricts Y.levi Y₀.levi (Y₀.parabolics.chart 0)
    Y₀.base.special ha hs hn
  obtain ⟨l, hl₀, hrts⟩ := averaged_difference Y₀.realizes h₀v₀ h₀v
  have hl (τ : TameOperator k) (χ : D.X) : l (t.weight τ χ) = l χ := by
    rw [i.transport.weight, hl₀]
  obtain ⟨b, hb, δ, ξ, ξ', ψ, hψ, hψ', he, he'⟩ := conjugate_directions Y.realizes ha hs hn hl
  let c : ToralPoint D ℚ := l.comp b.toLinearMap - l
  have hc (χ : D.X) : c χ = l (b χ) - l χ := rfl
  have hcfix (τ : TameOperator k) (χ : D.X) : c (t.weight τ χ) = c χ := by
    rw [hc, hc, hl, he', he', Chart.InApartment.weight_transport Y.realizes hψ']
  have hV (j : R₀) : v (D.datum.root j) = v₀ (D.datum.root j) + δ * ξ (D.datum.root j) := by
    rw [← he, hrts, LinearMap.sub_apply]
    abel
  have hV' (j : R₀) : (v + c) (D.datum.root j) = v₀ (D.datum.root j) + δ * ξ' (D.datum.root j) := by
    rw [LinearMap.add_apply, hc, ← he', hrts, LinearMap.sub_apply]
    abel
  have hheight (m : rationalPoints Y.C.G) (hm : Y.C.Fixes v₀ m) (χ : rationalCharacters Y.C.G) :
      valuationHeight Y.C.G m χ = ((v + c - v) (LeviHeight.restrict Y.C.p Y.C.L χ) : ℚ) := by
    rw [hm.1, add_sub_cancel_left, hc, fixes_character Y.C hb, sub_self]
    simp
  have hncarry : Y.C.Carries v (v + c) n :=
    ⟨hheight n hn₀, bounds_of_conjugate (δ := δ) hn₀ hψ hψ' rfl
      (fun j => hV (Set.inclusion i.sub j)) (fun j => hV' (Set.inclusion i.sub j))⟩
  have hbounds := bounds_of_conjugate (δ := δ) hg₀ (i.restricts.inApartment_comp hψ)
    (i.restricts.inApartment_comp hψ') (hg hψ) hV hV'
  have hgv₀ := i.restricts.fixes_of_map hg₀
  have hgcarry : Y.C.Carries v (v + c) g :=
    ⟨hheight g hgv₀, SubsystemMotion.bounds_of_map i.restricts hbounds⟩
  have hw := SubsystemMotion.position_add hv hcfix
  have hw₀ : t₀.Position (v + c) := SubsystemMotion.position_add h₀v (fun τ χ => by
    rw [← i.transport.weight, hcfix])
  refine ⟨g, v + c, (U.motion_coset_iff hncarry g).mpr hgcarry, (Y.base.points g).mpr hgv₀,
    hw, hw₀, ?_, hgcarry, SubsystemMotion.height_map i.restricts hgcarry.height, hbounds⟩
  intro d hd
  refine ⟨hw, fun χ => ?_, hd.2.2⟩
  rw [LinearMap.add_apply, hc]
  refine primeDen_add hp.1 (hd.2.1 χ) (tame_difference hp.1 ?_ hb χ)
  intro j
  have hbase := specialTameStatement hp hr Y.words Y.realizes hv₀ Y.base.special
  have hrj : l (D.datum.root j) = (v - v₀) (D.datum.root j) := hrts (Set.inclusion i.sub j)
  rw [hrj, LinearMap.sub_apply]
  exact primeDen_sub hp.1 (hd.2.1 _) (hbase j)

end Langlands.Endoscopy.Weighted.Facet
