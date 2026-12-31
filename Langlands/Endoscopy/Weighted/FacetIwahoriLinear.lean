import Langlands.Endoscopy.Weighted.FacetIwahoriRestriction
import Langlands.Endoscopy.Weighted.FacetIwahoriFactors
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.HenselianTorusConjugator
import Langlands.Endoscopy.Weighted.LeviHeightProjection
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeightBasis

/-! # Special normalizer representatives on the chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme GeometricLie
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom T.toGrp.X.hom] {a : T.toGrp ⟶ C.G}
  (ha : IsMaximalSplitTorus a)
  (hs : ∀ s : Points (SeparableClosure F) T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)

local notation "K" => SeparableClosure F
local notation "Nₐ" => Subgroup.normalizer (MonoidHom.range (rationalPoints.map a) : Set (rationalPoints (Chart.G C)))

/-- Characters with the same values on the geometric points of the split torus
have the same value on every rational direction. -/
private theorem direction_eq_of_values (ht : C.Realizes t) {l : ToralPoint D ℚ}
    (hl : t.RationalDirection l) {χ ψ : D.X}
    (he : ∀ s : Points K T.toGrp, (Lie.characterValue (C.restrict ha hs χ) s : K) =
      Lie.characterValue (C.restrict ha hs ψ) s) : l χ = l ψ := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  obtain ⟨M, hM, ν, hν⟩ := ht.exists_multiple_restrict ha hs hl
  apply mul_left_cancel₀ (show (M : ℚ) ≠ 0 by positivity)
  rw [← hν χ, ← hν ψ]
  apply congrArg (fun m : ℤ => (m : ℚ))
  apply FlagCore.eq_of_forall_zpow_eq (k := K)
  intro z
  let e := Gm.algebraPointsEquiv (R := CommRingCat.of F) K
  have h := he (e.symm z ≫ (CommGroupScheme.groupHom ν).hom.hom)
  rw [← Lie.characterValue_comp, ← Lie.characterValue_comp,
    ← Gm.powerHom_gmEndEquiv F (ν ≫ C.restrict ha hs χ),
    ← Gm.powerHom_gmEndEquiv F (ν ≫ C.restrict ha hs ψ),
    SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom,
    SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom] at h
  have h' : e (e.symm z) ^ latticePairing T (C.restrict ha hs χ) ν =
      e (e.symm z) ^ latticePairing T (C.restrict ha hs ψ) ν := Units.ext h
  rwa [MulEquiv.apply_symm_apply] at h'

/-- In split coordinates the maximal split torus acts by the restricted characters. -/
private theorem adjoint_restricted (s : Points K T.toGrp) (H : ToralPoint D K) (z : R → K) :
    adjoint C.G K (s ≫ a.hom.hom) (C.expand (H, z)) =
      C.expand (H, fun b => (Lie.characterValue (C.restrict ha hs (D.datum.root b)) s : K) * z b) := by
  rw [C.point_torusFactor ha hs, C.adjoint_point_expand]
  simp only [C.characterValue_restrict ha hs]

/-- On a relative weight vector, moving the position changes the required depth
by the value of the weight on the displacement. -/
private theorem bound_weight_iff (ht : C.Realizes t) {v₀ v l : ToralPoint D ℚ}
    (hl : t.RationalDirection l) (hv : ∀ b : R, l (D.datum.root b) = (v - v₀) (D.datum.root b))
    (χ : D.X) (X : Additive (lieKernel C.G K))
    (hX : ∀ s : Points K T.toGrp, adjoint C.G K (s ≫ a.hom.hom) X =
      (Lie.characterValue (C.restrict ha hs χ) s : K) • X) (d : ℚ) :
    C.splitBound v d X ↔ C.splitBound v₀ (d - l χ) X := by
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  have compare (s : Points K T.toGrp) :
      (H, fun b : R => (Lie.characterValue (C.restrict ha hs (D.datum.root b)) s : K) * z b) =
        (Lie.characterValue (C.restrict ha hs χ) s : K) • (H, z) := by
    apply C.expand.injective
    rw [map_smul, ← adjoint_restricted ha hs, hX]
  simp only [splitBound, LinearEquiv.symm_apply_apply]
  refine and_congr (forall_congr' fun ψ => ?_) (forall_congr' fun b => ?_)
  · by_cases h : H ψ = 0
    · simp [h]
    have h₀ : l 0 = l χ := by
      apply direction_eq_of_values ha hs ht hl
      intro s
      apply mul_right_cancel₀ h
      rw [map_zero, Lie.characterValue_zero, Units.val_one, one_mul]
      exact congrArg (fun v : ToralPoint D K × (R → K) => v.1 ψ) (compare s)
    rw [← h₀, map_zero, sub_zero]
  · by_cases h : z b = 0
    · simp [h]
    have hχ : l (D.datum.root b) = l χ := by
      apply direction_eq_of_values ha hs ht hl
      intro s
      apply mul_right_cancel₀ h
      exact congrArg (fun v : ToralPoint D K × (R → K) => v.2 b) (compare s)
    have he : rootDepth v d b = rootDepth v₀ (d - l χ) b := by
      rw [rootDepth, rootDepth, ← hχ, hv, LinearMap.sub_apply]
      abel
    rw [he]

/-- A rational normalizing point sends a relative weight vector to a vector of
the transported weight, on the entire geometric Lie algebra. -/
private theorem normalizer_weight [Mono a.hom.hom.left] (n : normalizerPoints a)
    {w : D.X ≃ₗ[ℤ] D.X} (hw : ∀ χ, C.restrict ha hs (w χ) = weylAction a n (C.restrict ha hs χ))
    (χ : D.X) (X : Additive (lieKernel C.G K))
    (hX : ∀ s : Points K T.toGrp, adjoint C.G K (s ≫ a.hom.hom) X =
      (Lie.characterValue (C.restrict ha hs χ) s : K) • X) (s : Points K T.toGrp) :
    adjoint C.G K (s ≫ a.hom.hom) (C.geometricAdjoint n X) =
      (Lie.characterValue (C.restrict ha hs (w χ)) s : K) • C.geometricAdjoint n X := by
  let g := Lie.affineMap C.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F C.G n)
  let s' := s ≫ (CommGroupScheme.groupHom (normalizingAut a n).inv).hom.hom
  have h : g⁻¹ * (s ≫ a.hom.hom) * g = s' ≫ a.hom.hom := by
    have h' := affineMap_constantPoint_conj (R := F) (A := K) (G := C.G)
      (i₁ := a) (i₂ := a) (φ := CommGroupScheme.groupHom (normalizingAut a n).inv)
      (n.val⁻¹) (isNormalizingPoint_normalizingAut a n).inv s
    rw [Geometry.Building.constantPoint_eq_sectionsCoeffEquiv, map_inv, map_inv, inv_inv] at h'
    exact h'
  have he : (s ≫ a.hom.hom) * g = g * (s' ≫ a.hom.hom) := by
    rw [← h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  change adjoint C.G K (s ≫ a.hom.hom) (adjoint C.G K g X) =
    (Lie.characterValue (C.restrict ha hs (w χ)) s : K) • adjoint C.G K g X
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hX, map_smul,
    hw, weylAction_apply, Lie.characterValue_comp]

/-- A normalizer fixing the base position preserves the bounds at displaced
positions when its Weyl action relates the two displacements. -/
private theorem normalizer_bound_map [Mono a.hom.hom.left] (ht : C.Realizes t)
    {v₀ v v' l l' : ToralPoint D ℚ} (hl : t.RationalDirection l) (hl' : t.RationalDirection l')
    (hv : ∀ b : R, l (D.datum.root b) = (v - v₀) (D.datum.root b))
    (hv' : ∀ b : R, l' (D.datum.root b) = (v' - v₀) (D.datum.root b))
    (n : normalizerPoints a) (hn : C.Fixes v₀ n) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : ∀ χ, C.restrict ha hs (w χ) = weylAction a n (C.restrict ha hs χ))
    (he : ∀ χ, l' (w χ) = l χ) (d : ℚ) (X : Additive (lieKernel C.G K))
    (hX : C.splitBound v d X) : C.splitBound v' d (C.geometricAdjoint n X) := by
  classical
  have part (χ : D.X) (Y : Additive (lieKernel C.G K))
      (hY : ∀ s : Points K T.toGrp, adjoint C.G K (s ≫ a.hom.hom) Y =
        (Lie.characterValue (C.restrict ha hs χ) s : K) • Y)
      (h : C.splitBound v d Y) : C.splitBound v' d (C.geometricAdjoint n Y) := by
    rw [bound_weight_iff ha hs ht hl' hv' (w χ) _ (normalizer_weight ha hs n hw χ Y hY), he]
    exact (hn.2 _ Y).mpr ((bound_weight_iff ha hs ht hl hv χ Y hY d).mp h)
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  simp only [splitBound, LinearEquiv.symm_apply_apply] at hX
  rw [C.expand_eq_sum, map_add, map_sum]
  apply C.splitBound_add
  · refine part 0 _ (fun s => ?_) ?_
    · rw [adjoint_restricted ha hs, map_zero, Lie.characterValue_zero, Units.val_one, one_smul]
      simp
      rfl
    · simpa [splitBound] using hX.1
  · refine Finset.sum_induction _ (C.splitBound v' d) (fun _ _ => C.splitBound_add)
      (C.splitBound_zero _ _) (fun b _ => ?_)
    rw [← C.expand_single]
    refine part (D.datum.root b) _ (fun s => ?_) ?_
    · rw [adjoint_restricted ha hs, ← map_smul]
      refine congrArg C.expand (Prod.ext (by simp) (funext fun c => ?_))
      by_cases hc : c = b
      · subst c
        simp
      · simp [hc]
    · simp only [splitBound, LinearEquiv.symm_apply_apply]
      refine ⟨fun χ => by simp, fun c => ?_⟩
      by_cases hc : c = b
      · subst c
        simpa using hX.2 b
      · simp [hc]

/-- Restrictions of rational characters of the group are fixed by the Weyl group
of its chart root system. -/
private theorem fixed_restriction (C : Chart R P) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ leviWeyl D R) (χ : rationalCharacters C.G) :
    w (LeviHeight.restrict C.p C.L χ) = LeviHeight.restrict C.p C.L χ := by
  unfold leviWeyl at hw
  induction hw using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨b, hb, rfl⟩ := hf
    rw [RootPairing.reflection_apply]
    have he : D.datum.coroot' b (LeviHeight.restrict C.p C.L χ) = 0 :=
      LeviHeight.restrict_coroot C.p C.L χ hb
    rw [he, zero_smul, sub_zero]
  | one => rfl
  | mul f g _ _ hf hg => rw [LinearEquiv.mul_apply, hg, hf]
  | inv f _ hf =>
    apply f.injective
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, hf]
    rfl

/-- Knowing the restricted character action and that the representative fixes the
base position determines its action at every position, including the central height. -/
theorem carries_weylMotion_of_fixes [Mono a.hom.hom.left] (ht : C.Realizes t)
    {v₀ : ToralPoint D ℚ} (h₀ : t.Position v₀) (n : normalizerPoints a) (hn : C.Fixes v₀ n)
    {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ t.linearWeyl)
    (hr : ∀ χ, C.restrict ha hs (w χ) = weylAction a n (C.restrict ha hs χ))
    (v : ToralPoint D ℚ) (hv : t.Position v) : C.Carries v (weylMotion v₀ w v) n := by
  refine ⟨fun χ => ?_, fun d X => ?_⟩
  · have hχ : w.symm (LeviHeight.restrict C.p C.L χ) = LeviHeight.restrict C.p C.L χ :=
      C.fixed_restriction ((leviWeyl D R).inv_mem hw.1) χ
    rw [hn.1, weylMotion_apply, LinearMap.sub_apply, LinearMap.add_apply, toralMotion_apply, hχ,
      LinearMap.sub_apply, add_comm (v₀ _), sub_add_cancel, sub_self, Rat.cast_zero]
    rfl
  · obtain ⟨l, hl, he⟩ := ht.exists_direction_sub hv h₀
    have hl' := (hw.2 l).mpr hl
    have he' : ∀ b : R, toralMotion w l (D.datum.root b) =
        (weylMotion v₀ w v - v₀) (D.datum.root b) := by
      have hz := toralMotion_central (z := v - v₀ - l) hw.1 (fun b => by
        rw [LinearMap.sub_apply, he, sub_self])
      rw [map_sub] at hz
      intro b
      rw [weylMotion_apply, add_sub_cancel_left]
      have h := LinearMap.congr_fun hz (D.datum.root b)
      rw [LinearMap.sub_apply, LinearMap.sub_apply, he, sub_self] at h
      exact (sub_eq_zero.mp h).symm
    have hr' : ∀ χ, C.restrict ha hs (w.symm χ) = weylAction a n⁻¹ (C.restrict ha hs χ) := by
      intro χ
      apply (weylAction a n).injective
      rw [← hr, LinearEquiv.apply_symm_apply, ← LinearEquiv.mul_apply, ← map_mul,
        mul_inv_cancel, map_one]
      rfl
    change C.splitBound _ d (C.geometricAdjoint n X) ↔ C.splitBound v d X
    constructor
    · intro hX
      have hi : C.Fixes v₀ (n⁻¹ : normalizerPoints a) := (C.fixer v₀).inv_mem hn
      have h := normalizer_bound_map ha hs ht hl' hl he' he n⁻¹ hi hr' (fun _ => rfl) d _ hX
      change C.splitBound v d (C.geometricAdjoint n.val⁻¹ (C.geometricAdjoint n.val X)) at h
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h
    · refine normalizer_bound_map ha hs ht hl hl' he he' n hn hr (fun χ => ?_) d X
      rw [toralMotion_apply, LinearEquiv.symm_apply_apply]

include ha hs in
/-- The linear motions about a special position are exactly those carried by its
rational normalizer fixers. -/
theorem linearWeyl_factors (ht : C.Realizes t) {v₀ : ToralPoint D ℚ} (h₀ : t.Position v₀)
    (hnorm : ∀ n : rationalPoints C.G, n ∈ Nₐ →
      ∃ f ∈ C.reflectionGroup v₀, C.Fixes v₀ f ∧ ∀ s : rationalPoints T.toGrp,
        n * rationalPoints.map a s * n⁻¹ = f * rationalPoints.map a s * f⁻¹) :
    (∀ w ∈ t.linearWeyl, ∃ f ∈ Nₐ, ∀ v, t.Position v → C.Carries v (weylMotion v₀ w v) f) ∧
    (∀ f ∈ Nₐ, C.Fixes v₀ f → ∃ w ∈ t.linearWeyl, ∀ v, t.Position v →
      C.Carries v (weylMotion v₀ w v) f) := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Mono a.hom.hom.left := ha.isSplitSubtorus.mono
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F C.G C.redG T a ha.isSplitSubtorus
  have normal (g : rationalPoints C.G) : g ∈ normalizerPoints a ↔ g ∈ Nₐ := SetLike.ext_iff.mp hN g
  constructor
  · intro w hw
    obtain ⟨n, hr⟩ := exists_normalizer_of_linearWeyl ha hs ht hw
    obtain ⟨f, hf, hf₀, hz⟩ := exists_fixing_factor hnorm ((normal n).mp n.property)
    let m : normalizerPoints a := ⟨f, (normal f).mpr hf⟩
    have hc : (m⁻¹ * n : normalizerPoints a).val ∈ centralizerPoints a := by
      rw [hZ]
      exact hz
    have hm : weylAction a n = weylAction a m := by
      have h := weylAction_eq_one_of_mem_centralizerPoints a (n := m⁻¹ * n) hc
      calc
        _ = weylAction a (m * (m⁻¹ * n)) := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, h, mul_one]
    refine ⟨f, hf, carries_weylMotion_of_fixes ha hs ht h₀ m hf₀ hw ?_⟩
    intro χ
    rw [hr, hm]
  · intro f hf hf₀
    let n : normalizerPoints a := ⟨f, (normal f).mpr hf⟩
    obtain ⟨w, hw, hr⟩ := exists_linearWeyl_of_normalizer ha hs ht n
    exact ⟨w, hw, carries_weylMotion_of_fixes ha hs ht h₀ n hf₀ hw hr⟩

end Langlands.Endoscopy.Weighted.Facet.Chart
