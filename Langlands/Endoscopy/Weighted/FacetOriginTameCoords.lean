import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetOriginGaloisComparison
import Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion

/-! # Corrected Galois action on Lie coordinates at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

namespace OriginCoords

open TransportGeneration

private theorem map_unit_pow {R L : Type*} [CommRing R] [Field L] (f : R →+* L)
    (u : Rˣ) (n : ℤ) : f ↑(u ^ n) = f ↑u ^ n := by
  have h := congrArg Units.val (map_zpow (Units.map f.toMonoidHom) u n)
  simpa only [Units.val_zpow_eq_zpow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass] using h

/-- The inverse ratio of the chosen rational power and its translate contributes
exactly the multiplier at negative depth. -/
theorem reduces_power_ratio {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ)
    {d : ℚ} (hd : ¬ ringChar k ∣ d.den) :
    B.ReducesTo (B.power d hd / σ (B.power d hd)) (τ.multiplier (-d)) := by
  let e := tameDen d hd
  let u := (IsUnit.of_pow_eq_one (B.galRootRatio_pow σ e) e.property.1.ne').unit
  have hu : (u : fixedFieldIntegers F) = B.galRootRatio σ e := IsUnit.unit_spec _
  let f := (sepClosureIntegers F).subtype.comp (fixedFieldIntegerInclusion F)
  have heq : B.power d hd / σ (B.power d hd) = f ↑(u ^ (-d.num)) := by
    rw [map_unit_pow, hu]
    change B.root e ^ d.num / σ (B.root e ^ d.num) =
      (((B.galRootRatio σ e : inertiaFixedField F) : K)) ^ (-d.num)
    rw [map_zpow₀, B.coe_galRootRatio, zpow_neg, div_zpow, inv_div]
  have hmul : τ.multiplier (-d) = τ.zeta.component e ^ (-d.num) := by
    apply multiplier_of_mul_eq
    rw [neg_mul, Int.cast_neg, show e.val = d.den from rfl, Rat.mul_den_eq_num]
  rw [heq, hmul]
  let g := B.integerResidue.comp (fixedFieldIntegerInclusion F)
  refine ⟨(fixedFieldIntegerInclusion F ↑(u ^ (-d.num))).property, ?_⟩
  change g ↑(u ^ (-d.num)) = _
  rw [map_unit_pow, hu]
  congr 1
  change B.residue ((fixedFieldResidueEquiv F).symm
    (fixedFieldResidueEquiv F (IsLocalRing.residue _ (B.galRootRatio σ e)))) = _
  rw [RingEquiv.symm_apply_apply]
  exact ((realizedBy_iff B τ σ).mp hσ).2 e

/-- Moving a root coordinate to the original depth before Galois translation
and back afterwards leaves the residue of the root scalar and the inverse ratio. -/
theorem reduces_tame_root {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ)
    {d s e : ℚ} (hd : ¬ ringChar k ∣ d.den) (he : ¬ ringChar k ∣ e.den) (h : e + s = d)
    (c : P.graded.piece s) {x : K} {z : kbar} (hx : B.ReducesTo x z) :
    B.ReducesTo (B.power e he * (σ (x / B.power d hd) * c.val.val))
      (P.graded.reduce s c * τ.multiplier (-d) * τ.gamma z) := by
  have hs : ¬ ringChar k ∣ s.den := by
    rw [show s = d + -e by rw [← h]; abel]
    exact not_dvd_den_add hd (by simpa using he)
  have hp : B.power d hd = B.power e he * B.power s hs := by
    rw [← B.power_add he hs]
    congr 1
    exact h.symm
  have hr := reduces_mul (reduces_mul (reduces_normalized P hs c) (reduces_power_ratio hσ hd))
    (reduces_galois hσ hx)
  rw [map_div₀]
  convert hr using 1
  rw [hp]
  have hns := B.power_ne_zero s hs
  field_simp

/-- The Galois action corrected by the shift to the origin reduces to the
semilinear action on the split coordinates. -/
theorem reduces_tame (ht : C.Realizes t) (hv : t.Position v)
    {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    {X : Additive (lieKernel C.G K)} {z : Residues R k} (hx : B.ReducesCoords (C.expand.symm X) z) :
    B.ReducesCoords (C.expand.symm (adjoint C.G K (C.point h * (σ • C.point h)⁻¹) (σ • X)))
      (sAct t v τ z) := by
  obtain ⟨⟨T, f⟩, rfl⟩ := C.expand.surjective X
  rw [LinearEquiv.symm_apply_apply] at hx
  let g : R → K := fun a => f a / (Lie.characterValue (C.L.weight (D.datum.root a)) h : K)
  have he : adjoint C.G K (C.point h) (C.expand (T, g)) = C.expand (T, f) := by
    rw [C.adjoint_point_expand]
    congr 2
    funext a
    exact mul_div_cancel₀ _ (Units.ne_zero _)
  choose c hc hc' using ht.multiplier _ _ hσ
  rw [← he, adjoint_shift, C.smul_expand ht hσ (fun a => (c a).val.val) hc',
    C.adjoint_point_expand, LinearEquiv.symm_apply_apply]
  refine ⟨fun χ => reduces_galois hσ (hx.1 ((t.weight τ).symm χ)), ?_⟩
  intro b
  obtain ⟨a, rfl⟩ := (t.index τ).surjective b
  change B.ReducesTo ((Lie.characterValue (C.L.weight (D.datum.root (t.index τ a))) h : K) *
      (σ (g ((t.index τ).symm (t.index τ a))) * (c ((t.index τ).symm (t.index τ a))).val.val))
    ((t.residue τ ((t.index τ).symm (t.index τ a)) : kbar) *
      τ.multiplier (-v (D.datum.root ((t.index τ).symm (t.index τ a)))) *
      τ.gamma (z.2 ((t.index τ).symm (t.index τ a))))
  obtain ⟨hd, hed⟩ := hh a
  obtain ⟨he', hee⟩ := hh (t.index τ a)
  rw [Equiv.symm_apply_apply, hee, show g a = _ from congrArg (f a / ·) hed]
  have hred := reduces_tame_root (P := P) hσ hd he' (hv τ a) (c a) (hx.2 a)
  rw [hc] at hred
  exact hred


omit [Finite k] in
/-- The semilinear coordinate action is onto since all root factors are units. -/
theorem sAct_surjective (t : Transport R k) (v : ToralPoint D ℚ) (τ : TameOperator k) :
    Function.Surjective (sAct t v τ) := by
  intro z
  refine ⟨((τ.gamma.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp z.1).comp
    (t.weight τ).toLinearMap, fun a => τ.gamma.symm (z.2 (t.index τ a) /
      ((t.residue τ a : kbar) * τ.multiplier (-v (D.datum.root a))))), Prod.ext ?_ ?_⟩
  · apply LinearMap.ext
    intro χ
    change τ.gamma (τ.gamma.symm (z.1 (t.weight τ ((t.weight τ).symm χ)))) = z.1 χ
    rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · funext b
    obtain ⟨a, rfl⟩ := (t.index τ).surjective b
    simp only [sAct, Equiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
    exact mul_div_cancel₀ _ (mul_ne_zero (Units.ne_zero _) (τ.multiplier_ne_zero _))

/-- The semilinear coordinate action carries each adjoint operator into the
adjoint operator at its image under the given homomorphism. -/
def IntertwinesAdjoint (S : SplitChart R k) (t : Transport R k) (v : ToralPoint D ℚ)
    (τ : TameOperator k) (Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G) : Prop :=
  ∀ g z z', S.expand z' = GroupScheme.adjoint S.G kbar g (S.expand z) →
    S.expand (sAct t v τ z') = GroupScheme.adjoint S.G kbar (Φ g) (S.expand (sAct t v τ z))

end OriginCoords

open OriginCoords TransportGeneration

/-- If the coordinate action intertwines the adjoint action with `Φ`, then
corrected Galois images have the same reduced adjoint action as the images under `Φ`. -/
theorem Chart.OriginModel.adjoint_reduce_conj_tame {S : SplitChart R k} (M : C.OriginModel S)
    (ht : C.Realizes t) (hv : t.Position v) {τ : TameOperator k} {σ : Gal(K/F)}
    (hσ : τ.RealizedBy B σ)
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.Shift v h)
    (Φ : GeometricLie.Points kbar S.G →* GeometricLie.Points kbar S.G)
    (hΦ : OriginCoords.IntertwinesAdjoint S t v τ Φ)
    (x y : M.model.integralSections) (hy : M.IsGaloisImage σ (C.originCorrection h σ) x y) :
    GroupScheme.adjoint S.G kbar (M.reduce y) = GroupScheme.adjoint S.G kbar (Φ (M.reduce x)) := by
  unfold IsGaloisImage at hy
  apply LinearMap.ext
  intro Z
  obtain ⟨z, rfl⟩ := S.expand.surjective Z
  obtain ⟨z, rfl⟩ := sAct_surjective t v τ z
  obtain ⟨X, hX⟩ := lift_coords C z
  let g := (sectionsEquiv C.G).symm (M.model.integralPointMap x)
  have hi : M.model.integralPointMap x ∈ M.model.integralPoints := ⟨x, rfl⟩
  have hX' : C.splitBound 0 0 (GroupScheme.adjoint C.G K g X) :=
    (((M.mem_integralPoints _).mp hi).2 X).mpr ((bound_iff C X).mpr ⟨z, hX⟩)
  obtain ⟨z', hX'⟩ := (bound_iff C _).mp hX'
  have he := hΦ (M.reduce x) z z' (M.adjoint x X z z' hX hX')
  refine Eq.trans (Eq.symm ?_) he
  apply M.adjoint y _ _ _ (reduces_tame ht hv hσ hh hX)
  have hn : σ • GroupScheme.adjoint C.G K g X = GroupScheme.adjoint C.G K (σ • g) (σ • X) :=
    adjoint_naturality C.G σ.toAlgHom g X
  rw [hy, Chart.originCorrection, conj_adjoint]
  have hred := reduces_tame ht hv hσ hh hX'
  rw [hn] at hred
  exact hred

end Langlands.Endoscopy.Weighted.Facet
