import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberFrame
import Langlands.Stabilization.Local.WeightedPadic.LeviApartmentExtensionProof
import Langlands.Stabilization.Local.WeightedPadic.FixedCentralProjectionProof
import Langlands.Stabilization.Local.WeightedPadic.CentralContraction
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.GroupScheme.Rational.DynamicReflectionCell
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # The height projection on the fixed Levi flat -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace TensorProduct

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace ApartmentChamberFrame

/-- An expanding parameter for evaluating cocharacters. -/
theorem expanding (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : ∃ b : Fˣ, 1 < LocalField.residueNormalizedAbsoluteValue F (b : F) := by
  refine ⟨(Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F))⁻¹, ?_⟩
  rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0,
    LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one, inv_inv]
  exact_mod_cast LocalField.residueCardinality_gt_one F

variable {F : Type} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  {n k d : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The full apartment metric is invariant under the normalizer in any subgroup
through which the given torus inclusion factors. -/
theorem invariant [IsAffineHom G.X.hom] {θ : G ≅ G} {i : T.toGrp ⟶ G}
    (D : RationalApartmentMetric θ i n) {s : T.toGrp ⟶ H} (j : H ⟶ G) (hj : s ≫ j = i)
    [Mono s.hom.hom.left] (w : normalizerPoints s) (x y : V T) :
    ⟪D.e (normalizerAction s w x), D.e (normalizerAction s w y)⟫ = ⟪D.e x, D.e y⟫ := by
  have hw := (isNormalizingPoint_normalizingAut s w).comp_hom j
  rw [hj] at hw
  apply D.invariant (normalizingAut s w) (Iso.refl _) (.inr rfl) (w.val ≫ j.hom.hom)
  rw [Iso.refl_hom, Category.id_comp]
  exact hw.symm

/-- The scalar product against a fixed central vector is unchanged by lifting
the character average to the center. -/
private theorem inner_project [IsAffineHom H.X.hom] {t : T.toGrp ⟶ H} (hH : IsConnectedReductive H)
    (ht : IsMaximalSplitTorus t) {θ : H ≅ H} (A : BasedApartmentAction θ t)
    (P : FixedCentralProjection t θ A.σ d) (hd : 0 < d)
    (e : V T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hw : haveI := ht.isSplitSubtorus.mono
          ∀ (w : normalizerPoints t) x y,
            ⟪e (normalizerAction t w x), e (normalizerAction t w y)⟫ = ⟪e x, e y⟫)
    (hi : ∀ x y, ⟪e (cocharacterRealCongr A.σ x), e (cocharacterRealCongr A.σ y)⟫ = ⟪e x, e y⟫)
    (x y : V T) (hy : y ∈ relativeCentralDirections t) (hf : cocharacterRealCongr A.σ y = y) :
    ⟪e y, e (P.project (restrictionEvaluation t x))⟫ = ⟪e y, e x⟫ := by
  let E := restrictionEvaluation t
  let s := cocharacterRealCongr A.σ
  let z := P.project (E x)
  have he (j : ℕ) (χ : rationalCharacters H) :
      E (s^[j] x) χ = E x ((characterRestrict θ.hom)^[j] χ) := by
    induction j generalizing χ with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply (characterRestrict θ.hom)]
      exact (CentralProjection.eval_congr A.compat _ χ).trans (ih _)
  have hi' (j : ℕ) : ⟪e y, e (s^[j] x)⟫ = ⟪e y, e x⟫ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hh := hi y (s^[j] x)
      rw [hf] at hh
      exact hh.trans ih
  have hz : E ((d : ℝ) • z - ∑ j ∈ Finset.range d, s^[j] x) = 0 := by
    rw [map_sub, sub_eq_zero, map_smul, map_sum]
    apply AddMonoidHom.ext
    intro χ
    rw [AddMonoidHom.finsetSum_apply]
    simp only [he]
    exact P.average (E x) χ
  have h := ((centralApartmentPairing t hH ht).2 e hw _).mp hz y hy
  rw [map_sub, inner_sub_right, sub_eq_zero] at h
  simp only [map_smul, real_inner_smul_right, map_sum, inner_sum, hi', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X M : SourceSpace F} {L : SourceLevi X M} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G}
  {A : BasedApartmentAction M.α t} {D : RationalApartmentMetric X.α i n}
  (U : RationalFixedApartment D A.σ k)

/-- Recover the ambient center as a flat of the fixed root set. -/
theorem central_iff (x) : x ∈ centralSpace U.R ↔ U.f x ∈ relativeCentralDirections i := by
  rw [mem_centralSpace_iff, mem_relativeCentralDirections]
  constructor
  · intro h χ hχ
    rw [← U.pair]
    exact h _ ((U.mem _).mpr ⟨χ, hχ, rfl⟩)
  · intro h r hr
    obtain ⟨χ, hχ, rfl⟩ := (U.mem _).mp hr
    rw [U.pair, h χ hχ]

/-- A represented centralizer cuts out precisely the flat of its cocharacter. -/
theorem center_eq_leviSpaceOf [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {s : T.toGrp ⟶ H} {j : H ⟶ X.G} (hs : s ≫ j = i) (ζ : cocharacterLattice T)
    (hj : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j)
    {p} (hp : U.f p = 1 ⊗ₜ[ℤ] ζ) : apartmentCenter s U.f = leviSpaceOf U.R p := by
  have hr := relativeRoots_centralizer_factor dynamicLie i s j hs ζ hj
  have hz (χ) : ⟪U.root χ, p⟫ = 0 ↔ latticePairing T χ ζ = 0 := by
    rw [U.pair, hp, eval_tmul, one_mul, Int.cast_eq_zero]
  ext x
  change U.f x ∈ relativeCentralDirections s ↔ _
  rw [mem_relativeCentralDirections, mem_leviSpaceOf_iff, hr]
  constructor
  · intro h r hR h0
    obtain ⟨χ, hχ, rfl⟩ := (U.mem _).mp hR
    rw [U.pair]
    exact h _ ⟨hχ, (hz _).mp h0⟩
  · rintro h χ ⟨hχ, h0⟩
    rw [← U.pair]
    exact h _ ((U.mem _).mpr ⟨χ, hχ, rfl⟩) ((hz _).mpr h0)

private theorem spans {B : Type} [AddCommGroup B] [Module ℝ B] (t : T.toGrp ⟶ M.G)
    (p : (rationalCharacters M.G →+ ℝ) →ₗ[ℝ] B)
    (hp : Function.Surjective (p.comp (restrictionEvaluation t))) :
    Submodule.span ℝ (Set.range fun m : rationalPoints M.G => p (localHeight M.G m).toAdd) = ⊤ := by
  obtain ⟨b, hb⟩ := expanding F
  let c := Real.log (LocalField.residueNormalizedAbsoluteValue F (b : F))
  have hc : c ≠ 0 := (Real.log_pos hb).ne'
  let q := p.comp (restrictionEvaluation t)
  let W := Submodule.span ℝ (Set.range fun m : rationalPoints M.G => p (localHeight M.G m).toAdd)
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨x, rfl⟩ := hp y
  change q x ∈ W
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
  | tmul r ξ =>
    have he : restrictionEvaluation t (c ⊗ₜ[ℤ] ξ) = (localHeight M.G (chamberPoint t ξ b)).toAdd := by
      apply AddMonoidHom.ext
      intro χ
      exact (chamberPoint_height t ξ b χ).symm
    have hmem : q (c ⊗ₜ[ℤ] ξ) ∈ W := by
      change p (restrictionEvaluation t _) ∈ W
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self (chamberPoint t ξ b))
    have h := W.smul_mem (r / c) hmem
    rwa [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, div_mul_cancel₀ _ hc] at h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Evaluation through two inclusions is restriction in the reverse order. -/
theorem eval_comp {s : T.toGrp ⟶ H} (j : H ⟶ G) (x : V T) (χ : rationalCharacters G) :
    restrictionEvaluation (s ≫ j) x χ = restrictionEvaluation s x (characterRestrict j χ) := by
  change eval T (rationalCharacters.equivCharacterLattice T (characterRestrict (s ≫ j) χ)) x = _
  rw [characterRestrict_comp]
  rfl

private theorem relative (L : SourceLevi X M) (h : t ≫ L.L.levi ≫ L.L.incl = i)
    (hi : IsMaximalSplitTorus i) (g : rationalPoints X.G)
    (hg : i ≫ X.α.hom ≫ (X.G.innerIso g).hom = CommGroupScheme.groupHom A.σ.hom ≫ i)
    (m : rationalPoints M.G) (x : apartmentCenter t U.f)
    (hx : ∀ χ : Weighted.FixedCharacter M.α,
      restrictionEvaluation t (U.f x.val) χ.val = (localHeight M.G m).toAdd χ.val) :
    x.val ∈ relativeSpace U.R (apartmentCenter t U.f) ↔
      (Weighted.twistedHeight X.α).height (L.L.chart.i m) = 0 := by
  let := hi.isSplitSubtorus.mono
  obtain ⟨d, hd, hper⟩ := characterRestrict_periodic X.D.finiteOrder
  have hk := (fixedCentralProjection i X.D.reductive hi X.α A.σ g hg d hd hper).2 D.e
    (invariant D (𝟙 X.G) (Category.comp_id i)) (U.f x.val) ((U.fixed _).mpr ⟨_, rfl⟩)
  have he (χ : Weighted.FixedCharacter X.α) : restrictionEvaluation i (U.f x.val) χ.val =
      ((Weighted.twistedHeight X.α).height (L.L.chart.i m)).val χ := by
    rw [Weighted.twistedHeight_val, L.L.points, ← localHeight_restrict]
    rw [← congrArg restrictionEvaluation h, eval_comp]
    exact hx (Weighted.leviFixedCharacter L.L χ)
  constructor
  · intro hm
    apply Subtype.ext
    funext χ
    rw [← he]
    apply hk.mpr _ χ
    intro y hy hf
    obtain ⟨z, rfl⟩ := (U.fixed _).mp hf
    rw [U.metric]
    exact hm.2 z ((central_iff U z).mpr hy)
  · intro hm
    refine ⟨x.property, fun z hz => ?_⟩
    rw [← U.metric]
    apply hk.mp _ _ ((central_iff U z).mp hz) ((U.fixed _).mpr ⟨_, rfl⟩)
    intro χ
    rw [he, hm]
    rfl

end ApartmentChamberFrame

open ApartmentChamberFrame

set_option maxHeartbeats 1500000 in
/-- Use the prescribed fixed apartment for both the character values and
orthogonal projection to the Levi flat. -/
theorem apartmentChamberFrame : ApartmentChamberFrameStatement := by
  intro F _ _ _ _ X M L T i t ht h A n k D U
  have hext := leviApartmentExtension L.L t ht A
  dsimp only at hext
  rw [h] at hext
  obtain ⟨hi, ⟨B, hB, _⟩, ζ, hζ, _, _, hj⟩ := hext
  have hg := B.compat
  rw [hB] at hg
  have hflat : IsLeviSpace U.R (apartmentCenter t U.f) := by
    obtain ⟨z, hz⟩ := (U.fixed (1 ⊗ₜ[ℤ] ζ)).mp (by rw [cocharacterRealCongr_tmul, hζ])
    exact ⟨z, center_eq_leviSpaceOf U h ζ hj hz⟩
  let := ht.isSplitSubtorus.mono
  obtain ⟨d, hd, hper⟩ := characterRestrict_periodic M.D.finiteOrder
  obtain ⟨⟨P⟩, hk⟩ := fixedCentralProjection t M.D.reductive ht M.α A.σ A.g A.compat d hd hper
  let a := apartmentCenter t U.f
  let E := restrictionEvaluation t
  have fix (x) := (U.fixed (U.f x)).mpr ⟨x, rfl⟩
  have hw := invariant D (L.L.levi ≫ L.L.incl) h
  have hiso := D.invariant A.σ X.α (.inl rfl) B.g hg.symm
  choose r hr using fun l => (U.fixed _).mp (P.fixed l)
  let p : (rationalCharacters M.G →+ ℝ) →ₗ[ℝ] a := {
    toFun := fun l => ⟨r l, show U.f (r l) ∈ relativeCentralDirections t by rw [hr]; exact P.central l⟩
    map_add' := fun x y => Subtype.ext (U.inj (show U.f (r (x + y)) = U.f (r x + r y) by
      rw [map_add, hr, hr, hr, map_add]))
    map_smul' := fun c x => Subtype.ext (U.inj (show U.f (r (c • x)) = U.f (c • r x) by
      rw [map_smul, hr, hr, map_smul])) }
  have hp (l) : U.f (p l).val = P.project l := hr l
  let pair := fun χ : Weighted.FixedCharacter M.α =>
    (eval T (characterRestriction t χ.val)).comp (U.f.comp a.subtype)
  have ev (χ : Weighted.FixedCharacter M.α) (l) : E (U.f (p l).val) χ.val = l χ.val := by
    rw [hp]
    exact P.evaluate l χ
  suffices ∃ C : ChamberFrame L U.R a, C.project = p ∧ C.pair = pair by
    obtain ⟨C, hc, hc'⟩ := this
    refine ⟨C, fun χ y => by rw [hc']; rfl, fun x y => ?_⟩
    rw [hc]
    change ⟪y.val, (p (E x)).val⟫ = _
    rw [← U.metric, hp]
    exact inner_project M.D.reductive ht A P hd D.e hw hiso x _ y.property (fix _)
  refine ⟨⟨U.roots, hflat, p, pair, ev, ?_, spans t p ?_, ?_⟩, rfl, rfl⟩
  · intro x y he
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply U.inj
    change U.f (x - y).val = U.f 0
    rw [map_zero]
    apply D.e.injective
    rw [map_zero]
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    apply (hk D.e hw _ (fix (x - y).val)).mp _ _ (x - y).property (fix _)
    intro χ
    change pair χ (x - y) = 0
    rw [map_sub, he χ, sub_self]
  · intro y
    refine ⟨U.f y.val, Subtype.ext (U.inj ?_)⟩
    rw [LinearMap.comp_apply, hp, P.retract _ y.property (fix _)]
  · intro m
    exact relative U L h hi B.g hg m _ (fun χ => ev χ _)

#check apartmentChamberFrame

end Langlands.Stabilization.Local.WeightedPadic
