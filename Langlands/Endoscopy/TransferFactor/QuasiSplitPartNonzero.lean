import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.TransferFactor.ADataChangeReduction
import Langlands.Endoscopy.TransferFactor.WeilEndoscopicCentralizerProof

/-! # The product `Δ_I Δ_II Δ_III₂ Δ_IV` does not vanish at a strongly regular point -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Toral

variable {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K]
variable {X : Type*} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}

/-- `Δ_II` does not vanish at a rational point `t` at which no root of `R` takes the value `1`:
every factor `χ_α((α(t) - 1)/a_α)` is the value of a character at a nonzero argument, since the
representative `α` of an orbit of roots is a Galois conjugate `σβ` of a root `β ∈ R` and
`α(t) = σ(β(t))`. -/
theorem deltaII_ne_zero {R RH : Finset X} (a : X → Kˣ) (χ : X → Kˣ → ℂˣ)
    {t : Multiplicative X →* Kˣ} (ht : IsRationalPoint ρ t)
    (hreg : ∀ α ∈ R, rootValue t α ≠ 1) : deltaII ρ R RH a χ t ≠ 0 := by
  classical
  unfold deltaII
  refine Finset.prod_ne_zero_iff.mpr fun O hO => ?_
  obtain ⟨β, hβ, rfl⟩ := mem_orbits.1 hO
  obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) β
  have hβ1 : rootValue t β ≠ 1 := hreg β (Finset.mem_sdiff.mp hβ).1
  have h1 : rootValue t (Quotient.mk (orbitSetoid ρ) β).out ≠ 1 := by
    rw [← hσ, rootValue, ht]
    intro h
    exact hβ1 (σ.injective (h.trans (map_one σ).symm))
  have h2 : rootArgument a t (Quotient.mk (orbitSetoid ρ) β).out ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr h1) (Units.ne_zero _)
  unfold chiValue
  rw [dite_eq_right h2]
  exact Units.ne_zero _

/-- For a Galois extension `K/F`, the Weyl discriminant `D(t)` of a rational point `t` at which no
root of the Galois root set `R` takes the value `1` is nonzero: the product
`∏_{α ∈ R} (α(t) - 1)` is Galois invariant, hence the image of a nonzero element of `F`. -/
theorem weylDiscriminant_ne_zero [IsGalois F K] (v : AbsoluteValue F ℝ) {R : Finset X}
    (hR : IsGaloisRootSet ρ R) {t : Multiplicative X →* Kˣ} (ht : IsRationalPoint ρ t)
    (hreg : ∀ α ∈ R, rootValue t α ≠ 1) : weylDiscriminant v R t ≠ 0 := by
  have hr : (∏ α ∈ R, (rootValue t α - 1)) ∈ Set.range (algebraMap F K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_prod]
    refine Finset.prod_bij (fun α _ => ρ σ α) (hR.galois_mem σ) ?_ ?_ ?_
    · intro α _ β _ he
      simpa only [Representation.inv_self_apply] using congrArg (ρ σ⁻¹) he
    · intro β hβ
      exact ⟨_, hR.galois_mem σ⁻¹ β hβ, Representation.self_inv_apply ρ σ β⟩
    · intro α _
      rw [map_sub, map_one, rootValue, rootValue, ht]
  obtain ⟨x, hx⟩ := hr
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact (Finset.prod_ne_zero_iff.mpr fun α hα => sub_ne_zero.mpr (hreg α hα)) hx.symm
  have hd : ∃ y : F, algebraMap F K y = ∏ α ∈ R, (rootValue t α - 1) := ⟨x, hx⟩
  have he : hd.choose = x := (algebraMap F K).injective (hd.choose_spec.trans hx.symm)
  rw [weylDiscriminant, descend, dite_eq_left hd, he]
  exact (Real.sqrt_pos.mpr (v.pos hx0)).ne'

end Toral

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The value of a character `χ` of `T_K` at the `K`-point of `T_K` attached to `t ∈ T(F)` is
`χ(t)`, the value used in `pointValues`. -/
theorem characterValue_basePoints_symm_extend {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (t : affinePoints T.toGrp (CommAlgCat.of F F)) (χ : splitCharacters F K T) :
    Lie.characterValue (A := K) χ (CartesianMonoidalCategory.toUnit _ ≫
      (basePoints F K T.toGrp).symm (GaloisPoint.extend F K T.toGrp t)) =
      pointValues F K T t (Multiplicative.ofAdd χ) := by
  have hu : CartesianMonoidalCategory.toUnit
      ((algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of (CommRingCat.of K) K))) =
      (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have h : CartesianMonoidalCategory.toUnit _ ≫
      (basePoints F K T.toGrp).symm (GaloisPoint.extend F K T.toGrp t) =
      rationalBaseChangePoint F K T t := by
    rw [hu]
    apply (Lie.affineBaseChangeEquiv F K T.toGrp K).injective
    rw [affineBaseChangeEquiv_rationalBaseChangePoint]
    exact (basePoints F K T.toGrp).apply_symm_apply (GaloisPoint.extend F K T.toGrp t)
  rw [h]
  rfl

end Points

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
  (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
  (v : AbsoluteValue F ℝ)

/-- The base change of an affine group scheme is affine. -/
local instance baseChangeIsAffineHom' {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- For admissible choices `c`, the torus `T_H` of `c` is a maximal torus of `H`. -/
theorem isMaximalTorus_inclusionH {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    IsMaximalTorus c.inclusionH := by
  obtain ⟨hH, eH, he, -, -, -⟩ := Weil.transported_coroots hd hc
  exact conjugatingIsoMaximalTorus.{u} F K H hd.reductiveH dH c.torusH c.inclusionH hH eH he

/-- For admissible choices `c` such that the centralizer of `γ = c.image` in `G(K)` lies in
`T(K)`, no root of `T` in `G` takes the value `1` at `γ`. -/
theorem rootValue_ne_one_of_centralizerLeTorus {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image)
    {α : splitCharacters F K c.torus} (hα : α ∈ rootFinset K c.inclusion) :
    rootValue (pointValues F K c.torus (pointImage c.embedding c.point)) α ≠ 1 := by
  have : Smooth G.X.hom := hd.reductive.smooth
  have hiGK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) :=
    (maximalTorusBaseChange F K G c.torus c.inclusion c.isMaximal.1 c.isMaximal.2.1).1
      c.isMaximal
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom.left := hiGK.2.1
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  have hcentK : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X,
      x * ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) =
        ((basePoints F K c.torus.toGrp).symm (GaloisPoint.extend F K _ c.image) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints c.inclusion (GaloisPoint.extend F K _ c.image)
      (basePoints F K G x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    have h2 := (mem_range_iff_basePoints c.inclusion (basePoints F K G x)).mp (hcent _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hα' : α ∈ Set.range c.rootDatum.root := by
    rw [hc.rootDatum.2.1]
    exact (mem_rootFinset (roots_baseChange_finite hd.reductive c.inclusion hTK)).mp hα
  obtain ⟨a, rfl⟩ := hα'
  have h := characterValue_root_ne_one _
    (fun s s' h => EquivariantCharacterValueDescent.eq_of_characterValue_eq hTK h)
    c.rootDatum hc.rootDatum.2.2 _ hcentK a
  rw [characterValue_basePoints_symm_extend] at h
  exact fun h' => h (Units.val_eq_one.mp h')

/-- For admissible choices `c` such that the centralizer of `γ_H` in `H(K)` lies in `T_H(K)`, no
root of `T_H` in `H` takes the value `1` at the point `δ_H = c.point`. -/
theorem rootValue_ne_one_of_centralizerLeImage {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hcentH : CentralizerLeImage F K c.inclusionH γH)
    {β : splitCharacters F K c.torusH} (hβ : β ∈ rootFinset K c.inclusionH) :
    rootValue (pointValues F K c.torusH c.point) β ≠ 1 := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hHr := hd.reductiveH
  have : Smooth H.X.hom := hHr.smooth
  have hiH := isMaximalTorus_inclusionH D q a₀ dsc dG dH ℓ pair art jH s₀ sH hd hc
  have hiHK : IsMaximalTorus
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH) :=
    (maximalTorusBaseChange F K H c.torusH c.inclusionH hiH.1 hiH.2.1).1 hiH
  have : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH).hom.hom.left := hiHK.2.1
  have hHK := hHr.baseChange_fieldPoint (algebraBaseMap F K)
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiH.1
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence K _ hHK _ hTHK _ hiHK
  have hcentK : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X,
      x * ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH).hom.hom) =
        ((basePoints F K c.torusH.toGrp).symm (GaloisPoint.extend F K _ c.point) ≫
          ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH).hom.hom) * x →
      x ∈ (SubgroupFunctor.range
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusionH)).carrier
          (Over.mk (𝟙 (Spec (CommRingCat.of K)))) := by
    intro x hx
    have h1 := (commute_iff_basePoints c.inclusionH (GaloisPoint.extend F K _ c.point)
      (basePoints F K H x)).mpr (by rwa [MulEquiv.symm_apply_apply])
    rw [affinePointsTarget_galoisExtend, hc.point] at h1
    have h2 := (mem_range_iff_basePoints c.inclusionH (basePoints F K H x)).mp (hcentH _ h1)
    rwa [MulEquiv.symm_apply_apply] at h2
  have hβ' : β ∈ Set.range P.root := by
    rw [hP.2.1]
    exact (mem_rootFinset (roots_baseChange_finite hHr c.inclusionH hTHK)).mp hβ
  obtain ⟨a, rfl⟩ := hβ'
  have h := characterValue_root_ne_one _
    (fun s s' h => EquivariantCharacterValueDescent.eq_of_characterValue_eq hTHK h)
    P hP.2.2 _ hcentK a
  rw [characterValue_basePoints_symm_extend] at h
  exact fun h' => h (Units.val_eq_one.mp h')

/-- For admissible choices `c` for `(γ_H, γ_G)` with `γ_G` strongly regular, the product
`Δ_I Δ_II Δ_III₂ Δ_IV` of `deltaQuasiSplitPart` is nonzero: `Δ_I` and `Δ_III₂` are units, and
`Δ_II`, `Δ_IV` do not vanish because no root of `T` takes the value `1` at `γ = f(δ_H)` and no
root of `T_H` takes the value `1` at `δ_H`. -/
theorem deltaQuasiSplitPart_ne_zero {γH : affinePoints H (CommAlgCat.of F F)}
    {γG : affinePoints G (CommAlgCat.of F F)} {c : QuasiSplitChoice F K L G H}
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    deltaQuasiSplitPart D q a₀ dsc pair s₀ sH v c ≠ 0 := by
  have hcent := Weil.choiceCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  have hcentH := Weil.endoscopicCentralizerLeTorus.{u} F K W L aL D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  have hiH := isMaximalTorus_inclusionH D q a₀ dsc dG dH ℓ pair art jH s₀ sH hd hc
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torus c.isMaximal.1
  have hTHK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (k := F) (E := K) c.torusH hiH.1
  have hroot : ∀ α ∈ rootFinset K c.inclusion,
      rootValue (pointValues F K c.torus (pointImage c.embedding c.point)) α ≠ 1 :=
    fun α hα => rootValue_ne_one_of_centralizerLeTorus D q a₀ dsc dG dH ℓ pair art jH s₀ sH
      hd hc hcent hα
  have hrootH : ∀ β ∈ rootFinset K c.inclusionH,
      rootValue (pointValues F K c.torusH c.point) β ≠ 1 :=
    fun β hβ => rootValue_ne_one_of_centralizerLeImage D q a₀ dsc dG dH ℓ pair art jH s₀ sH
      hd hc hcentH hβ
  have hII : deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point ≠ 0 :=
    deltaII_ne_zero _ _ (isRationalPoint_pointValues F K c.torus _) hroot
  have hIV : deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ≠ 0 :=
    div_ne_zero
      (weylDiscriminant_ne_zero v (rootFinset_isGaloisRootSet hd.reductive c.isMaximal hTK)
        (isRationalPoint_pointValues F K c.torus _) hroot)
      (weylDiscriminant_ne_zero v (rootFinset_isGaloisRootSet hd.reductiveH hiH hTHK)
        (isRationalPoint_pointValues F K c.torusH _) hrootH)
  unfold deltaQuasiSplitPart
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) hII) (Units.ne_zero _))
    (Complex.ofReal_ne_zero.mpr hIV)

end Choice

end Langlands.Endoscopy.TransferFactor
