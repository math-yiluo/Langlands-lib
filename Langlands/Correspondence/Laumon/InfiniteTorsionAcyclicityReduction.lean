import Langlands.Correspondence.Laumon.InfiniteTorsionKernelChart

/-!
# Universal local acyclicity of the torsion Fourier kernel from the transport properties

This file proves `Langlands.Henniart.Laumon.InfiniteFourierTorsionAcyclicity k` for a finite
field `k`, assuming the six transport properties of local acyclicity stated in
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`. Over the affine chart of the dual
projective line the kernel is a lisse Artin–Schreier sheaf. Over the chart at infinity it is
`j_! ℒ_ψ(x / z)` (`Langlands.AlgebraicGeometry.nonempty_iso_upperStar_infiniteFourierTorsionKernel`),
which is locally acyclic by `Langlands.AlgebraicGeometry.isLocallyAcyclicRelative_infinityKernelSheaf`.
A base change `Y ⟶ ℙ¹_k` is reduced to the two charts through open immersions.
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Etale

section ChartReduction

/-- **Reduction to a chart.** Let `C : U ⟶ D` be an open immersion and `g : Y ⟶ D`. If for every
`g' : Y' ⟶ U` the projection `𝔸¹_{Y'} ⟶ Y'` is locally acyclic relative to the pullback of an
abelian sheaf `S` on `𝔸¹_D` along `𝔸¹_{g' ≫ C}`, then the base change `𝔸¹_D ×_D Y ⟶ Y` is
locally acyclic relative to the pullback of `S` at every geometric point lying over `U`. -/
lemma isLocallyAcyclicAtRelative_pullback_of_chart (hR : LocallyAcyclicRetractStatement.{u})
    (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (hT : LocallyAcyclicTargetOpenImmersionStatement.{u})
    {D U Y : Scheme.{u}} (C : U ⟶ D) [IsOpenImmersion C] (g : Y ⟶ D)
    (S : Sheaf (𝔸(PUnit.{u + 1}; D)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (hloc : ∀ {Y' : Scheme.{u}} (g' : Y' ⟶ U),
      IsLocallyAcyclicRelative (𝔸(PUnit.{u + 1}; Y') ↘ Y')
        ((AffineSpace.map PUnit.{u + 1} (g' ≫ C))^*[AddCommGrpCat.{u + 1}].obj S))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (𝔸(PUnit.{u + 1}; D) ↘ D) g)
    (hx : (x ≫ pullback.snd _ g ≫ g).base (IsLocalRing.closedPoint Ω) ∈ C.opensRange) :
    IsLocallyAcyclicAtRelative (pullback.snd (𝔸(PUnit.{u + 1}; D) ↘ D) g) x
      ((pullback.fst (𝔸(PUnit.{u + 1}; D) ↘ D) g)^*[AddCommGrpCat.{u + 1}].obj S) := by
  let Y' := g ⁻¹ᵁ C.opensRange
  have hr : Set.range (Y'.ι ≫ g).base ⊆ Set.range C.base := by
    rintro _ ⟨y, rfl⟩
    have h : y ∈ (Y'.ι ≫ g) ⁻¹ᵁ C.opensRange := by
      rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
      trivial
    exact h
  let g' := IsOpenImmersion.lift C (Y'.ι ≫ g) hr
  have hg' : g' ≫ C = Y'.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  let ε : 𝔸(PUnit.{u + 1}; Y'.toScheme) ⟶ pullback (𝔸(PUnit.{u + 1}; D) ↘ D) g :=
    pullback.lift (AffineSpace.map PUnit.{u + 1} (Y'.ι ≫ g))
      (𝔸(PUnit.{u + 1}; Y'.toScheme) ↘ Y'.toScheme ≫ Y'.ι)
      (by rw [AffineSpace.map_over, Category.assoc])
  have sq : IsPullback ε (𝔸(PUnit.{u + 1}; Y'.toScheme) ↘ Y'.toScheme) (pullback.snd _ g) Y'.ι :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact AffineSpace.isPullback_map _)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have : IsOpenImmersion ε := MorphismProperty.of_isPullback sq.flip inferInstance
  have hy : Set.range (x ≫ pullback.snd _ g).base ⊆ Set.range Y'.ι.base := by
    rintro _ ⟨q, rfl⟩
    obtain rfl : q = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    rw [Scheme.Opens.range_ι]
    exact hx
  let x' := sq.lift x (IsOpenImmersion.lift Y'.ι (x ≫ pullback.snd _ g) hy)
    (IsOpenImmersion.lift_fac _ _ _).symm
  have hx' : x' ≫ ε = x := sq.lift_fst _ _ _
  rw [← hx']
  refine (hS ε _ x' _).1 ?_
  rw [sq.w]
  refine (hT _ Y'.ι x' _).2 ?_
  have heq : ε ≫ pullback.fst _ g = AffineSpace.map PUnit.{u + 1} (g' ≫ C) := by
    rw [pullback.lift_fst, hg']
  refine isLocallyAcyclicAtRelative_of_iso hR _ x'
    (((Etale.upperStarComp AddCommGrpCat.{u + 1} ε (pullback.fst _ g)).app S).symm ≪≫
      eqToIso (by rw [heq])) ?_
  exact hloc g' Ω x'

end ChartReduction

section Final

variable {k : Type u} [Field k] [Fintype k]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The point `(x, w) : 𝔸¹_{Y₀} ⟶ A × A'` attached to `w : Y₀ ⟶ A'`. -/
def affineChartPlanePoint {Y₀ : Scheme.{u}} (w : Y₀ ⟶ 𝔸¹[k]) :
    𝔸(PUnit.{u + 1}; Y₀) ⟶ pullback (𝔸¹[k] ↘ Spec (.of k)) (𝔸¹[k] ↘ Spec (.of k)) :=
  pullback.lift
    (AffineSpace.homOfVector (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ w ≫ 𝔸¹[k] ↘ Spec (.of k))
      fun _ ↦ relCoord Y₀)
    (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ w) (by rw [AffineSpace.homOfVector_over, Category.assoc])

omit [Fintype k] in
/-- Over the affine chart, `𝔸¹_{Y₀} ⟶ 𝔸¹_{ℙ¹_k}` factors through `A × A'`. -/
lemma affineChartMap_eq {Y₀ : Scheme.{u}} (w : Y₀ ⟶ 𝔸¹[k]) :
    AffineSpace.map PUnit.{u + 1} (w ≫ ProjectiveLine.affineChart (Spec (.of k))) =
      affineChartPlanePoint w ≫ fourierPlaneChartOpen k := by
  refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
  · simp only [Category.assoc, AffineSpace.map_over, fourierPlaneChartOpen,
      fourierPlaneChartOpen_snd_assoc, affineChartPlanePoint, pullback.lift_snd_assoc]
  · rw [AffineSpace.map_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      fourierPlaneChartOpen_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      affineChartPlanePoint, pullback.lift_fst, AffineSpace.homOfVector_appTop_coord]

variable {T : Type (u + 1)} [CommRing T] [Finite T] [Invertible (Fintype.card k : T)]

/-- **The affine chart.** Over the affine chart of `ℙ¹_k` the kernel is the lisse sheaf
`ℒ_ψ(x y)`, so the projection is locally acyclic relative to its pullback. -/
lemma isLocallyAcyclicRelative_affineChart (hR : LocallyAcyclicRetractStatement.{u})
    (ψ : AddChar k T) {Y₀ : Scheme.{u}} (w : Y₀ ⟶ 𝔸¹[k]) :
    IsLocallyAcyclicRelative (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)
      ((AffineSpace.map PUnit.{u + 1} (w ≫ ProjectiveLine.affineChart (Spec (.of k))))^*[
        AddCommGrpCat.{u + 1}].obj
          (forgetSheaf (Langlands.Henniart.Laumon.infiniteFourierTorsionKernel k T ψ))) := by
  intro Ω _ _ x
  let L := (fourierPairingPoint k)^*[ModuleCat.{u + 1} T].obj (artinSchreierSheaf ψ)
  have e : Langlands.Henniart.Laumon.infiniteFourierTorsionKernel k T ψ =
      (fourierPlaneChartOpen k)_!open[ModuleCat.{u + 1} T].obj L := rfl
  have : Scheme.IsLocallyConstantSheaf L :=
    Scheme.IsLocallyConstantSheaf.upperStar (fourierPairingPoint k) (artinSchreierSheaf ψ)
  have : Scheme.IsLocallyConstantSheaf
      ((affineChartPlanePoint w)^*[ModuleCat.{u + 1} T].obj L) :=
    Scheme.IsLocallyConstantSheaf.upperStar (affineChartPlanePoint w) L
  refine isLocallyAcyclicAtRelative_of_iso hR _ x (upperStarForgetSheafIso _ _ ≪≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).mapIso
      ((Etale.upperStar (ModuleCat.{u + 1} T)
          (AffineSpace.map PUnit.{u + 1} (w ≫ ProjectiveLine.affineChart (Spec (.of k))))).mapIso
          (eqToIso e) ≪≫
        upperStarLowerShriekIsoOfFactor (fourierPlaneChartOpen k) (affineChartPlanePoint w) _
          (affineChartMap_eq w) L)) ?_
  exact isLocallyAcyclicRelative_forgetSheaf_of_smooth _ (ringChar T) ringChar_pos
    ringChar.Nat.cast_ringChar
    (isUnit_ringChar_appTop (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ w ≫ 𝔸¹[k] ↘ Spec (.of k)))
    ((affineChartPlanePoint w)^*[ModuleCat.{u + 1} T].obj L) Ω x

end Final

/-- **The torsion acyclicity from the transport properties.** If local acyclicity passes to
retracts, is local for open immersions of source and target, passes through finite direct
images and universal homeomorphisms, and depends only on the restrictions to the varieties of
vanishing cycles for sheaves with zero stalk, then the zero-extended torsion Artin–Schreier
kernel is universally locally acyclic over the dual projective line. -/
theorem infiniteFourierTorsionAcyclicity_of_transport
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (hT : LocallyAcyclicTargetOpenImmersionStatement.{u})
    (hF : LocallyAcyclicFiniteDirectImageStatement.{u})
    (hU : LocallyAcyclicUniversalHomeomorphismStatement.{u})
    (hC : LocallyAcyclicVanishingCyclesComparisonStatement.{u}) (k : Type u) [Field k]
    [Fintype k] : Langlands.Henniart.Laumon.InfiniteFourierTorsionAcyclicity k := by
  intro T _ _ _ ψ ⟨a, ha⟩ Y g
  dsimp only
  intro Ω _ _ x
  have hq : (x ≫ pullback.snd _ g ≫ g).base (IsLocalRing.closedPoint Ω) ∈
      (ProjectiveLine.affineChart (Spec (.of k))).opensRange ⊔
        (ProjectiveLine.infinityChart (Spec (.of k))).opensRange := by
    rw [ProjectiveLine.opensRange_affineChart_sup_opensRange_infinityChart]
    trivial
  rcases (TopologicalSpace.Opens.mem_sup).1 hq with hA | hI
  · exact isLocallyAcyclicAtRelative_pullback_of_chart hR hS hT
      (ProjectiveLine.affineChart (Spec (.of k))) g _
      (fun w ↦ isLocallyAcyclicRelative_affineChart hR ψ w) x hA
  · refine isLocallyAcyclicAtRelative_pullback_of_chart hR hS hT
      (ProjectiveLine.infinityChart (Spec (.of k))) g _ (fun w Ω' _ _ x' ↦ ?_) x hI
    obtain ⟨e⟩ := nonempty_iso_upperStar_infiniteFourierTorsionKernel w ψ
    exact isLocallyAcyclicAtRelative_of_iso hR _ x' (upperStarForgetSheafIso _ _ ≪≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).mapIso e)
      (isLocallyAcyclicRelative_infinityKernelSheaf (infinityChartBase w) (infinityChartCoord w)
        hR hS hF hU hC ψ ha Ω' x')

end Langlands.AlgebraicGeometry
