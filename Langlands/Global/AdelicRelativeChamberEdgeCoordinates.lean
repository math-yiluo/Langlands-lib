import Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Edge coordinates of a relative positive chamber

For standard parabolics `R ⊆ Q`, the roots of `Q` outside `R` give the
coordinates of the positive chamber in `𝔞_R^Q`. The normalized edge for `α`
has coordinate `1` at `α` and `0` at the other roots of `Q`. Such edges
detect nonzero projected pair exponents at the proper vertices of Arthur's
`Γ'` integral.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

include hν in
private theorem levelProjection_eq_zero_of_mem_corootSubspace {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) {H : V T} (hH : H ∈ corootSubspace D J) :
    levelProjection hG hi ν D J H = 0 := by
  rw [← levelProjection_eq_projectionOnto hG hi hν D hJ,
    Submodule.projectionOnto_apply_of_mem_right _ hH]
  rfl

include hν in
private theorem levelProjection_eq_self_of_mem_aSpace {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) {H : V T} (hH : H ∈ aSpace T J) :
    levelProjection hG hi ν D J H = H := by
  rw [← levelProjection_eq_projectionOnto hG hi hν D hJ,
    Submodule.projectionOnto_apply_of_mem_left _ hH]

/-- Every simple root of `J` outside `I` labels a unique normalized edge in `𝔞_I^J`. -/
def RelativeChamberEdgeCoordinatesStatement : Prop := by
  classical
  exact ∀ {I J : Set (characterLattice T)}, I ⊆ J → J ⊆ simpleRelativeRoots i ν →
    ∀ α ∈ J, α ∉ I → ∃! H : V T,
      (∀ root ∈ I, eval T root H = 0) ∧ levelProjection hG hi ν D J H = 0 ∧
      ∀ root ∈ J, root ∉ I → eval T root H = if root = α then 1 else 0

include hν in
/-- Project the dual basis to the coroot span of `J`, preserving evaluation on `J`. -/
theorem relativeChamberEdgeCoordinates :
    RelativeChamberEdgeCoordinatesStatement (ν := ν) hG hi D := by
  classical
  intro I J hIJ hJ α hα hαI
  let := finite_indivisibleRoots hG hi
  let P := rootPairing hG hi D
  let b := base hG hi hν D
  let index (root : characterLattice T) (hr : root ∈ simpleRelativeRoots i ν) : b.support :=
    ⟨⟨root, simpleRelativeRoots_subset_indivisibleRoots hG hi ν hr⟩,
      (mem_support_base hG hi hν D).mpr hr⟩
  let a := index α (hJ hα)
  let H₀ := P.flip.toPerfPair.symm (b.toWeightBasis.dualBasis a)
  let H := (H₀ : V T) - levelProjection hG hi ν D J H₀
  have hroot (root : characterLattice T) (hr : root ∈ J) :
      eval T root H = if root = α then 1 else 0 := by
    let c := index root (hJ hr)
    have hproj := (mem_rootAnnihilator J _).mp
      (levelProjection_mem_rootAnnihilator hG hi D hν hJ H₀) root hr
    have hpair : eval T root (H₀ : V T) = P.flip.toPerfPair H₀ (b.toWeightBasis c) := by
      rw [RootPairing.Base.toWeightBasis_apply, eval_eq_pair]
      rfl
    rw [show H = (H₀ : V T) - levelProjection hG hi ν D J H₀ from rfl, map_sub, hproj, sub_zero,
      hpair, LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]
    simp only [c, a, index, Subtype.mk.injEq]
  have hcor : H ∈ corootSubspace D J := sub_levelProjection_mem_span hG hi D J H₀
  have hzero := levelProjection_eq_zero_of_mem_corootSubspace hG hi hν D hJ hcor
  refine ⟨H, ⟨fun root hr => ?_, hzero, fun root hr _ => hroot root hr⟩, ?_⟩
  · rw [hroot root (hIJ hr), ite_eq_right (fun eq : root = α => hαI (eq ▸ hr))]
  · intro Y hY
    have hcor' : Y - H ∈ corootSubspace D J := by
      have h := sub_levelProjection_mem_span hG hi (ν := ν) D J (Y - H)
      rwa [map_sub, hY.2.1, hzero, sub_self, sub_zero] at h
    have hann : Y - H ∈ aSpace T J := by
      apply (mem_rootAnnihilator J _).mpr
      intro root hr
      rw [map_sub, hroot root hr]
      by_cases h : root ∈ I
      · rw [hY.1 root h, ite_eq_right (fun eq : root = α => hαI (eq ▸ h)), sub_zero]
      · rw [hY.2.2 root hr h, sub_self]
    exact sub_eq_zero.mp <|
      (Submodule.disjoint_def.mp (isCompl_corootSubspace_aSpace hG hi hν D hJ).disjoint)
        _ hcor' hann

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

/-- Nonvanishing of the normalized pair exponent on the edges of `𝔞_R^Q` excludes zero from
the exponents attached to proper intermediate vertices of the `Γ'` integral. -/
theorem relativeGammaTermExponent_ne_zero_of_edge {J J' : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (hproper : J' ⊂ J)
    (R : StandardIndex F G i ν) (hR : R.1 ⊆ J')
    (x y : ComplexCharacterParameter F ((StandardParabolicFamily.ofMaximalSplitTorus
      hG i hi ν hν).P R))
    (hedge : ∀ α ∈ J, α ∉ R.1 → ∀ H : V T,
      (∀ root ∈ R.1, eval T root H = 0) → levelProjection hG hi ν D J H = 0 →
      (∀ root ∈ J, root ∉ R.1 → eval T root H = if root = α then 1 else 0) →
      relativeTruncatedInnerProductExponent F i ν hG hi hν D J R x y H ≠ 0) :
    relativeGammaTermExponent F i ν hG hi hν D J J' R x y ≠ 0 := by
  classical
  obtain ⟨α, hα, hα'⟩ := Set.exists_of_ssubset hproper
  obtain ⟨H, hH, -⟩ := relativeChamberEdgeCoordinates hG hi hν D hproper.le hJ α hα hα'
  have hfix := levelProjection_eq_self_of_mem_aSpace hG hi hν D
    (hproper.le.trans hJ) ((mem_rootAnnihilator J' H).mpr hH.1)
  have hRzero (root : characterLattice T) (hr : root ∈ R.1) := hH.1 root (hR hr)
  have heval (root : characterLattice T) (hr : root ∈ J) (_ : root ∉ R.1) :
      eval T root H = if root = α then 1 else 0 := by
    by_cases hr' : root ∈ J'
    · rw [hH.1 root hr', ite_eq_right (fun eq : root = α => hα' (eq ▸ hr'))]
    · exact hH.2.2 root hr hr'
  have h := hedge α hα (fun ha => hα' (hR ha)) H hRzero hH.2.1 heval
  intro hz
  apply h
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let := fam.affineP R
  let := fam.finiteTypeP R
  let L : V T →ₗ[ℝ] ℂ :=
    (complexParameterPairing F (fam.P R)
      (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F (fam.P R))).comp
        (toCharacterDual F i ν R.1)
  have hh : L (levelProjection hG hi ν D J' (H - levelProjection hG hi ν D J H)) = 0 :=
    DFunLike.congr_fun hz H
  change L (H - levelProjection hG hi ν D J H) = 0
  rw [hH.2.1, sub_zero, hfix] at hh
  rwa [hH.2.1, sub_zero]

/-- The vertex with all root coordinates constrained contributes exponent zero. -/
theorem relativeGammaTermExponent_same_level {J : Set (characterLattice T)}
    (hJ : J ⊆ simpleRelativeRoots i ν) (R : StandardIndex F G i ν)
    (x y : ComplexCharacterParameter F ((StandardParabolicFamily.ofMaximalSplitTorus
      hG i hi ν hν).P R)) :
    relativeGammaTermExponent F i ν hG hi hν D J J R x y = 0 := by
  apply LinearMap.ext
  intro H
  have h := levelProjection_eq_zero_of_mem_corootSubspace hG hi hν D hJ
    (sub_levelProjection_mem_span hG hi (ν := ν) D J H)
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let := fam.affineP R
  let := fam.finiteTypeP R
  let L : V T →ₗ[ℝ] ℂ :=
    (complexParameterPairing F (fam.P R)
      (x + parameterConj F _ y - (2 : ℂ) • halfModulusParameter F (fam.P R))).comp
        (toCharacterDual F i ν R.1)
  change L (levelProjection hG hi ν D J (H - levelProjection hG hi ν D J H)) = 0
  rw [h, map_zero]

end Langlands.Global
