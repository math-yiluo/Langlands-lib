import Langlands.Global.AdelicNestedLeviRootPresentation
import Langlands.Global.AdelicNestedLeviParameterEquivalence
import Langlands.Global.AdelicEisensteinAmbientParametersProof
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.GroupScheme.Rational.RootKernelTorus
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterAssembly

/-! # Common regular parameters for a Bruhat summand and its Levi Eisenstein series -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Set TensorProduct
open scoped CategoryTheory.MonObj TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints RealTorusSpace Langlands.Plancherel
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

section Forms

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {iH : T.toGrp ⟶ H} [Mono i.hom.hom.left] [Mono iH.hom.hom.left]
  [Fintype (relativeWeylGroup i)] [Fintype (relativeWeylGroup iH)]
  [IsAffineHom H.X.hom]

private theorem leviform_root_scale (hT : IsSplitTorus T.toGrp) (v : H ⟶ G)
    (hv : iH ≫ v = i) (D : RelativeRootReflectionData iH) :
    ∃ c : relativeRoots iH → ℝ, (∀ β, 0 < c β) ∧ ∀ β x,
      relativeWeylInvariantForm iH hT x ((1 : ℝ) ⊗ₜ[ℤ] β.val) =
        c β * relativeWeylInvariantForm i hT x ((1 : ℝ) ⊗ₜ[ℤ] β.val) := by
  let B := relativeWeylInvariantForm i hT
  let C := relativeWeylInvariantForm iH hT
  have hB : IsWeylInvariantInnerProduct iH B := by
    refine ⟨relativeWeylInvariantForm_symm i hT, fun _ => relativeWeylInvariantForm_pos i hT, ?_⟩
    intro w x y
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    let n' := normalizerPointsMap iH v i hv n
    have hact (x : Vstar T) : relativeWeylRealCharacterAction iH (QuotientGroup.mk n) x =
        relativeWeylRealCharacterAction i (QuotientGroup.mk n') x := by
      induction x using TensorProduct.inductionOn with
      | tmul s χ =>
        simp only [relativeWeylRealCharacterAction_tmul, relativeWeylCharacterAction_mk, n',
          weylAction_normalizerPointsMap]
      | add x y hx hy => simp only [map_add, hx, hy]
    change B (relativeWeylRealCharacterAction iH (QuotientGroup.mk n) x)
      (relativeWeylRealCharacterAction iH (QuotientGroup.mk n) y) = B x y
    rw [hact x, hact y]
    exact relativeWeylInvariantForm_invariant i hT _ x y
  have hC : IsWeylInvariantInnerProduct iH C :=
    ⟨relativeWeylInvariantForm_symm iH hT, fun _ => relativeWeylInvariantForm_pos iH hT,
      relativeWeylInvariantForm_invariant iH hT⟩
  let root (β : relativeRoots iH) : Vstar T := (1 : ℝ) ⊗ₜ[ℤ] β.val
  have hBpos (β : relativeRoots iH) : 0 < B (root β) (root β) :=
    hB.2.1 _ (D.one_tmul_ne_zero iH β)
  have hCpos (β : relativeRoots iH) : 0 < C (root β) (root β) :=
    hC.2.1 _ (D.one_tmul_ne_zero iH β)
  refine ⟨fun β => C (root β) (root β) / B (root β) (root β),
    fun β => div_pos (hCpos β) (hBpos β), ?_⟩
  intro β x
  change C x (root β) = C (root β) (root β) / B (root β) (root β) * B x (root β)
  rw [div_mul_eq_mul_div, eq_div_iff (hBpos β).ne']
  have hb := D.coroot_mul_form iH B hB β x
  have hc := D.coroot_mul_form iH C hC β x
  change _ * B (root β) (root β) = 2 * B x (root β) at hb
  change _ * C (root β) (root β) = 2 * C x (root β) at hc
  linear_combination (C (root β) (root β) / 2) * hb - (B (root β) (root β) / 2) * hc

end Forms

namespace StandardParabolicFamily.StandardBruhatConstantTermData

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J L : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I J)

private local instance : IsAffineHom (fam.M J).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

local instance : Mono (fam.torus J).hom.hom.left :=
  (NestedLeviParabolic.standardLeviTorusData (fam := fam) (J := J)).1.isSplitSubtorus.mono

omit [NumberField F] in
private theorem inverseWeyl_positive_leviRoot (w : b.Index)
    {β : characterLattice fam.T} (hβ : β ∈ positiveRelativeRoots (fam.torus J) fam.ν) :
    schemeWeylCharacterAction fam.i w.val⁻¹ β ∈ positiveRelativeRoots fam.i fam.ν := by
  classical
  let : Fintype (SimpleRoot fam.i fam.ν) :=
    (fam.isSplitTorus_torus.finite_simpleRelativeRoots fam.i fam.ν).fintype
  obtain ⟨_, _, hSimple, _⟩ := NestedLeviParabolic.standardLeviTorusData (fam := fam) (J := J)
  let v := fam.l J ≫ fam.p J
  have hv := ((fam.isCompatible J).levi.isClosedSubgroup.comp
    (fam.isCompatible J).parabolic.isClosedSubgroup).isRepresentedBy_range
  have hroots : relativeRoots (fam.torus J) ⊆ relativeRoots fam.i :=
    relativeRoots_subset_of_factor (j := v) hv (fam.torus J) (fam.torus_comp J)
  refine ⟨schemeWeylCharacterAction_mem_relativeRoots w.val⁻¹ (hroots hβ.1), ?_⟩
  let W := schemeWeylCharacterAction fam.i w.val⁻¹
  change 0 < latticePairing fam.T (W β) fam.ν
  refine positiveRelativeRoots_induction (fam.torus J) fam.ν
    (P := fun α => 0 < latticePairing fam.T (W α) fam.ν) ?_ ?_ hβ
  · intro α hα
    have hJ : α ∈ J.val := hSimple ▸ hα
    let a : SimpleRoot fam.i fam.ν := ⟨α, J.property hJ⟩
    have ha : a ∈ fam.simpleRootsOfIndex J := by
      apply (val_mem_rootSet fam.i fam.ν _ a).mp
      rw [show rootSet fam.i fam.ν (fam.simpleRootsOfIndex J) = J.val from
        congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)]
      exact hJ
    have hm := isMinimal_inv b.system w.property
    have hl := ((minimalityLengthCriterion_proof b.system) (fam.simpleRootsOfIndex I)
      (fam.simpleRootsOfIndex J) w.val⁻¹).mp hm
    exact ((b.realizes.2.2.1 w.val⁻¹ a).mp (hl.2 a ha)).2
  · intro a₁ ha₁ a₂ ha₂ h₁ h₂
    simpa only [map_add, LinearMap.add_apply] using add_pos h₁ h₂

section Parameters

variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {H H' : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
private theorem torusRestriction_parameterRestrict (s : A.toGrp ⟶ H') (j : H' ⟶ H)
    (lam : ComplexCharacterParameter F H) :
    realParameterRestriction s (parameterRealPart F H' (parameterRestrict j lam)) =
      realParameterRestriction (s ≫ j) (parameterRealPart F H lam) := by
  induction lam using TensorProduct.inductionOn with
  | tmul c χ =>
    change realParameterRestriction s (parameterRealPart F H' (c ⊗ₜ[ℤ] characterRestrict j χ)) = _
    simp only [parameterRealPart_tmul, realParameterRestriction, AlgebraTensorModule.map_tmul,
      LinearMap.id_apply, characterRestrict_comp]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Parameters

variable [Fintype (relativeWeylGroup fam.i)] [Fintype (relativeWeylGroup (fam.torus J))]
  [Mono (CommGroupScheme.groupHom (fam.f I)).hom.hom.left]
  [Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left]
  (w : b.Index) (t : NestedLeviParabolic fam L J) (j : t.P ⟶ fam.P L)
  (l₀ : fam.M L ⟶ t.P) (c : fam.M L ⟶ fam.M I) (π : fam.P L ⟶ fam.M L)

local notation "hAI" => fam.isSplitTorus_splitComponent I
local notation "hAL" => fam.isSplitTorus_splitComponent L
local notation "hT" => fam.isSplitTorus_torus
local notation "Psrc" => fam.P I
local notation "innerRoot(" hLJ ", " hj ", " hl ", " hlR ")" =>
  t.standardRootPresentation j l₀ hLJ hj hl hlR

/-- For the intrinsic root presentation of a Bruhat summand, any prescribed regularity
threshold is reached after transporting sufficiently regular ambient source parameters. -/
def NestedLeviRegularRegionStatement : Prop :=
  have := ‹NumberField F›;
  ∀ (hLJ : L ≤ J) (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) (hl : l₀ ≫ j = fam.l L)
    (hlR : IsRationalLeviSubgroup l₀),
    fam.l L ≫ π = 𝟙 (fam.M L) →
    IsWeylConjugation (fam.p I) (fam.l I) (fam.p L) (fam.l L) (b.lift w).val c →
    haveI : Mono (innerRoot(hLJ, hj, hl, hlR)).data.i.hom.hom.left :=
      inferInstanceAs (Mono (fam.torus J).hom.hom.left)
    haveI : Fintype (relativeWeylGroup (innerRoot(hLJ, hj, hl, hlR)).data.i) := inferInstanceAs
      (Fintype (relativeWeylGroup (fam.torus J)))
    haveI : Mono (CommGroupScheme.groupHom (innerRoot(hLJ, hj, hl, hlR)).data.f).hom.hom.left :=
      inferInstanceAs
      (Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left)
    ∀ S : ℝ, ∃ R : ℝ, ∀ lam : ComplexCharacterParameter F Psrc,
      (fam.standardPresentation I).IsRegularParameter hAI hT R lam →
      (innerRoot(hLJ, hj, hl, hlR)).IsRegularParameter hAL hT S
        (parameterRestrict j (weylParameter (fam.l I) c π lam))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 450000 in
theorem nestedLeviRegularRegion : b.NestedLeviRegularRegionStatement w t j l₀ c π := by
  classical
  intro hLJ hj hl hlR hπ hConj S
  let r := fam.standardPresentation I
  let : Mono (innerRoot(hLJ, hj, hl, hlR)).data.i.hom.hom.left :=
    inferInstanceAs (Mono (fam.torus J).hom.hom.left)
  let : Fintype (relativeWeylGroup (innerRoot(hLJ, hj, hl, hlR)).data.i) := inferInstanceAs
    (Fintype (relativeWeylGroup (fam.torus J)))
  let : Mono (CommGroupScheme.groupHom (innerRoot(hLJ, hj, hl, hlR)).data.f).hom.hom.left :=
    inferInstanceAs (Mono (CommGroupScheme.groupHom (fam.f L)).hom.hom.left)
  let M := fam.M J
  let q := fam.l J ≫ fam.p J
  let gRed := (fam.isCompatible J).levi.isConnectedReductive
  let iM := fam.torus J
  let n := b.lift w
  let B := relativeWeylInvariantForm fam.i hT
  let C := relativeWeylInvariantForm iM hT
  let W := schemeWeylCharacterAction fam.i w.val⁻¹
  let Weyl := relativeWeylRealCharacterAction fam.i
  let tr := (parameterRestrict j).comp (weylParameter (fam.l I) c π)
  let : Mono ((Grp.forget _).map (fam.p I)) :=
    (fam.isCompatible I).parabolic.isClosedSubgroup.mono_overHom
  let : Mono (fam.p I) := (Grp.forget _).mono_of_mono_map (f := fam.p I) ‹_›
  let : IsIso c := hConj.isIso
  obtain ⟨e, he, _⟩ := t.nestedLeviParameterRestriction j hLJ hj
  obtain ⟨e', he'⟩ := exists_weylParameter_linearEquiv (fam.l I) (fam.l L)
    (fam.isCompatible I).levi (fam.isCompatible L).levi c π hπ
  have hsurj : Function.Surjective tr := by
    dsimp only [tr]
    rw [← he, ← he']
    exact e.surjective.comp e'.surjective
  have hiM := (NestedLeviParabolic.standardLeviTorusData (fam := fam) (J := J)).1
  obtain ⟨D, _⟩ := relativeRootReflectionExistence F M gRed fam.T iM hiM
  obtain ⟨d, hd, hscale⟩ := leviform_root_scale hT q (fam.torus_comp J) D
  let : Fintype (relativeRoots iM) := (fam.isSplitTorus_torus.finite_relativeRoots iM).fintype
  let R := ∑ β : relativeRoots iM, max (S / d β) 0
  have hthreshold (β : relativeRoots iM) : S / d β ≤ R :=
    (le_max_left _ _).trans (Finset.single_le_sum
      (f := fun ζ => max (S / d ζ) 0) (fun ζ _ => le_max_right _ _) (Finset.mem_univ β))
  have hTorus : fam.torus L ≫ l₀ ≫ t.p = iM := by
    apply ((fam.isCompatible J).levi.isClosedSubgroup.comp
      (fam.isCompatible J).parabolic.isClosedSubgroup).isRepresentedBy_range.hom_ext
    simp only [iM, Category.assoc, fam.torus_comp, ← hj, ← Category.assoc l₀ j, hl]
  have hsource (lam : ComplexCharacterParameter F Psrc) :=
    eisensteinAmbientParameterLift F G Psrc (fam.M I) (fam.A I) (fam.p I) (fam.l I) (fam.a I)
      r hAI hT (fam.torus I) fam.connectedReductive (fam.torus_comp I) (parameterRealPart F Psrc lam)
  have htarget (mu : ComplexCharacterParameter F t.P) :
      realParameterRestriction (fam.torus L ≫ l₀) (parameterRealPart F t.P mu) =
        weylCharacterRestrictionLift hAL hT (fam.f L) iM
          (realParameterRestriction (fam.a L ≫ l₀) (parameterRealPart F t.P mu)) :=
    eisensteinAmbientParameterLift F M t.P (fam.M L) (fam.A L) t.p l₀ (fam.a L)
      (innerRoot(hLJ, hj, hl, hlR)) hAL hT (fam.torus L) gRed hTorus (parameterRealPart F t.P mu)
  let x (lam : ComplexCharacterParameter F Psrc) :=
    realParameterRestriction (fam.torus I ≫ fam.l I) (parameterRealPart F Psrc lam)
  let y (mu : ComplexCharacterParameter F t.P) :=
    realParameterRestriction (fam.torus L ≫ l₀) (parameterRealPart F t.P mu)
  have hTransport (lam : ComplexCharacterParameter F Psrc) : y (tr lam) = Weyl w.val (x lam) := by
    change realParameterRestriction (fam.torus L ≫ l₀)
      (parameterRealPart F t.P (parameterRestrict j (weylParameter (fam.l I) c π lam))) = _
    rw [torusRestriction_parameterRestrict, Category.assoc, hl]
    have hw := eisensteinAmbientWeylParameter F G Psrc (fam.M I) (fam.P L) (fam.M L)
      fam.T fam.i (fam.p I) (fam.l I) (fam.p L) (fam.l L) (fam.torus I) (fam.torus L) π
      n c (fam.torus_comp I) (fam.torus_comp L) hπ hConj lam
    rwa [b.lift_spec w] at hw
  have hWeyl (lam : ComplexCharacterParameter F Psrc) (β : characterLattice fam.T) :
      B (y (tr lam)) ((1 : ℝ) ⊗ₜ[ℤ] β) = B (x lam) ((1 : ℝ) ⊗ₜ[ℤ] W β) := by
    rw [hTransport]
    have h := relativeWeylInvariantForm_invariant fam.i hT w.val⁻¹ (Weyl w.val (x lam))
      ((1 : ℝ) ⊗ₜ[ℤ] β)
    have hinv : Weyl w.val⁻¹ (Weyl w.val (x lam)) = x lam := by
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [show relativeWeylRealCharacterAction fam.i w.val⁻¹
      (Weyl w.val (x lam)) = x lam from hinv, relativeWeylRealCharacterAction_tmul] at h
    exact h.symm
  refine ⟨R, fun lam hreg α hα => ?_⟩
  obtain ⟨hαne, β, hβ, hβα⟩ := hα
  let β₀ : relativeRoots iM := ⟨β, hβ.1⟩
  have hβpos : W β ∈ positiveRelativeRoots fam.i fam.ν := b.inverseWeyl_positive_leviRoot w hβ
  have hsrcForm (z : ComplexCharacterParameter F Psrc) := weylInducedCharacterForm_root_inequality_iff
    hAI hT (fam.f I) fam.i (realParameterRestriction (fam.a I ≫ fam.l I) (parameterRealPart F Psrc z))
    (W β)
  have htgtForm (u : ComplexCharacterParameter F t.P) := weylInducedCharacterForm_root_inequality_iff
    hAL hT (fam.f L) iM (realParameterRestriction (fam.a L ≫ l₀) (parameterRealPart F t.P u)) β
  have hβα' : characterRestrict (CommGroupScheme.groupHom (fam.f L)) β = α := hβα
  have hn : characterRestrict (CommGroupScheme.groupHom (fam.f I)) (W β) ≠ 0 := by
    intro hz
    obtain ⟨u, hu⟩ := (innerRoot(hLJ, hj, hl, hlR)).exists_regularParameter hAL hT 0
    obtain ⟨z, rfl⟩ := hsurj u
    have hpos := (htgtForm (tr z) 0).mpr (by rw [hβα']; exact hu α ⟨hαne, β, hβ, hβα⟩)
    rw [← htarget (tr z)] at hpos
    change 0 < C (y (tr z)) ((1 : ℝ) ⊗ₜ[ℤ] β₀.val) at hpos
    rw [hscale β₀, hWeyl] at hpos
    have hlt : 0 < B (x z) ((1 : ℝ) ⊗ₜ[ℤ] W β) :=
      pos_of_mul_pos_right hpos (hd β₀).le
    change 0 < B (realParameterRestriction (fam.torus I ≫ fam.l I)
      (parameterRealPart F Psrc z)) _ at hlt
    rw [hsource z] at hlt
    have hzero := (hsrcForm z 0).mp hlt
    simp only [hz, tmul_zero, map_zero, lt_self_iff_false] at hzero
  have hlarge := (hsrcForm lam R).mpr (hreg _ ⟨hn, W β, hβpos, rfl⟩)
  rw [← hsource lam] at hlarge
  change R < B (x lam) ((1 : ℝ) ⊗ₜ[ℤ] W β₀.val) at hlarge
  have hlt := (div_lt_iff₀ (hd β₀)).mp ((hthreshold β₀).trans_lt hlarge)
  have hc : S < C (y (tr lam)) ((1 : ℝ) ⊗ₜ[ℤ] β₀.val) := by
    rw [hscale β₀, hWeyl, mul_comm]
    exact hlt
  change S < C (realParameterRestriction (fam.torus L ≫ l₀) (parameterRealPart F t.P (tr lam))) _ at hc
  rw [htarget (tr lam)] at hc
  have hlocal := (htgtForm (tr lam) S).mp hc
  rw [hβα'] at hlocal
  change S < weylInducedCharacterForm hAL hT (fam.f L) iM
    (realParameterRestriction (fam.a L ≫ l₀) (parameterRealPart F t.P (tr lam)))
    ((1 : ℝ) ⊗ₜ[ℤ] α)
  exact hlocal

end StandardParabolicFamily.StandardBruhatConstantTermData

end Langlands.Global
