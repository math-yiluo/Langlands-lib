import Langlands.AbelianScheme.RegularModel.TwoSectionResolution
import Langlands.AbelianScheme.RegularModel.ConormalVanishing
import Langlands.AbelianScheme.RegularModel.ModelAmpleSpreading
import Langlands.AbelianScheme.RegularModel.IntegralCurveProjectiveLine
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LinearCombination
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
import WeilConjectures.AlgebraicGeometry.Seesaw
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # The regular local ring at a contracted Cartier curve -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

attribute [-instance] AlgebraicGeometry.Scheme.Modules.monoidalCategory
  AlgebraicGeometry.Scheme.Modules.symmetricCategory AlgebraicGeometry.Scheme.Modules.monoidalClosed
  Langlands.Scheme.Modules.tensorMonoidalCategory Langlands.Scheme.Modules.tensorSymmetricCategory

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- Over an affine base, the ideal of a closed point is the kernel on global
functions of its reduced fibre, when the total space has the same global
functions as the base. -/
private theorem mem_primeIdealOf_iff_pullback_vanishes {X Y : Scheme.{u}} [IsAffine Y]
    (q : X ⟶ Y) (z : Y) (J : X.IdealSheafData) [IsReduced J.subscheme] [Nonempty J.subscheme]
    (hf : q ⁻¹' {z} = Set.range J.subschemeι) (r : Γ(Y, ⊤)) :
    r ∈ ((isAffineOpen_top Y).primeIdealOf ⟨z, trivial⟩).asIdeal ↔
      (J.subschemeι ≫ q).appTop r = 0 := by
  let p := (isAffineOpen_top Y).primeIdealOf ⟨z, trivial⟩
  have hp : (isAffineOpen_top Y).fromSpec p = z :=
    (isAffineOpen_top Y).fromSpec_primeIdealOf ⟨z, trivial⟩
  have hmem : r ∈ p.asIdeal ↔ z ∉ Y.basicOpen r := by
    rw [← hp]
    change r ∈ p.asIdeal ↔ p ∉ (isAffineOpen_top Y).fromSpec ⁻¹ᵁ Y.basicOpen r
    rw [(isAffineOpen_top Y).fromSpec_preimage_basicOpen r]
    exact ((not_congr (PrimeSpectrum.mem_basicOpen r p)).trans not_not).symm
  have hz (a : J.subscheme) : (J.subschemeι ≫ q) a = z := by
    have h : J.subschemeι a ∈ q ⁻¹' {z} := hf.symm ▸ Set.mem_range_self a
    exact h
  have hpre : J.subscheme.basicOpen ((J.subschemeι ≫ q).appTop r) =
      (J.subschemeι ≫ q) ⁻¹ᵁ Y.basicOpen r :=
    (Scheme.preimage_basicOpen_top (J.subschemeι ≫ q) r).symm
  change r ∈ p.asIdeal ↔ _
  rw [hmem]
  constructor
  · intro h
    apply eq_zero_of_basicOpen_eq_bot
    rw [hpre]
    refine eq_bot_iff.mpr fun a ha ↦ (h ?_).elim
    have ha' : (J.subschemeι ≫ q) a ∈ Y.basicOpen r := ha
    rwa [hz a] at ha'
  · intro h hzr
    let a : J.subscheme := Classical.arbitrary _
    have ha : a ∈ (J.subschemeι ≫ q) ⁻¹ᵁ Y.basicOpen r := by
      change (J.subschemeι ≫ q) a ∈ Y.basicOpen r
      rw [hz a]
      exact hzr
    rw [← hpre, h, Scheme.basicOpen_zero] at ha
    simp at ha

/-- When the global sections of an invertible ideal of a reduced fibre have
two generators, the maximal ideal at the base point also has at most two
generators. A lower bound of two on local dimension gives regularity. -/
theorem isRegularLocalRing_of_two_generated_fibreIdeal {X Y : Scheme.{u}} [IsAffine Y]
    [IsLocallyNoetherian Y] (q : X ⟶ Y) [IsIso q.appTop] (z : Y)
    (J : X.IdealSheafData) [IsReduced J.subscheme] [Nonempty J.subscheme]
    (hf : q ⁻¹' {z} = Set.range J.subschemeι)
    (hgen : ∃ a b : Γ(J.toModules, ⊤), ∀ s : Γ(J.toModules, ⊤),
      ∃ u v : Γ(X, ⊤), s = u • a + v • b)
    (hdim : 2 ≤ ringKrullDim (Y.presheaf.stalk z)) :
    IsRegularLocalRing (Y.presheaf.stalk z) := by
  let p := (isAffineOpen_top Y).primeIdealOf ⟨z, trivial⟩
  let σ : Γ(X, ⊤) ⟶ Γ(Y, ⊤) := inv q.appTop
  obtain ⟨a, b, hab⟩ := hgen
  let a' := σ (J.toModulesι.app ⊤ a)
  let b' := σ (J.toModulesι.app ⊤ b)
  have hlin (c : Γ(X, ⊤)) (t : Γ(J.toModules, ⊤)) :
      σ (J.toModulesι.app ⊤ (c • t)) = σ c * σ (J.toModulesι.app ⊤ t) :=
    (congrArg (ConcreteCategory.hom σ) (Hom.app_smul J.toModulesι c t)).trans (map_mul σ.hom c _)
  have hσq (y : Γ(X, ⊤)) : q.appTop (σ y) = y := by
    change (σ ≫ q.appTop) y = y
    rw [IsIso.inv_hom_id]
    rfl
  have hqσ (y : Γ(Y, ⊤)) : σ (q.appTop y) = y := by
    change (q.appTop ≫ σ) y = y
    rw [IsIso.hom_inv_id]
    rfl
  have hspan : p.asIdeal = Ideal.span {a', b'} := by
    apply le_antisymm
    · intro r hr
      have hz := (mem_primeIdealOf_iff_pullback_vanishes q z J hf r).mp hr
      have hR : q.appTop r ∈ Set.range (J.toModulesι.app ⊤) := by
        rw [J.range_toModulesι_app_eq]
        rw [Scheme.Hom.comp_appTop] at hz
        exact hz
      obtain ⟨s, hs⟩ := hR
      obtain ⟨u, v, rfl⟩ := hab s
      refine Ideal.mem_span_pair.mpr ⟨σ u, σ v, ?_⟩
      calc σ u * a' + σ v * b' =
            σ (J.toModulesι.app ⊤ (u • a)) + σ (J.toModulesι.app ⊤ (v • b)) :=
            (congrArg₂ (· + ·) (hlin u a) (hlin v b)).symm
        _ = σ (J.toModulesι.app ⊤ (u • a) + J.toModulesι.app ⊤ (v • b)) :=
            (map_add σ.hom _ _).symm
        _ = σ (J.toModulesι.app ⊤ (u • a + v • b)) :=
            congrArg σ.hom (map_add (ConcreteCategory.hom (J.toModulesι.app ⊤)) _ _).symm
        _ = σ (q.appTop r) := congrArg σ.hom hs
        _ = r := hqσ r
    · apply Ideal.span_le.mpr
      intro r hr
      have hz (s : Γ(J.toModules, ⊤)) : σ (J.toModulesι.app ⊤ s) ∈ p.asIdeal := by
        apply (mem_primeIdealOf_iff_pullback_vanishes q z J hf _).mpr
        have hs : J.toModulesι.app ⊤ s ∈ Set.range (J.toModulesι.app ⊤) := Set.mem_range_self s
        rw [J.range_toModulesι_app_eq] at hs
        rw [Scheme.Hom.comp_appTop]
        exact (congrArg (J.subschemeι.app ⊤) (hσq (J.toModulesι.app ⊤ s))).trans hs
      rcases Set.mem_insert_iff.mp hr with rfl | hr
      · exact hz a
      · rw [Set.mem_singleton_iff.mp hr]
        exact hz b
  let : Algebra Γ(Y, ⊤) (Y.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨z, trivial⟩ : (⊤ : Y.Opens))
  have : IsLocalization.AtPrime (Y.presheaf.stalk z) p.asIdeal :=
    (isAffineOpen_top Y).isLocalization_stalk ⟨z, trivial⟩
  have hm : IsLocalRing.maximalIdeal (Y.presheaf.stalk z) =
      Ideal.span ({algebraMap Γ(Y, ⊤) _ a', algebraMap Γ(Y, ⊤) _ b'} : Set (Y.presheaf.stalk z)) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal (Y.presheaf.stalk z), hspan,
      Ideal.map_span]
    simp
  have h2 : (Ideal.span ({algebraMap Γ(Y, ⊤) (Y.presheaf.stalk z) a',
      algebraMap Γ(Y, ⊤) (Y.presheaf.stalk z) b'} : Set (Y.presheaf.stalk z))).spanFinrank ≤ 2 := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [Set.ncard_singleton]
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _
  refine le_trans ?_ hdim
  rw [hm]
  exact_mod_cast h2

/-- Let a proper morphism to the spectrum of a Noetherian local ring induce an
isomorphism on global functions. Let an invertible ideal have an integral
subscheme with the same underlying set as the closed fibre, so that the
subscheme is the reduced closed fibre. Suppose this subscheme is a smooth proper
genus-zero curve with conormal degree one, and the local ring at the closed point
has dimension at least two. Then that local ring is regular. -/
theorem isRegularLocalRing_of_projectiveLineCartierFibre
    {R k : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Field k]
    {X : Scheme.{u}} (q : X ⟶ Spec (.of R)) [IsProper q] [IsIso q.appTop]
    (J : X.IdealSheafData) (hJ : J.IsInvertible) [IsIntegral J.subscheme]
    [J.subscheme.Over (Spec (.of k))] [IsProper (J.subscheme ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (J.subscheme ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k J.subscheme]
    (hdim : topologicalKrullDim J.subscheme ≤ 1) (hg : J.subscheme.arithmeticGenus k = 0)
    (hdeg : ((pullback J.subschemeι).obj J.toModules).degree k = 1)
    (hf : q ⁻¹' {IsLocalRing.closedPoint R} = Set.range J.subschemeι)
    (hlocal : 2 ≤ ringKrullDim ((Spec (.of R)).presheaf.stalk (IsLocalRing.closedPoint R))) :
    IsRegularLocalRing ((Spec (.of R)).presheaf.stalk (IsLocalRing.closedPoint R)) := by
  have := hJ.isInvertible_toModules
  have := hJ.isInvertible_dual_toModules
  let j := J.subschemeι
  let L := J.toModules
  let B := (pullback j).obj L
  let p := J.subscheme ↘ Spec (.of k)
  let P := ProjectiveLine (Spec (.of k))
  let data := projectiveLineIsoOfDegreeOne hdim hg B hdeg
  let e := data.1
  obtain ⟨ε⟩ := data.2.2
  have hB : IsVeryAmple p B := ⟨ULift.{u} (Fin 2), e.hom, inferInstance, inferInstance, data.2.1, ⟨ε⟩⟩
  have hA := moduleIsAmple_of_closedFibre q L
    (isAmple_on_fibre_of_isAmple_on_reducedSupport q _ (IsLocalRing.isClosed_singleton_closedPoint _)
      J hf L (moduleIsAmple_of_isVeryAmple p B hB))
  have hvan (M : J.subscheme.Modules) [M.IsInvertible] (hM : -1 ≤ M.degree k) :
      Subsingleton (M.H 1) := by
    have := AlgebraicGeometry.Scheme.Modules.IsInvertible.isFinitePresentation M
    have := finiteDimensional_H_of_isProper (k := k) M 1
    apply (Module.finrank_zero_iff (R := k) (M := M.H 1)).mp
    apply finrankH_one_eq_zero_of_degree (k := k) M
    rw [hg]
    omega
  have hpow (n : ℕ) : Subsingleton (((pullback j).obj (L.tensorPow n)).H 1) := by
    obtain ⟨e⟩ := nonempty_pullback_tensorPow_iso j L n
    refine hvan _ ?_
    rw [degree_congr k e, degree_tensorPow, hdeg, mul_one]
    omega
  have hdual : Subsingleton (((pullback j).obj Lᵛ).H 1) := by
    obtain ⟨e⟩ := nonempty_pullback_dual_iso j L
    exact hvan _ (by rw [degree_congr k e, degree_dual, hdeg])
  have := subsingleton_H_one_dual_of_cartierRestriction q J hJ hA hpow hdual
  have : Subsingleton ((J.toModules ⊗ L).H 1) := by
    have := subsingleton_H_one_powers_of_cartierRestriction q J hJ hA hpow 2
    let e : J.toModules.tensorPow 2 ≅ J.toModules ⊗ L := whiskerLeftIso J.toModules (ρ_ L)
    exact subsingleton_H_of_iso e 1
  let σ (i : ULift.{u} (Fin 2)) : Γ(B, ⊤) :=
    ε.hom.app ⊤ (pullbackTopSection e.hom (ProjectiveSpace.twistOneSection _ _ i))
  have hσ (i : ULift.{u} (Fin 2)) :
      ε.hom.app _ (pullbackSection e.hom (ProjectiveSpace.twistOneSection _ _ i)) =
        B.presheaf.map (homOfLE (le_top : e.hom ⁻¹ᵁ ⊤ ≤ ⊤)).op (σ i) := by
    dsimp only [σ]
    rw [← Hom.app_presheaf_map, pullbackTopSection_map]
    congr 2
    simp
  choose s hs using fun i ↦ exists_section_lifting_generatesAt_on_cartier J L
    (surjective_sections_cartierTwistQuotient J L) (σ i)
  let U := ⨆ i, generatingLocus (s i)
  have hcoverE : Set.range j ⊆ U := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((ProjectiveSpace.iSup_standardOpen _ _).ge
      (Opens.mem_top (e.hom b)))
    apply Opens.mem_iSup.mpr
    refine ⟨i, hs i b ?_⟩
    exact mem_generatingLocus.mp
      ((ProjectiveSpace.generatingLocus_eq_preimage_standardOpen ε.hom hσ i).symm ▸ hi)
  have hcover : U = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    by_contra hx
    have hC := q.isClosedMap ((U : Set X)ᶜ) U.isOpen.isClosed_compl
    obtain ⟨y, hy, hqy⟩ := (IsLocalRing.specializes_closedPoint (q x)).mem_closed hC ⟨x, hx, rfl⟩
    exact hy (hcoverE (hf ▸ (show y ∈ q ⁻¹' {IsLocalRing.closedPoint R} from hqy)))
  exact isRegularLocalRing_of_two_generated_fibreIdeal q _ J hf
    (exists_two_generators_sections_of_H_dual q L s hcover) hlocal

end Langlands.AbelianScheme
