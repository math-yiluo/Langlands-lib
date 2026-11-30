import Langlands.Global.AdelicBruhatStrictRootCoefficients
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicEisensteinParameterDecay
import Langlands.Global.AdelicEisensteinWeakBruhatReduction
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSigns
import Langlands.Global.CuspidalTestExpansion.PieceLabelBound
import Langlands.GroupScheme.Rational.ParabolicRootPresentationSimpleRoots
import Langlands.GroupScheme.Rational.SubtorusIntertwiningRoots

/-! # Nonunitary exponents of the proper-source Bruhat summands

The exponent decomposition of automorphic functions and the strict sign criterion for the
constant terms of square-integrable inducing forms imply
`EisensteinProperSourceBruhatExponentStatement` (Lapid 2011, (13) and Lemma 6). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

section Helpers

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "split[" j "]" => (fam.a j ≫ fam.l j)
local notation "factor[" j "]" => CommGroupScheme.groupHom (fam.f j)
local notation "nested[" h "]" => CommGroupScheme.groupHom (fam.nestedSplitComponentHom h)
local notation "A[" j "]" => CommGroupScheme.toGrp (fam.A j)
local notation "Param[" j "]" => ComplexCharacterParameter F (fam.P j)

namespace StandardParabolicFamily

/-- The real part of a parameter of a standard parabolic vanishes as soon as its
restriction to the split component has zero real part. -/
theorem parameterRealPart_eq_zero_of_splitRestrict (J : Idx) (y : Param[J])
    (h : parameterRealPart F A[J] (parameterRestrict split[J] y) = 0) :
    parameterRealPart F (fam.P J) y = 0 := by
  rw [parameterRealPart_pullback] at h
  apply AdelicGroupPoints.realParameterRestriction_splitComponent_injective
    (fam.rootPresentation J)
  rw [map_zero]
  exact h

omit [NumberField F] in
/-- Strictly negative relative coefficients, read through the maximal split torus, give
the real part of the parameter on its own split component. -/
theorem parameterRealPart_splitRestrict_of_negativeCoefficients {I I₁ : Idx}
    [hfin : Fintype (fam.OmittedLeviSimpleRoot I I₁)] (mu : Param[I₁])
    (d : fam.OmittedLeviSimpleRoot I I₁ → ℝ)
    (h : rationalCharacterRestrictReal factor[I₁]
        (fam.chamberEmbedding I₁ (parameterRealPart F (fam.P I₁) mu)) =
      rationalCharacterRestrictReal factor[I₁]
        (∑ α : fam.OmittedLeviSimpleRoot I I₁, d α ⊗ₜ[ℤ] α.val.val)) :
    parameterRealPart F A[I₁] (parameterRestrict split[I₁] mu) =
      ∑ α : fam.OmittedLeviSimpleRoot I I₁, d α ⊗ₜ[ℤ] (fam.f I₁ ≫ α.val.val) := by
  have hcomp : factor[I₁] ≫ fam.torus I₁ ≫ fam.l I₁ = split[I₁] := by
    have : Mono (fam.p I₁).hom.hom.left := (fam.isCompatible I₁).parabolic.isClosedSubgroup.mono
    have : Mono (fam.p I₁).hom.hom := Over.mono_of_mono_left _
    have : Mono (fam.p I₁) :=
      (Grp.forget _).mono_of_mono_map (f := fam.p I₁) ‹Mono (fam.p I₁).hom.hom›
    apply (cancel_mono (fam.p I₁)).mp
    simp only [Category.assoc, fam.torus_comp]
    exact (fam.isCompatible I₁).factor_comp
  have key : ∀ x : RealCharacterParameter F (fam.P I₁),
      realCharacterParameterPullback split[I₁] x =
        rationalCharacterRestrictReal factor[I₁] (fam.chamberEmbedding I₁ x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t χ =>
      rw [realCharacterParameterPullback_tmul, ← hcomp, characterRestrict_comp]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [parameterRealPart_pullback, key, h, map_sum]
  rfl

end StandardParabolicFamily

namespace StandardParabolicFamily.StandardBruhatPiece

omit [NumberField F] in
private theorem nested_comp_factor {J₁ J : Idx} (hJ : J₁ ≤ J) :
    nested[hJ] ≫ factor[J₁] = factor[J] := by
  have : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  have : Mono fam.i := (Grp.forget _).mono_of_mono_map (f := fam.i) ‹Mono fam.i.hom.hom›
  apply (cancel_mono fam.i).mp
  have h := congrArg (fun i => i ≫ fam.p J) (fam.nestedSplitComponentHom_parabolic_comp hJ)
  simpa only [Category.assoc, fam.nestedParabolicHom_comp hJ,
    (fam.isCompatible J₁).factor_comp, (fam.isCompatible J).factor_comp] using h

private theorem exists_weylSplitFactor {I J I₁ J₁ : Idx} {n : normalizerPoints fam.i}
    (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J) :
    ∃ k : A[J] ⟶ A[I₁],
      k ≫ fam.a I₁ = nested[hJ] ≫ fam.a J₁ ≫ pc.conjugation ∧
      k ≫ factor[I₁] = factor[J] ≫ CommGroupScheme.groupHom (normalizingAut fam.i n).inv := by
  let : IsIso pc.conjugation := pc.weylLevi.isIso
  let : IsAffineHom (fam.M I₁).X.hom := (fam.isCompatible I₁).levi.isConnectedReductive.isAffineHom
  have hcent := ((fam.isCompatible J₁).splitComponent.comp_iso (asIso pc.conjugation)).1
  obtain ⟨g, hg⟩ := (fam.isCompatible I₁).splitComponent.exists_factor
    (fam.isCompatible J₁).splitComponent.1.1.1 hcent.2
  change g ≫ fam.a I₁ = fam.a J₁ ≫ pc.conjugation at hg
  refine ⟨nested[hJ] ≫ g, by rw [Category.assoc, hg], ?_⟩
  have : Mono fam.i.hom.hom := Over.mono_of_mono_left _
  have : Mono fam.i := (Grp.forget _).mono_of_mono_map (f := fam.i) ‹Mono fam.i.hom.hom›
  have hσinv : fam.i ≫ (G.innerIso n.val).inv =
      CommGroupScheme.groupHom (normalizingAut fam.i n).inv ≫ fam.i := by
    rw [Iso.comp_inv_eq, Category.assoc, isNormalizingPoint_normalizingAut fam.i n,
      ← Category.assoc]
    change fam.i = CommGroupScheme.groupHom ((normalizingAut fam.i n).inv ≫
      (normalizingAut fam.i n).hom) ≫ fam.i
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  have hgf : g ≫ factor[I₁] = factor[J₁] ≫
      CommGroupScheme.groupHom (normalizingAut fam.i n).inv := by
    apply (cancel_mono fam.i).mp
    simp only [Category.assoc]
    rw [(fam.isCompatible I₁).factor_comp, ← Category.assoc g (fam.a I₁), hg,
      Category.assoc, pc.weylLevi.comp_eq, ← reassoc_of% (fam.isCompatible J₁).factor_comp,
      hσinv]
  rw [Category.assoc, hgf, ← Category.assoc, nested_comp_factor hJ]

/-- Weyl transport and nested restriction of a normalized source parameter whose real part on
the source split component is a finite combination of restricted characters. -/
theorem parameterRealPart_weylNested_sum {I J I₁ J₁ : Idx}
    {n : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J I₁ J₁ n) (hJ : J₁ ≤ J)
    {π : fam.P J₁ ⟶ fam.M J₁} (hπ : fam.l J₁ ≫ π = 𝟙 (fam.M J₁))
    (mu : Param[I₁]) {κ : Type} [Fintype κ] (α : κ → characterLattice fam.T) (c : κ → ℝ)
    (hmu : parameterRealPart F A[I₁] (parameterRestrict split[I₁] mu) =
      ∑ r, c r ⊗ₜ[ℤ] (fam.f I₁ ≫ α r)) :
    parameterRealPart F A[J]
        (parameterRestrict split[J] (fam.nestedExponentRestrict hJ
          (weylParameter (fam.l I₁) pc.conjugation π mu))) =
      ∑ r, c r ⊗ₜ[ℤ]
        (fam.f J ≫ schemeWeylCharacterAction fam.i (QuotientGroup.mk n) (α r)) := by
  obtain ⟨k, hk, htor⟩ := pc.exists_weylSplitFactor hJ
  have hmap : (nested[hJ] ≫ split[J₁]) ≫ π ≫ pc.conjugation ≫ fam.l I₁ =
      k ≫ split[I₁] := by
    simp only [Category.assoc, ← Category.assoc (fam.l J₁) π, hπ, Category.id_comp]
    rw [← Category.assoc k (fam.a I₁), hk, Category.assoc, Category.assoc]
  rw [fam.parameterRestrict_nestedExponentRestrict hJ]
  change parameterRealPart F A[J]
    (parameterRestrict (nested[hJ] ≫ split[J₁])
      (parameterRestrict (π ≫ pc.conjugation ≫ fam.l I₁) mu)) = _
  rw [← LinearMap.comp_apply, ← complexCharacterParameterPullback_comp, hmap,
    complexCharacterParameterPullback_comp, LinearMap.comp_apply, parameterRealPart_pullback,
    hmu, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [realCharacterParameterPullback_tmul, schemeWeylCharacterAction_mk, weylAction_apply]
  have hchar : characterRestrict k (fam.f I₁ ≫ α r) =
      fam.f J ≫ (normalizingAut fam.i n).inv ≫ α r := by
    apply Additive.toMul.injective
    change k ≫ factor[I₁] ≫ CommGroupScheme.groupHom (α r) =
      factor[J] ≫ CommGroupScheme.groupHom (normalizingAut fam.i n).inv ≫
        CommGroupScheme.groupHom (α r)
    rw [← Category.assoc k factor[I₁], htor, Category.assoc]
  exact congrArg (fun χ : rationalCharacters A[J] => c r ⊗ₜ[ℤ] χ) hchar

end StandardParabolicFamily.StandardBruhatPiece

namespace StandardParabolicFamily.StandardBruhatConstantTermData

variable {I J : StandardIndex F G fam.i fam.ν} (b : fam.StandardBruhatConstantTermData I J)

/-- **Nonvanishing of the transported offsets** (Lapid 2011, Lemma 6). Let `w` be a minimal
Weyl element with proper source intersection `P_w ⊊ P_I`, and let `mu` be a parameter of
`P_w` whose real part on the split component of `P_w` is a strictly negative combination of
the restrictions of the simple roots of `M_I` omitted by `P_w`. Then the parameter of `P_J`
obtained by Weyl transport along the Bruhat piece of `w` and restriction to the split
component of `P_J` has nonzero real part. -/
theorem parameterRealPart_bruhatOffset_ne_zero [Fintype (SimpleRoot fam.i fam.ν)]
    (w : b.Index) (hw : b.sourceIndex w ≠ I) [hfin : Fintype (b.ProperSourceRoot w)]
    {π : fam.P (b.targetIndex w) ⟶ fam.M (b.targetIndex w)}
    (hπ : fam.l (b.targetIndex w) ≫ π = 𝟙 (fam.M (b.targetIndex w)))
    (mu : Param[b.sourceIndex w]) (d : b.ProperSourceRoot w → ℝ) (hd : ∀ α, d α < 0)
    (hmu : parameterRealPart F A[b.sourceIndex w]
        (parameterRestrict split[b.sourceIndex w] mu) =
      ∑ α : b.ProperSourceRoot w, d α ⊗ₜ[ℤ] (fam.f (b.sourceIndex w) ≫ α.val.val)) :
    parameterRealPart F (fam.P J) (fam.nestedExponentRestrict (b.targetIndex_le w)
      (weylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation π mu)) ≠ 0 := by
  intro hzero
  have hRe := (b.piece w).parameterRealPart_weylNested_sum (b.targetIndex_le w) hπ mu
    (fun α : b.ProperSourceRoot w => α.val.val) d hmu
  rw [parameterRealPart_pullback, hzero, map_zero, b.lift_spec w] at hRe
  obtain ⟨ζ, hζ, -, -⟩ := (fam.isCompatible J).realization
  obtain ⟨ξ, hξ⟩ := (fam.rootPresentation J).exists_standardCocharacter_lift hζ
  have hξ' : RealTorusSpace.cocharacterMapInt (fam.f J) ξ = ζ := hξ
  have hpair := congrArg (fun x => RealTorusSpace.pair (fam.A J) x ((1 : ℝ) ⊗ₜ[ℤ] ξ)) hRe
  simp only [map_zero, map_sum, LinearMap.zero_apply, LinearMap.sum_apply,
    RealTorusSpace.pair_tmul_tmul, mul_one, RelativeRoot.latticePairing_restrict_cocharacterMapInt,
    hξ'] at hpair
  obtain ⟨cc, hcc, ⟨β₀, hβ₀, hcβ₀⟩, hH⟩ := b.bruhatStrictRootCoefficient w hw d hd
  have hH' := hH ((Int.castAddHom ℝ).comp ((latticePairing fam.T).flip ζ).toAddMonoidHom)
  have hnonneg (β : SimpleRoot fam.i fam.ν) : 0 ≤ (latticePairing fam.T β.val ζ : ℝ) := by
    by_cases hβ : β.val ∈ J.val
    · rw [hζ.2.1 β.val hβ, Int.cast_zero]
    · exact_mod_cast (hζ.2.2 β.val β.property hβ).le
  have hlt : ∑ β : SimpleRoot fam.i fam.ν, cc β * (latticePairing fam.T β.val ζ : ℝ) < 0 := by
    have h := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun β => cc β * (latticePairing fam.T β.val ζ : ℝ)) (g := fun _ => (0 : ℝ))
      (fun β _ => mul_nonpos_of_nonpos_of_nonneg (hcc β) (hnonneg β))
      ⟨β₀, Finset.mem_univ _, mul_neg_of_neg_of_pos hcβ₀
        (Int.cast_pos.mpr (hζ.2.2 β₀.val β₀.property hβ₀))⟩
    simpa only [Finset.sum_const_zero] using h
  have hH'' : ∑ α : b.ProperSourceRoot w,
      d α * (latticePairing fam.T (schemeWeylCharacterAction fam.i w.val α.val.val) ζ : ℝ) =
      ∑ β : SimpleRoot fam.i fam.ν, cc β * (latticePairing fam.T β.val ζ : ℝ) := hH'
  rw [← hH''] at hlt
  exact absurd hpair.symm (ne_of_lt hlt)

end StandardParabolicFamily.StandardBruhatConstantTermData

end Helpers

/-- The exponent decomposition of automorphic functions and the strict sign criterion for
the constant terms of square-integrable inducing forms give the nonunitary affine exponent
expansion of the proper-source Bruhat summands. -/
def EisensteinProperSourceBruhatExponentReductionStatement : Prop :=
  AutomorphicExponentDecompositionStatement.{0} →
  SquareIntegrableConstantTermExponentSignsStatement →
  EisensteinProperSourceBruhatExponentStatement

set_option maxHeartbeats 4000000 in
/-- The labels are indexed by the pairs `(w, ν)` of a minimal Weyl element with proper source
intersection and a nonzero exponent component `ν` of the constant term of `φ` along `P_w`.
The slope is that of the Bruhat piece of `w`; the offset is the transported normalized
exponent `[w(ν - ρ_{P_w})]_J`, whose real part is nonzero by
`parameterRealPart_bruhatOffset_ne_zero`. -/
theorem eisensteinProperSourceBruhatExponentReduction :
    EisensteinProperSourceBruhatExponentReductionStatement := by
  classical
  intro hDecomp hSign F _ _ G _ _ _ fam I J b K hKI hKmin hKmax hKlevi N d rho hsmooth hrho φ hφ
    _ r _ _ _ hA hT
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hbot : fam.indexOfSimpleRoots ∅ = fam.bot := Subtype.ext (rootSet_empty fam.i fam.ν)
  have h₀ : IsIwasawaCompact (fam.p fam.bot) K := hbot ▸ hKmin
  obtain ⟨R, hR⟩ := StandardParabolicFamily.standardBruhatConstantTerm b hKI hKmin r hA hT rho
    hsmooth hKmax hrho φ hφ.1
  have : Finite (SimpleRoot fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).to_subtype
  let : Fintype (SimpleRoot fam.i fam.ν) := Fintype.ofFinite _
  let instOmit : ∀ I₁ : StandardIndex F G fam.i fam.ν, Fintype (fam.OmittedLeviSimpleRoot I I₁) :=
    fun _ => inferInstance
  -- Exponent data of the constant terms along the source intersections.
  have hdata (w : b.Index) : ∃ (k : ℕ) (t : Finset (ComplexCharacterParameter F (fam.P (b.sourceIndex w))))
      (f : ComplexCharacterParameter F (fam.P (b.sourceIndex w)) → AdelicGroupPoints F G → ℂ),
      fam.constantTerm (b.sourceIndex w) φ = ∑ ν ∈ t, f ν ∧
      ∀ ν ∈ t, fam.IsAutomorphicOn hsmooth Kinf rho (b.sourceIndex w) (f ν) ∧
        fam.HasPolynomialOrbit (b.sourceIndex w) ν k (f ν) ∧
        (b.sourceIndex w ≠ I →
          (letI := instOmit (b.sourceIndex w)
          fam.HasNegativeRelativeExponentCoefficients I (b.sourceIndex w)
            (ν - halfModulusParameter F (fam.P (b.sourceIndex w))))) := by
    have hC := constantTermAutomorphy F G fam Kinf rho hsmooth hrho I (b.sourceIndex w)
      (b.sourceIndex_le w) φ hφ.1
    obtain ⟨s, f, hEq, hf⟩ := hDecomp F G fam K hKmax h₀ hKlevi rho hsmooth hrho (b.sourceIndex w)
      (fam.constantTerm (b.sourceIndex w) φ) hC
    let t := s.filter fun ν => f ν ≠ 0
    have hEq' : fam.constantTerm (b.sourceIndex w) φ = ∑ ν ∈ t, f ν := by
      rw [hEq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ν _
      by_cases h : f ν = 0 <;> simp [h]
    have hterm (ν : t) : ∃ k, fam.HasPolynomialOrbit (b.sourceIndex w) ν.val k (f ν.val) :=
      (hf ν.val (Finset.mem_filter.mp ν.property).1).2.1
    choose k hOrb using hterm
    refine ⟨Finset.univ.sup k, t, f, hEq', fun ν hν => ?_⟩
    obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hν
    refine ⟨(hf ν hs).1, (hOrb ⟨ν, hν⟩).mono (Finset.le_sup (f := k) (Finset.mem_univ _)),
      fun hw => ?_⟩
    let ρ := halfModulusParameter F (fam.P (b.sourceIndex w))
    have hdec : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho (b.sourceIndex w)
        (fam.constantTerm (b.sourceIndex w) φ) (s.image fun m => m - ρ)
        (fun m => f (m + ρ)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
        simpa only [sub_add_cancel] using hEq
      · intro m hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        simpa only [sub_add_cancel] using (hf x hx).1
      · intro m hm
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
        rw [StandardParabolicFamily.hasExponent_iff, sub_add_cancel]
        exact (hf x hx).2.1
    exact @hSign F _ _ G _ _ _ fam K hKmax hKlevi h₀ N d rho hsmooth hrho I φ hφ (b.sourceIndex w)
      (instOmit _) (lt_of_le_of_ne (b.sourceIndex_le w) hw) _ _ hdec (ν - ρ)
      (Finset.mem_image_of_mem _ hs) (by simpa only [sub_add_cancel] using hne)
  choose deg t f hEq hComp using hdata
  have hproj (w : b.Index) : ∃ π : fam.P (b.targetIndex w) ⟶ fam.M (b.targetIndex w),
      fam.l (b.targetIndex w) ≫ π = 𝟙 _ := by
    obtain ⟨-, -, π, -, -, hπ, -⟩ :=
      (fam.isCompatible (b.targetIndex w)).levi.exists_unipotentRadical_retraction
    exact ⟨π, hπ⟩
  choose π hπ using hproj
  let W := {w : b.Index // b.sourceIndex w ≠ I}
  let Labels := Σ w : W, (t w.val : Type)
  let e := Fintype.equivFin Labels
  let L (j : Labels) := (b.piece j.1.val).exponentSlope (b.targetIndex_le j.1.val) (π j.1.val)
  let c (j : Labels) : ComplexCharacterParameter F (fam.P J) :=
    fam.nestedExponentRestrict (b.targetIndex_le j.1.val)
      (weylParameter (fam.l (b.sourceIndex j.1.val)) (b.piece j.1.val).conjugation (π j.1.val)
        (j.2.val - halfModulusParameter F (fam.P (b.sourceIndex j.1.val))))
  refine ⟨R, Fintype.card Labels, L ∘ e.symm, c ∘ e.symm, fun j => deg (e.symm j).1.val,
    ?_, ?_, ?_⟩
  · -- The linear parts preserve imaginary parameters.
    intro j x
    obtain ⟨jj, hjj⟩ := (b.piece (e.symm j).1.val).exponentSlope_pullback
      (b.targetIndex_le (e.symm j).1.val) (π (e.symm j).1.val)
    apply StandardParabolicFamily.parameterRealPart_eq_zero_of_splitRestrict J
    exact fam.parameterRealPart_restrict_slope_imaginary J _ jj hjj x
  · -- The offsets have nonzero real part (Lapid, Lemma 6).
    intro j hzero
    change parameterRealPart F (fam.P J) (c (e.symm j)) = 0 at hzero
    generalize e.symm j = jl at hzero
    obtain ⟨⟨w, hw⟩, ν, hν⟩ := jl
    obtain ⟨dd, hdd, hdeq⟩ := (hComp w ν hν).2.2 hw
    exact b.parameterRealPart_bruhatOffset_ne_zero (hfin := instOmit (b.sourceIndex w)) w hw
      (hπ w) _ dd hdd
      (StandardParabolicFamily.parameterRealPart_splitRestrict_of_negativeCoefficients
        (hfin := instOmit (b.sourceIndex w)) _ dd hdeq) hzero
  · intro lam hlam
    have hAux (w : W) : ∃ tm : ComplexCharacterParameter F (fam.P (b.sourceIndex w.val)) →
        AdelicGroupPoints F G → ℂ,
        (∀ ν ∈ t w.val, fam.HasPolynomialOrbit J
          ((b.piece w.val).exponentSlope (b.targetIndex_le w.val) (π w.val) lam +
            (b.piece w.val).exponentOffset (b.targetIndex_le w.val) (π w.val) ν)
          (deg w.val) (tm ν)) ∧
        b.summand hKmin w.val φ lam = ∑ ν ∈ t w.val, tm ν := by
      have hCT := constantTermAutomorphy F G fam Kinf rho hsmooth hrho I (b.sourceIndex w.val)
        (b.sourceIndex_le w.val) φ hφ.1
      exact (b.piece w.val).pieceSeries_exponentExpansion (b.sourceIwasawa hKmin w.val)
        (b.targetIndex_le w.val) (π w.val) (hπ w.val) φ (t w.val) (f w.val) (deg w.val)
        hCT.2.1.1 hCT.1 (hEq w.val)
        (fun ν hν => by
          obtain ⟨hu, horbit, -⟩ := hComp w.val ν hν
          exact ⟨hu.2.1.1, fun x hx g => hu.1 x (Subgroup.mem_sup_left hx) g, horbit⟩)
        lam (fun y => (hR lam hlam).1 w.val y) (fun g => (hR lam hlam).2.1 w.val g)
    choose tm htm hsum using hAux
    let terms (j : Labels) := tm j.1 j.2.val
    refine ⟨terms ∘ e.symm, ?_, fun j => ?_⟩
    · dsimp only
      calc
        _ = ∑ w : W, b.summand hKmin w.val φ lam :=
          Finset.sum_subtype _ (fun w => by simp) _
        _ = ∑ j : Labels, terms j := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun w _ =>
            (hsum w).trans (Finset.sum_coe_sort (t w.val) (tm w)).symm
        _ = ∑ j, (terms ∘ e.symm) j := (Equiv.sum_comp e.symm terms).symm
    · rw [add_assoc]
      exact htm (e.symm j).1 (e.symm j).2.val (e.symm j).2.property

end Langlands.Global
