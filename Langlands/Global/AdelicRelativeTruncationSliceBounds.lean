import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.AdelicRelativeTruncationLeviSlice
import Langlands.Global.AdelicConstantTermSplitFinitenessProof
import Langlands.Global.AdelicIwasawaLeviSliceAutomorphy
import Langlands.Global.AdelicNormOneLeviSliceIntegrability
import Langlands.Global.ArthurIwasawaTruncationRapidDecayProof
import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthProof
import Langlands.Automorphic.GroupSchemeRationalAutomorphicRealization
import Langlands.Representation.Archimedean.FiniteFunctionSpaces
import Langlands.Automorphic.GroupSchemeAutomorphicLeftTranslation
import Langlands.Global.ArthurTruncationFiniteSum
import Langlands.Global.AdelicEisensteinGrowthBound
import Langlands.Global.AdelicWeakConstantTermLeviSiegelBound
import Langlands.Global.AdelicConstantTermTransitivity

/-! # Bounds for a family of translated Levi restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces ArthurRelative AdelicSubgroupPoints
  Automorphic.GroupSchemeFunctions RepresentationGrowth

private theorem finiteDimensional_span_twoSidedSlices
    {A X Z K : Type} [Semigroup A] (φ : A → ℂ) (z : Z → A) (k : K → A) (j : X → A)
    [FiniteDimensional ℂ (Submodule.span ℂ (range fun a => fun x => φ (z a * x)))]
    [FiniteDimensional ℂ (Submodule.span ℂ (range fun b => fun x => φ (x * k b)))] :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun c : Z × K =>
      fun x => φ (z c.1 * j x * k c.2))) := by
  let V := Submodule.span ℂ (range fun a => fun x => φ (z a * x))
  let W := Submodule.span ℂ (range fun b => fun x => φ (x * k b))
  obtain ⟨f, hf, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℂ (range fun b => fun x => φ (x * k b))
  choose b hb using hf
  let R (i : Fin (Module.finrank ℂ W)) : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
    LinearMap.funLeft ℂ ℂ (· * k (b i))
  let S : (A → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.funLeft ℂ ℂ j
  let W' := ⨆ i : Fin (Module.finrank ℂ W), V.map (R i)
  let : FiniteDimensional ℂ (W'.map S) := Module.Finite.map _ _
  apply Submodule.finiteDimensional_of_le (S₂ := W'.map S)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, c⟩, rfl⟩
  let L : (A → ℂ) →ₗ[ℂ] (A → ℂ) := LinearMap.funLeft ℂ ℂ (z a * ·)
  have hL : W ≤ W'.comap L := by
    change Submodule.span ℂ (range fun b => fun x => φ (x * k b)) ≤ _
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← hb i]
    apply le_iSup (fun i => V.map (R i)) i
    refine ⟨fun x => φ (z a * x), Submodule.subset_span (mem_range_self a), funext fun x => ?_⟩
    exact congrArg φ (mul_assoc (z a) x (k (b i))).symm
  exact ⟨L (fun x => φ (x * k c)), hL (Submodule.subset_span (mem_range_self c)), rfl⟩

private theorem exists_sliceCoordinates {X I : Type} (v : I → X → ℂ)
    [FiniteDimensional ℂ (Submodule.span ℂ (range v))] :
    ∃ (d : ℕ) (u : Fin d → I) (s : Finset X) (C : ℝ), 0 ≤ C ∧
      ∀ a : I, ∃ c : Fin d → ℂ, v a = ∑ i, c i • v (u i) ∧
        ∀ B : ℝ, 0 ≤ B → (∀ x ∈ s, ‖v a x‖ ≤ B) → ∀ i, ‖c i‖ ≤ C * B := by
  let d := Module.finrank ℂ (Submodule.span ℂ (range v))
  obtain ⟨f, hf, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range v)
  choose u hu using hf
  let W := Submodule.span ℂ (range f)
  let b := Module.Basis.span hli
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  obtain ⟨s, _, hs⟩ := Archimedean.FiniteFunctionSpaces.exists_finset_eval_injective
    (Module.finrank ℂ W) W rfl
  let E : W →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun x => (LinearMap.proj x.val).comp W.subtype
  have hE : LinearMap.ker E = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun w hw => ?_
    apply Subtype.ext
    exact hs w.val w.property fun x hx => congrFun hw ⟨x, hx⟩
  let L : (s → ℂ) →L[ℂ] (Fin d → ℂ) :=
    (b.equivFun.toLinearMap.comp E.leftInverse).toContinuousLinearMap
  refine ⟨d, u, s, ‖L‖, norm_nonneg _, fun a => ?_⟩
  let w : W := ⟨v a, by
    change v a ∈ Submodule.span ℂ (range f)
    rw [hspan]
    exact Submodule.subset_span (mem_range_self a)⟩
  refine ⟨fun i => b.repr w i, ?_, fun B hB hval i => ?_⟩
  · have hb : (w : X → ℂ) = ∑ i, b.repr w i • (b i : X → ℂ) := by
      conv_lhs => rw [← b.sum_repr w]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    calc v a = (w : X → ℂ) := rfl
      _ = ∑ i, b.repr w i • (b i : X → ℂ) := hb
      _ = ∑ i, b.repr w i • v (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hu i]
        exact congrArg (b.repr w i • ·) (Module.Basis.coe_span_apply hli i)
  · have hL : L (E w) = fun i => b.repr w i := by
      change b.equivFun (E.leftInverse (E w)) = _
      rw [E.leftInverse_apply_of_inj hE]
      rfl
    have hnorm : ‖E w‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun x => hval x.val x.property
    calc
      _ = ‖L (E w) i‖ := congrArg norm (congrFun hL i).symm
      _ ≤ ‖L (E w)‖ := norm_le_pi_norm _ _
      _ ≤ ‖L‖ * ‖E w‖ := L.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "j" => fam.l J ≫ fam.p J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => map F M G j
local notation "rad[" I "]" => SubgroupFunctor.range (fam.iU I ≫ fam.p I)

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono
omit [NumberField F] in
local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J

/-- Left translates of an automorphic form on `U_J(𝔸) M_J(F) \ G(𝔸)` by positive central
torus points of `M_J` span a finite-dimensional space. -/
theorem finiteDimensional_span_centralTranslates
    {K : Subgroup AG} (hmax : IsMaximalCompactSubgroup F G K)
    (hKP : IsIwasawaCompact (fam.p J) K)
    {N d : ℕ} {rho : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    (hrho : IsClosedSubgroup rho) {φ : AG → ℂ}
    (hφ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J φ)
    {Z : Type} (z : Z → AG) (hz : ∀ a, z a ∈ positiveCentralTorusPoints fam.T fam.i j) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun a => fun x => φ (z a * x))) := by
  have hP := (fam.isCompatible J).parabolic
  have hLevi := (fam.isCompatible J).levi
  have hU := fam.isUnipotentRadical J
  have hfin := constantTermSplitComponentFiniteness F G (fam.P J) (fam.M J) (fam.U J)
    (fam.P J) (fam.M J) (fam.U J) fam.T (fam.p J) (fam.iU J) (fam.l J) (fam.p J) (fam.iU J)
    (fam.l J) fam.i tL fam.connectedReductive hP hU hLevi hP hU hLevi fam.maximalSplit
    (fam.torus_comp J) le_rfl K hmax hKP rho hsmooth _ φ hrho hφ
  let : CompactSpace (RationalQuotient F G rad[J]) := fam.compactSpace_radicalRationalQuotient J
  have hct : subgroupConstantTerm F (fam.iU J ≫ fam.p J) φ = φ := by
    funext g
    have : IsClosed (adelicPoints F G rad[J] : Set AG) := isClosed_adelicPoints_range F G _
    let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G rad[J]) :=
      normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
    have hrad (v : adelicPoints F G rad[J]) (x : AG) : φ (v.val * x) = φ x :=
      hφ.1 v.val (Subgroup.mem_sup_left v.property) x
    unfold subgroupConstantTerm
    simp_rw [hrad]
    simp
  rw [hct] at hfin
  refine @Submodule.finiteDimensional_of_le ℂ _ _ _ _ _ _ hfin (Submodule.span_mono ?_)
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨z a, hz a⟩, rfl⟩

/-- An element of `M_J(𝔸)` whose image centralizes the image of `M_J(𝔸)` is central. -/
private theorem commute_of_mem_centralizer {w : AM}
    (hw : jA w ∈ Subgroup.centralizer (Set.range jA)) (x : AM) : x * w = w * x := by
  apply (isClosedEmbedding_map_of_isClosedSubgroup F j (fam.isClosedSubgroup_levi J)).injective
  rw [map_mul, map_mul]
  exact Subgroup.mem_centralizer_iff.mp hw (jA x) ⟨x, rfl⟩

/-- **Single Levi estimate.** For the standard Levi `M_J`, with the projected compact
`π(P_J(𝔸) ∩ K)` and a fixed truncation threshold, the truncations on `M_J` of the functions
`v ↦ φ(z v k)`, for `z` in the positive central torus of `M_J` and `k ∈ K`, decrease rapidly
on norm-one Siegel sets of `M_J`, with a constant which is a fixed power of the height of `z`. -/
theorem exists_threshold_centralSlice_bound
    {K : Subgroup AG} (hmax : IsMaximalCompactSubgroup F G K)
    (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (hKP : IsIwasawaCompact (fam.p J) K)
    (DL : RelativeRootReflectionData tL)
    (hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ Tp : V fam.T, (∀ β ∈ simpleRelativeRoots tL fam.ν, c < eval fam.T β Tp) →
      ∀ φ : AG → ℂ, fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J φ →
      ∀ CM : AdelicSiegelFactors.CompactFactors F M (Standard.unipotentScheme tL fam.ν ∅)
          (Standard.leviScheme tL fam.ν ∅),
        CM.compactSubgroup = fam.projectedLeviCompact J K →
      ∀ (T₁ : V fam.T) {Z : Type} (z : Z → AM),
        (∀ a, jA (z a) ∈ positiveCentralTorusPoints fam.T fam.i j) →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : Z) (k : K) (y : AM),
        y ∈ siegelSet hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL CM
          (simpleFinset fam.ν hL hiL) T₁ →
        y ∈ normOneSubgroup F M →
        ‖truncation hL hiL DL (fam.projectedLevi_isIwasawaCompact J hK) hρL Tp
            (fun v => φ (jA (z a) * jA v * k.val)) y‖ ≤
          B * adelicHeightAtLeastOne rho (jA (z a)) ^ r *
            adelicSourceNorm F M (rho.restrict j) y ^ (-(n : ℝ)) := by
  have hcl : IsClosedSubgroup (rho.restrict j) := (fam.isClosedSubgroup_levi J).comp hrho
  have hKR := fam.projectedLevi_isIwasawaCompact J hK
  obtain ⟨c, hc⟩ := ArthurTruncation.iwasawaTruncationRapidDecay F M fam.T tL fam.ν hL hiL hνL DL
    (fam.projectedLeviCompact J K) hKR hρL (rho.restrict j) (fam.leviSmooth J) hN hcl
  refine ⟨c, fun Tp hTp φ hφ CM hCM T₁ Z z hz => ?_⟩
  let hsM := fam.leviSmooth J
  let hcM := adelicDifferentialCommutator_of_smooth F M hsM
  let v : Z × K → AM → ℂ := fun p y => φ (jA (z p.1) * jA y * p.2.val)
  have hspanZ : FiniteDimensional ℂ
      (Submodule.span ℂ (range fun a => fun x => φ (jA (z a) * x))) :=
    fam.finiteDimensional_span_centralTranslates J hmax hKP hrho hφ (fun a => jA (z a)) hz
  have hspanK : FiniteDimensional ℂ
      (Submodule.span ℂ (range fun b : K => fun x => φ (x * b.val))) :=
    finiteDimensional_span_compactTranslates hmax hφ.2.1 hφ.2.2.1
  have hspan : FiniteDimensional ℂ (Submodule.span ℂ (range v)) :=
    finiteDimensional_span_twoSidedSlices φ (fun a => jA (z a)) (fun b : K => b.val) jA
  obtain ⟨dd, u, s, Cc, hCc, hcoord⟩ := exists_sliceCoordinates v
  obtain ⟨r, hr, hgrowth⟩ :=
    RepresentationGrowth.HasModerateGrowthFunction.exists_compact_mul_le_height hφ.2.2.2.2
  obtain ⟨Bs, hBs, hsample⟩ := hgrowth (jA '' (s : Set AM) * (K : Set AG))
    ((s.finite_toSet.image _).isCompact.mul hmax.1)
  obtain ⟨H, hH, hslice⟩ := fam.exists_leviCompact_isAutomorphicOn_slices J hmax hφ
  have hauto (p : Z × K) : IsAutomorphicFunctionOn F M hsM hcM (rationalSubgroup F M) H
      (rho.restrict j) (v p) := by
    have h := (hslice p.2).leftTranslate hcM (z p.1)
    have hconj : (MulAut.conj (z p.1)⁻¹).toMonoidHom = MonoidHom.id AM := by
      refine MonoidHom.ext fun x => ?_
      change (z p.1)⁻¹ * x * (z p.1)⁻¹⁻¹ = x
      rw [inv_inv, mul_assoc, fam.commute_of_mem_centralizer J (hz p.1).2 x, inv_mul_cancel_left]
    rw [hconj, Subgroup.map_id] at h
    convert h using 1
    funext y
    simp only [v, map_mul]
  have hbasis (i : Fin dd) : ∃ f : FinitePlotSmoothRationalFunctions F M,
      HasAdelicUniformModerateGrowth F M (rho.restrict j) hsM hcM f ∧
        evaluate F M f.val = v (u i) := by
    obtain ⟨f, hf, hfe⟩ := rationalAutomorphicRealization (rho.restrict j) hsM hcM H (v (u i))
      (hauto (u i))
    exact ⟨f, adelicAutomorphicUniformGrowth F M H (rho.restrict j) hsM hL hcl hH hN f hf, hfe⟩
  choose f hfgrowth hfeval using hbasis
  refine ⟨r, hr, fun n => ?_⟩
  have hdecay (i : Fin dd) := hc Tp hTp (f i) (hfgrowth i) CM hCM T₁ n
  choose Bi hBi using hdecay
  refine ⟨Cc * Bs * ∑ i, |Bi i|, fun a k y hy hy1 => ?_⟩
  obtain ⟨cs, hv, hcs⟩ := hcoord (a, k)
  let Hz := adelicHeightAtLeastOne rho (jA (z a)) ^ r
  have hHz : 0 ≤ Hz := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) r
  have hcsb (i : Fin dd) : ‖cs i‖ ≤ Cc * (Bs * Hz) := by
    refine hcs (Bs * Hz) (mul_nonneg hBs.le hHz) (fun x hx => ?_) i
    change ‖φ (jA (z a) * jA x * k.val)‖ ≤ _
    rw [mul_assoc]
    exact hsample (jA (z a)) _ (Set.mul_mem_mul ⟨x, hx, rfl⟩ k.property)
  let S := adelicSourceNorm F M (rho.restrict j) y ^ (-(n : ℝ))
  have hS : 0 ≤ S := Real.rpow_nonneg (adelicSourceNorm_pos F M (rho.restrict j) hN y).le _
  have htr : truncation hL hiL DL hKR hρL Tp (fun v => φ (jA (z a) * jA v * k.val)) y =
      ∑ i, cs i * truncation hL hiL DL hKR hρL Tp (evaluate F M (f i).val) y := by
    have hfun : (fun v => φ (jA (z a) * jA v * k.val)) =
        fun x => ∑ i, cs i * v (u i) x := by
      funext x
      have := congrFun hv x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hfun, ArthurTruncation.truncation_finsetSum hL hiL hνL DL hKR hρL Tp Finset.univ
      (fun i x => cs i * v (u i) x)
      (fun i _ => continuous_const.mul (hauto (u i)).2.1.1)
      (fun i _ g hg x => congrArg (cs i * ·) ((hauto (u i)).1 g hg x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ArthurTruncation.truncation_const_mul, hfeval i]
  rw [htr]
  calc
    _ ≤ ∑ i, ‖cs i * truncation hL hiL DL hKR hρL Tp (evaluate F M (f i).val) y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (Cc * (Bs * Hz)) * (|Bi i| * S) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hcsb i) (((hBi i) y hy hy1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hS)) (norm_nonneg _)
        (mul_nonneg hCc (mul_nonneg hBs.le hHz))
    _ = Cc * Bs * (∑ i, |Bi i|) * Hz * S := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

end Langlands.Global.StandardParabolicFamily
