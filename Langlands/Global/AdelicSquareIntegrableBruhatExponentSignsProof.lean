import Langlands.Global.AdelicBruhatStrictRootCoefficients
import Langlands.Global.AdelicEisensteinConstantTermPartsStatement
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Group.RelativeWeylSolomonProof

/-! # Lapid's Lemma 6 for one Bruhat cell

`squareIntegrableBruhatExponentSigns` proves `SquareIntegrableBruhatExponentSignsStatement`
(Lapid 2011, Lemma 6, p.322): the real part of a normalized exponent of a square-integrable form,
transported by the minimal Weyl element of a Bruhat cell, is a nonpositive combination of the
simple roots outside the target Levi on the split component of the target.

The source exponent has strictly negative coefficients on the simple roots of `M_P` omitted by
the source of the cell (`squareIntegrableConstantTermExponentSigns`, or
`hasNegativeRelativeExponentCoefficients_of_eq` when the source is `P` itself); the Weyl element
sends these roots to positive roots (`weyl_mem_positiveRelativeRoots`) and the simple roots of the
source Levi to simple roots of the target Levi (`weyl_mem_targetIndex`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RealTorusSpace
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν

omit [NumberField F] in
/-- For each simple root `α` there is a cocharacter pairing positively with `α` and trivially
with the other simple roots (a standard cocharacter of `Δ₀ ∖ {α}`). -/
theorem exists_simpleRoot_cocharacter (α : SimpleRoot fam.i fam.ν) :
    ∃ ζ : cocharacterLattice fam.T, 0 < latticePairing fam.T α.val ζ ∧
      ∀ β ∈ Δ, β ≠ α.val → latticePairing fam.T β ζ = 0 := by
  obtain ⟨ζ, hζ⟩ := (standardCocharacter F G fam.connectedReductive fam.T fam.i fam.maximalSplit
    fam.ν fam.generic (Δ \ {α.val}) Set.sdiff_subset).1
  refine ⟨ζ, hζ.2.2 α.val α.property (fun h => h.2 rfl), fun β hβ hne => ?_⟩
  exact hζ.2.1 β ⟨hβ, fun h => hne h⟩

omit [NumberField F] in
/-- The standard parabolics of a family are monomorphisms of group schemes. -/
theorem mono_p (J : Idx) : Mono (fam.p J) := by
  exact (Grp.forget _).mono_of_mono_map (f := fam.p J)
    (fam.isCompatible J).parabolic.isClosedSubgroup.mono_overHom

/-- **The full-source case of the sign condition.** If `I₁ = I`, every nonzero component of an
automorphic exponent decomposition of the constant term along `P_{I₁}` of an inducing form that
is automorphic on `U_I(𝔸) M_I(F) \ G(𝔸)` and equivariant under the split component of `M_I`
has normalized exponent with real part vanishing on the split component of `P_I`. -/
theorem hasNegativeRelativeExponentCoefficients_of_eq {I I₁ : Idx} (hI : I₁ = I)
    [Fintype (fam.OmittedLeviSimpleRoot I I₁)] {d N : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom}
    {Kinf : Subgroup (InfiniteAdelicGroupPoints F G)} {rho : MatrixRepresentation G (Fin N)}
    {φ : AdelicGroupPoints F G → ℂ} (hφ : fam.IsAutomorphicOn hsmooth Kinf rho I φ)
    (hequiv : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    {s : Finset (ComplexCharacterParameter F (fam.P I₁))}
    {c : ComplexCharacterParameter F (fam.P I₁) → AdelicGroupPoints F G → ℂ}
    (hDec : fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho I₁ (fam.constantTerm I₁ φ) s c)
    {mu : ComplexCharacterParameter F (fam.P I₁)} (hmu : mu ∈ s) (hnonzero : c mu ≠ 0) :
    fam.HasNegativeRelativeExponentCoefficients I I₁ mu := by
  subst hI
  classical
  have hrad : fam.IsRadicalInvariant I₁ φ := by
    intro u g
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp u.property
    exact hφ.1 _ (Subgroup.mem_sup_left ⟨w, hw⟩) g
  have hint : fam.HasIntegrableConstantTerm I₁ φ :=
    fun g => fam.integrable_constantTermIntegrand_of_le I₁ I₁ le_rfl hφ.2.1.1 hφ.1 g
  let label := halfModulusParameter F (fam.P I₁)
  have hunit (b : fam.positiveSplitComponent I₁) :
      ‖parameterPower F (fam.P I₁) mu b.val‖ = 1 := by
    have hzero : fam.unnormalizedExponentDifference I₁ label b.val φ = 0 := by
      funext g
      obtain ⟨a, ha, heq⟩ := b.property
      let z := map F (fam.A I₁).toGrp (fam.M I₁) (fam.a I₁) a
      have hz : z ∈ RestrictionSplitCentre.canonicalSubgroup F (fam.M I₁) := by
        rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
          (fam.isCompatible I₁).splitComponent]
        exact ⟨a, ha, rfl⟩
      have hb : map F (fam.M I₁) (fam.P I₁) (fam.l I₁) z = b.val := by
        rw [← map_comp_apply_of_hom]
        exact heq
      rw [fam.unnormalizedExponentDifference_apply]
      exact sub_eq_zero.mpr (by simpa only [hb, unnormalizedAction, label] using hequiv z hz g)
    have hconstant := fam.constantTerm_unnormalizedExponentDifference (Q := I₁) le_rfl
      hrad b label hint
    rw [hzero] at hconstant
    let shift : Module.End ℂ (AdelicGroupPoints F G → ℂ) :=
      fam.splitComponentRepresentation I₁ b - parameterPower F (fam.P I₁) label b.val • 1
    have hshift : (shift ^ (1 : ℕ)) (∑ lam ∈ s, c lam) = 0 := by
      rw [pow_one, ← hDec.sum_eq]
      funext g
      dsimp only [shift]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      change fam.unnormalizedAction I₁ b.val (fam.constantTerm I₁ φ) g -
        parameterPower F (fam.P I₁) label b.val * fam.constantTerm I₁ φ g = 0
      rw [← fam.unnormalizedExponentDifference_apply, ← congrFun hconstant g]
      simp [constantTerm, subgroupConstantTerm]
    have h := fam.exponent_value_eq_of_shift_sub_pow_sum_eq_zero I₁ s c hDec.exponent
      b _ 1 hshift hmu hnonzero
    have h' : parameterPower F (fam.P I₁) mu b.val * parameterPower F (fam.P I₁) label b.val =
        1 * parameterPower F (fam.P I₁) label b.val := by
      simpa only [parameterPower_add, one_mul] using h
    rw [mul_right_cancel₀ (show parameterPower F (fam.P I₁) label b.val ≠ 0 from
      Complex.exp_ne_zero _) h', norm_one]
  obtain ⟨T₀, j, hsetup⟩ :=
    exists_isSiegelAlgebraicSetup fam.connectedReductive fam.i fam.maximalSplit fam.ν fam.generic
  obtain ⟨r, hoff, hpos, -, -⟩ := fam.exists_siegelFundamentalRays j hsetup
  exact fam.relativeExponentCoefficientsOfRays I₁ I₁ le_rfl T₀ j r hoff hpos mu (fun _ b _ => hunit b)
    (fun α => (α.property.2 α.property.1).elim) (fun α => (α.property.2 α.property.1).elim)
    (fun α => (α.property.2 α.property.1).elim)

omit [NumberField F] in
open Classical in
/-- A sum over the simple roots splits into the roots outside `J` and the roots of `J`. -/
theorem sum_simpleRoots_eq_omitted_add {M : Type*} [AddCommMonoid M]
    [Fintype (SimpleRoot fam.i fam.ν)] (J : Idx) [Fintype (fam.OmittedLeviSimpleRoot fam.top J)]
    (f : SimpleRoot fam.i fam.ν → M) :
    ∑ s, f s = ∑ α : fam.OmittedLeviSimpleRoot fam.top J, f α.val +
      ∑ s : {s : SimpleRoot fam.i fam.ν // s.val ∈ J.val}, f s.val := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : SimpleRoot fam.i fam.ν => s.val ∈ J.val) f,
    add_comm]
  congr 1
  let e : {s : SimpleRoot fam.i fam.ν // ¬ s.val ∈ J.val} ≃ fam.OmittedLeviSimpleRoot fam.top J :=
    { toFun := fun s => ⟨s.val, s.val.property, s.property⟩
      invFun := fun α => ⟨α.val, α.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end StandardParabolicFamily

section RealTorus

variable {k : Type*} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A vector in the real span of characters pairing trivially with `ζ` pairs trivially
with `1 ⊗ ζ`. -/
theorem realTorusPair_eq_zero_of_mem_span {S : Set (characterLattice T)} {ζ : cocharacterLattice T}
    (hS : ∀ x₀ ∈ S, latticePairing T x₀ ζ = 0) {v : Vstar T}
    (hv : v ∈ Submodule.span ℝ ((fun α : characterLattice T => (1 : ℝ) ⊗ₜ[ℤ] α) '' S)) :
    pair T v ((1 : ℝ) ⊗ₜ[ℤ] ζ) = 0 := by
  have hle : Submodule.span ℝ ((fun α : characterLattice T => (1 : ℝ) ⊗ₜ[ℤ] α) '' S) ≤
      LinearMap.ker ((pair T).flip ((1 : ℝ) ⊗ₜ[ℤ] ζ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x₀, hx₀, rfl⟩
    simp [hS x₀ hx₀]
  exact hle hv

/-- `r ⊗ (n • χ) = (r n) ⊗ χ`. -/
theorem realTorus_tmul_nsmul (r : ℝ) (n : ℕ) (χ : characterLattice T) :
    r ⊗ₜ[ℤ] (n • χ) = (r * n) ⊗ₜ[ℤ] χ := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', nsmul_eq_mul, mul_comm]

end RealTorus

namespace StandardParabolicFamily.StandardBruhatConstantTermData

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : StandardBruhatConstantTermData fam I J)

omit [NumberField F] in
/-- A minimal double-coset representative sends the simple roots of `M_I` to positive roots. -/
theorem weyl_mem_positiveRelativeRoots (w : b.Index) {β : characterLattice fam.T}
    (hβ : β ∈ I.val) :
    schemeWeylCharacterAction fam.i w.val β ∈ positiveRelativeRoots fam.i fam.ν := by
  let a : SimpleRoot fam.i fam.ν := ⟨β, I.property hβ⟩
  have hP : rootSet fam.i fam.ν (fam.simpleRootsOfIndex I) = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have ha : a ∈ fam.simpleRootsOfIndex I :=
    (val_mem_rootSet fam.i fam.ν _ a).mp (by rw [hP]; exact hβ)
  exact (b.realizes.2.2.1 w.val a).mp
    ((((minimalityLengthCriterion_proof b.system) _ _ w.val).mp w.property).2 a ha)

omit [NumberField F] in
/-- A minimal double-coset representative sends the simple roots of the source Levi
`M_P ∩ w⁻¹ M_Q w` to simple roots of the target Levi `w M_P w⁻¹ ∩ M_Q`. -/
theorem weyl_mem_targetIndex (w : b.Index) {x₀ : characterLattice fam.T}
    (hx₀ : x₀ ∈ (b.sourceIndex w).val) :
    schemeWeylCharacterAction fam.i w.val x₀ ∈ (b.targetIndex w).val := by
  classical
  have hW := relativeWeylCoxeter F G fam.connectedReductive fam.T fam.i fam.maximalSplit fam.ν
    fam.generic
  let : Finite (SimpleRoot fam.i fam.ν) := hW.2.1
  let : Fintype (SimpleRoot fam.i fam.ν) := Fintype.ofFinite _
  obtain ⟨a, ha, rfl⟩ := hx₀
  have ha' : a ∈ intersectionSubset b.system (fam.simpleRootsOfIndex J)
      (fam.simpleRootsOfIndex I) w.val := ha
  have haI : a ∈ fam.simpleRootsOfIndex I := intersectionSubset_subset _ _ _ _ ha'
  have hmem : w.val * b.system.simple a * w.val⁻¹ ∈
      standardSubgroup b.system (fam.simpleRootsOfIndex J) := by
    simp only [intersectionSubset, Finset.mem_filter] at ha'
    exact ha'.2
  obtain ⟨c, hc, he⟩ := exists_conj_simple_eq_of_isMinimal b.system w.property haI hmem
  have hP : rootSet fam.i fam.ν (fam.simpleRootsOfIndex I) = I.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex I)
  have hpos : schemeWeylCharacterAction fam.i w.val a.val ∈ positiveRelativeRoots fam.i fam.ν :=
    b.weyl_mem_positiveRelativeRoots w (by rw [← hP]; exact (val_mem_rootSet _ _ _ a).mpr haI)
  rw [b.realizes.root_eq_of_conj_simple w.val a c hpos he]
  change c.val ∈ rootSet fam.i fam.ν
    (intersectionSubset b.system (fam.simpleRootsOfIndex I) (fam.simpleRootsOfIndex J) w.val⁻¹)
  rw [val_mem_rootSet]
  simp only [intersectionSubset, Finset.mem_filter]
  refine ⟨hc, ?_⟩
  have hconj : w.val⁻¹ * b.system.simple c * w.val⁻¹⁻¹ = b.system.simple a := by
    rw [← he]
    group
  rw [hconj]
  exact simple_mem_standardSubgroup _ haI

end StandardParabolicFamily.StandardBruhatConstantTermData

open StandardParabolicFamily in
set_option maxHeartbeats 1600000 in
/-- **Lapid 2011, Lemma 6, for one Bruhat cell.** The coefficient `y_α` of the transported real
part on a simple root `α` outside the target Levi is `∑_β d_β k_α(wβ)`, where `d_β < 0` are the
coefficients of the source exponent on the omitted simple roots `β` of `M_P` and `k_α(wβ) ≥ 0` is
the `α`-coordinate of the positive root `wβ`. -/
theorem squareIntegrableBruhatExponentSigns : SquareIntegrableBruhatExponentSignsStatement := by
  intro F _ _ G _ _ _ fam K hKmax hKlevi hKmin N d rho hsmooth hrho I Q φ hφ b w _ s c hDec mu
    hmu hne
  classical
  intro ξ restrict
  let : Fintype (SimpleRoot fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).fintype
  let : Fintype (fam.OmittedLeviSimpleRoot I (b.sourceIndex w)) := Fintype.ofFinite _
  -- the sign condition of the source exponent
  have hsign : fam.HasNegativeRelativeExponentCoefficients I (b.sourceIndex w) mu := by
    rcases lt_or_eq_of_le (b.sourceIndex_le w) with hlt | heq
    · exact squareIntegrableConstantTermExponentSigns F G fam K hKmax hKlevi hKmin rho hsmooth
        hrho I φ hφ (b.sourceIndex w) hlt s c hDec mu hmu hne
    · exact fam.hasNegativeRelativeExponentCoefficients_of_eq heq hφ.1 hφ.2.1 hDec hmu hne
  obtain ⟨dd, hdd, hres⟩ := hsign
  -- the source parameter in `𝔞_0^*`, modulo the span of the source Levi simple roots
  set χ := fam.chamberEmbedding (b.sourceIndex w) (parameterRealPart F (fam.P (b.sourceIndex w)) mu)
    with hχ
  have hspanI : χ - ∑ β : fam.OmittedLeviSimpleRoot I (b.sourceIndex w), dd β ⊗ₜ[ℤ] β.val.val ∈
      Submodule.span ℝ ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) ''
        (b.sourceIndex w).val) := by
    rw [← fam.ker_restrictReal_splitComponent, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hres
  -- Weyl transport
  let W := relativeWeylRealCharacterAction fam.i w.val
  have hWtmul : ∀ (r : ℝ) (x : characterLattice fam.T),
      W (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℤ] schemeWeylCharacterAction fam.i w.val x := fun _ _ => rfl
  have hξW : fam.chamberEmbedding (b.targetIndex w) ξ = W χ := by
    have := fam.mono_p (b.sourceIndex w)
    have h := eisensteinAmbientWeylParameter F G (fam.P (b.sourceIndex w))
      (fam.M (b.sourceIndex w)) (fam.P (b.targetIndex w)) (fam.M (b.targetIndex w)) fam.T fam.i
      (fam.p (b.sourceIndex w)) (fam.l (b.sourceIndex w)) (fam.p (b.targetIndex w))
      (fam.l (b.targetIndex w)) (fam.torus (b.sourceIndex w)) (fam.torus (b.targetIndex w))
      (b.targetLeviRetraction w) (b.lift w) (b.piece w).conjugation (fam.torus_comp _)
      (fam.torus_comp _) (b.targetLeviRetraction_comp w) (b.piece w).weylLevi mu
    rw [b.lift_spec] at h
    exact h
  have hWspan : ∀ v ∈ Submodule.span ℝ ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) ''
      (b.sourceIndex w).val), W v ∈ Submodule.span ℝ
        ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' (b.targetIndex w).val) := by
    intro v hv
    have hle : Submodule.span ℝ ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) ''
        (b.sourceIndex w).val) ≤ (Submodule.span ℝ
          ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' (b.targetIndex w).val)).comap
          (W : RealTorusSpace.Vstar fam.T →ₗ[ℝ] RealTorusSpace.Vstar fam.T) := by
      rw [Submodule.span_le]
      rintro _ ⟨x₀, hx₀, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨_, b.weyl_mem_targetIndex w hx₀, (hWtmul 1 x₀).symm⟩
    exact hle hv
  -- the transported simple roots, in simple-root coordinates
  choose k hk _ using b.exists_nonnegative_weylRoot_coefficients w
  refine ⟨fun α => ∑ β, dd β * (k β α.val : ℝ), fun α => ?_, ?_, fun α => ?_, ?_⟩
  · -- signs
    exact Finset.sum_nonpos fun β _ =>
      mul_nonpos_of_nonpos_of_nonneg (hdd β).le (Nat.cast_nonneg _)
  · -- the restriction to the split component of the target
    have hsum : W (∑ β, dd β ⊗ₜ[ℤ] β.val.val) =
        ∑ β, ∑ s : SimpleRoot fam.i fam.ν, (dd β * (k β s : ℝ)) ⊗ₜ[ℤ] s.val := by
      simp only [map_sum, hWtmul, hk, tmul_sum, realTorus_tmul_nsmul]
    have key : W χ - ∑ α : fam.OmittedLeviSimpleRoot fam.top (b.targetIndex w),
        (∑ β, dd β * (k β α.val : ℝ)) ⊗ₜ[ℤ] α.val.val =
        (∑ β, ∑ s : {s : SimpleRoot fam.i fam.ν // s.val ∈ (b.targetIndex w).val},
          (dd β * (k β s.val : ℝ)) ⊗ₜ[ℤ] s.val.val) +
          W (χ - ∑ β, dd β ⊗ₜ[ℤ] β.val.val) := by
      rw [map_sub, hsum]
      simp only [sum_tmul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [fam.sum_simpleRoots_eq_omitted_add (b.targetIndex w), Finset.sum_add_distrib]
      abel
    rw [hξW, ← sub_eq_zero, ← map_sub]
    change W χ - _ ∈ LinearMap.ker (rationalCharacterRestrictReal
      (CommGroupScheme.groupHom (fam.f (b.targetIndex w))))
    rw [fam.ker_restrictReal_splitComponent, key]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun β _ => Submodule.sum_mem _ fun s _ => ?_)
      (hWspan _ hspanI)
    rw [show (dd β * (k β s.val : ℝ)) ⊗ₜ[ℤ] s.val.val =
      (dd β * (k β s.val : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] s.val.val) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, s.property, rfl⟩)
  · -- vanishing of a coefficient
    obtain ⟨ζ, hζpos, hζ0⟩ := fam.exists_simpleRoot_cocharacter α.val
    have hcoef : ∀ β : fam.OmittedLeviSimpleRoot I (b.sourceIndex w),
        latticePairing fam.T (schemeWeylCharacterAction fam.i w.val β.val.val) ζ =
          k β α.val * latticePairing fam.T α.val.val ζ := by
      intro β
      rw [hk β, map_sum, LinearMap.sum_apply, Finset.sum_eq_single α.val]
      · simp
      · intro s _ hs
        rw [map_nsmul, LinearMap.smul_apply,
          hζ0 s.val s.property (fun h => hs (Subtype.ext h)), smul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    constructor
    · intro hy β hβ
      have hterms := (Finset.sum_eq_zero_iff_of_nonpos fun β _ =>
        mul_nonpos_of_nonpos_of_nonneg (hdd β).le (Nat.cast_nonneg (k β α.val))).mp hy
      have hk0 : ∀ β' : fam.OmittedLeviSimpleRoot I (b.sourceIndex w), k β' α.val = 0 := by
        intro β'
        rcases mul_eq_zero.mp (hterms β' (Finset.mem_univ _)) with h | h
        · exact absurd h (hdd β').ne
        · exact_mod_cast h
      by_cases hβ₁ : β ∈ (b.sourceIndex w).val
      · have hJ := b.weyl_mem_targetIndex w hβ₁
        apply AddSubgroup.subset_closure
        refine ⟨(b.targetIndex w).property hJ, fun h => α.property.2 ?_⟩
        rw [Set.mem_singleton_iff.mp h] at hJ
        exact hJ
      · let β' : fam.OmittedLeviSimpleRoot I (b.sourceIndex w) :=
          ⟨⟨β, I.property hβ⟩, hβ, hβ₁⟩
        change schemeWeylCharacterAction fam.i w.val β'.val.val ∈ _
        rw [hk β']
        refine AddSubgroup.sum_mem _ fun s _ => ?_
        by_cases hs : s = α.val
        · rw [hs, hk0 β', zero_smul]
          exact AddSubgroup.zero_mem _
        · exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure
            (show s.val ∈ simpleRelativeRoots fam.i fam.ν \ {α.val.val} from
              ⟨s.property, fun h => hs (Subtype.ext h)⟩)) _
    · intro h
      apply Finset.sum_eq_zero
      intro β _
      have hle : AddSubgroup.closure (simpleRelativeRoots fam.i fam.ν \ {α.val.val}) ≤
          ((latticePairing fam.T).flip ζ).toAddMonoidHom.ker := by
        rw [AddSubgroup.closure_le]
        intro x hx
        exact hζ0 x hx.1 hx.2
      have hz : latticePairing fam.T (schemeWeylCharacterAction fam.i w.val β.val.val) ζ = 0 :=
        hle (h β.val.val β.property.1)
      rw [hcoef β] at hz
      have hk0 : k β α.val = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact_mod_cast h
        · exact absurd h hζpos.ne'
      simp [hk0]
  · -- a vanishing transported exponent forces full source
    intro hξ
    by_contra hneq
    obtain ⟨β₀, hβ₀I, hβ₀⟩ : ∃ β ∈ I.val, β ∉ (b.sourceIndex w).val := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      exact hneq (le_antisymm (b.sourceIndex_le w) fun β hβ => hcon β hβ)
    let β' : fam.OmittedLeviSimpleRoot I (b.sourceIndex w) := ⟨⟨β₀, I.property hβ₀I⟩, hβ₀I, hβ₀⟩
    obtain ⟨ζ, hζpos, hζ0⟩ := fam.exists_simpleRoot_cocharacter β'.val
    have hχ0 : χ = 0 := by
      have h0 : W χ = 0 := by rw [← hξW, hξ, map_zero]
      exact (LinearEquiv.map_eq_zero_iff W).mp h0
    have hv := hspanI
    rw [hχ0, zero_sub] at hv
    have hpair := realTorusPair_eq_zero_of_mem_span (ζ := ζ)
      (fun x₀ hx₀ => hζ0 x₀ ((b.sourceIndex w).property hx₀) (fun h => hβ₀ (by
        have h' : x₀ = β₀ := h
        subst h'
        exact hx₀))) hv
    rw [map_neg, LinearMap.neg_apply, neg_eq_zero, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single β'] at hpair
    · rw [pair_tmul_tmul, mul_one] at hpair
      have hlt : dd β' * (latticePairing fam.T β₀ ζ : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (hdd β') (by exact_mod_cast hζpos)
      exact hlt.ne hpair
    · intro β _ hβ
      rw [pair_tmul_tmul,
        hζ0 β.val.val β.val.property (fun h => hβ (Subtype.ext (Subtype.ext h))), Int.cast_zero,
        mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim

end Langlands.Global
