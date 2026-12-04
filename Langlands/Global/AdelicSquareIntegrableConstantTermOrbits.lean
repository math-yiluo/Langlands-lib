import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Automorphic.GroupSchemeHarishChandraFinitenessProof
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicRelativeExponentCoefficients
import Langlands.Global.CuspidalTestExpansion.PieceExponent

/-! # Constant terms of square-integrable inducing forms: orbits under the split component

Let `Q ⊊ P` be standard parabolic subgroups and `φ ∈ 𝒜²_P` a square-integrable inducing form
(Lapid 2011, §2, p.311). The constant term `φ_Q` is a finite sum of functions `f_j` with
`f_j(a g) = a^{λ_j} p_{j,g}(H_Q(a))` for `a` in the positive split component `A_Q`, with
polynomials `p_{j,g}` of bounded degree, and the exponents `λ_j = μ_j + ρ_Q` satisfy
`Re μ_j = ∑_{α ∈ Δ_0^P ∖ Δ_0^Q} d_{j,α} α` on `𝔞_Q` with all `d_{j,α} < 0`
(`StandardParabolicFamily.exists_polynomialOrbits_constantTerm_of_squareIntegrable`).

The exponents `λ_j` are those of the ordinary action of `A_Q`, and `μ_j` are the exponents
normalized by the half modulus as in Lapid 2011, §2, (1), p.311; the signs concern `μ_j`, not
`λ_j`. This is the form of the square-integrability criterion (Mœglin–Waldspurger, *Spectral
decomposition and Eisenstein series*, I.4.11, pp.74–77, as used in the proof of Lemma 6, Lapid
2011, §6, p.322) used in the proof of convergence of the `ω`-twisted integrals of truncated
square-integrable forms near `ω = 0` (Lapid 2011, §5.2, p.320). -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RealTorusSpace
  PositiveRealTorus AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν

/-- **Norms of characters at torus points.** Let `x` be a point of `P_J(𝔸)` with the same image in
`G(𝔸)` as a point `t` of the maximal split torus whose logarithm is the functional of a real
cocharacter `v`. Then `|x^μ| = e^{⟨Re μ, v⟩}` for every parameter `μ ∈ 𝔞_{J,ℂ}^*`. -/
theorem norm_parameterPower_eq_exp_pair (J : Idx) (mu : ComplexCharacterParameter F (fam.P J))
    {x : AdelicGroupPoints F (fam.P J)} {t : AdelicGroupPoints F fam.T.toGrp} {v : V fam.T}
    (ht : map F (fam.P J) G (fam.p J) x = map F fam.T.toGrp G fam.i t)
    (hv : characterLog F fam.T.toGrp t = cocharacterFunctional v) :
    ‖parameterPower F (fam.P J) mu x‖ =
      Real.exp (pair fam.T (fam.chamberEmbedding J (parameterRealPart F (fam.P J) mu)) v) := by
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let m := fam.torus J ≫ fam.l J
  have hm : m ≫ fam.p J = fam.i := by simpa only [m, Category.assoc] using fam.torus_comp J
  have hx : x = map F fam.T.toGrp (fam.P J) m t := by
    apply (isClosedEmbedding_map F (fam.P J) G (fam.p J)).injective
    rw [← map_comp_apply_of_hom, hm]
    exact ht
  rw [hx, parameterPower, Complex.norm_exp, complexParameterPairing_re, characterLog_map,
    ← realParameterPairing_pullback]
  have h (u : RealCharacterParameter F (fam.P J)) :
      realCharacterParameterPullback m u = fam.chamberEmbedding J u := by
    induction u using TensorProduct.inductionOn with
    | tmul t χ => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, hv]
  congr 1
  generalize fam.chamberEmbedding J (parameterRealPart F (fam.P J) mu) = u
  induction u using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [realParameterPairing_tmul, cocharacterFunctional_apply,
      show s ⊗ₜ[ℤ] χ = s • ((1 : ℝ) ⊗ₜ[ℤ] χ) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

omit [NumberField F] in
/-- **Strictly negative exponents on the split component.** Let `Q ≤ I` and let the normalized
parameter `μ` of `P_Q` have strictly negative relative simple-root coefficients in `M_I`. Then
there are `d_α < 0` such that `⟨Re μ, v⟩ = ∑_{α ∈ Δ_0^I ∖ Δ_0^Q} d_α ⟨α, v⟩` for every
`v ∈ 𝔞_Q`: the two sides differ by the pairing of `v` with a combination of the simple roots of
`M_Q`, which vanish on `𝔞_Q`. -/
theorem exists_pair_chamberEmbedding_eq_sum (I Q : Idx) [Fintype (fam.OmittedLeviSimpleRoot I Q)]
    {mu : ComplexCharacterParameter F (fam.P Q)}
    (h : fam.HasNegativeRelativeExponentCoefficients I Q mu) :
    ∃ d : characterLattice fam.T → ℝ, (∀ α, d α < 0) ∧
      ∀ S : Finset (characterLattice fam.T),
        (S : Set (characterLattice fam.T)) = I.val \ Q.val →
        ∀ v ∈ rootAnnihilator fam.T Q.val,
          pair fam.T (fam.chamberEmbedding Q (parameterRealPart F (fam.P Q) mu)) v =
            ∑ α ∈ S, d α * eval fam.T α v := by
  classical
  obtain ⟨d₀, hd₀, hres⟩ := h
  let d : characterLattice fam.T → ℝ := fun α =>
    if h : α ∈ simpleRelativeRoots fam.i fam.ν ∧ α ∈ I.val ∧ α ∉ Q.val then
      d₀ ⟨⟨α, h.1⟩, h.2⟩ else -1
  refine ⟨d, fun α => ?_, fun S hS v hv => ?_⟩
  · dsimp only [d]
    split_ifs with h
    · exact hd₀ _
    · norm_num
  · have hker : fam.chamberEmbedding Q (parameterRealPart F (fam.P Q) mu) -
        ∑ α : fam.OmittedLeviSimpleRoot I Q, d₀ α ⊗ₜ[ℤ] α.val.val ∈
        Submodule.span ℝ ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' Q.val) := by
      rw [← fam.ker_restrictReal_splitComponent Q, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hres
    have hzero : ∀ w ∈ Submodule.span ℝ
        ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' Q.val), pair fam.T w v = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨α, hα, rfl⟩ := hw
        rw [← eval_eq_pair]
        exact (mem_rootAnnihilator _ _).mp hv α hα
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
    have h1 := hzero _ hker
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [h1, map_sum, LinearMap.sum_apply]
    refine Finset.sum_bij (fun α _ => α.val.val) ?_ ?_ ?_ ?_
    · intro α _
      rw [← Finset.mem_coe, hS]
      exact ⟨α.property.1, α.property.2⟩
    · intro a _ b _ hab
      exact Subtype.ext (Subtype.ext hab)
    · intro β hβ
      rw [← Finset.mem_coe, hS] at hβ
      exact ⟨⟨⟨β, I.property hβ.1⟩, hβ.1, hβ.2⟩, Finset.mem_univ _, rfl⟩
    · intro α _
      have hdα : d α.val.val = d₀ α := by
        dsimp only [d]
        rw [dite_eq_left ⟨α.val.property, α.property.1, α.property.2⟩]
      rw [hdα, show d₀ α ⊗ₜ[ℤ] α.val.val = d₀ α • ((1 : ℝ) ⊗ₜ[ℤ] α.val.val) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply,
        smul_eq_mul, ← eval_eq_pair]

set_option maxHeartbeats 2200000 in
/-- **Strict signs of the exponents of a proper constant term of a square-integrable inducing
form** (Mœglin–Waldspurger I.4.11): every nonzero component of an exponent decomposition of the
constant term `φ_Q`, `Q ⊊ I`, of `φ ∈ 𝒜²_I` has a normalized exponent with strictly negative
relative simple-root coefficients in `M_I`.

The proof is that of `squareIntegrableConstantTermExponentSigns`, which does not use the
maximality of the compact subgroups `K ∩ M_J(𝔸)` assumed there. -/
theorem hasNegativeRelativeExponentCoefficients_of_squareIntegrable
    {K : Subgroup (AdelicGroupPoints F G)} (hKmax : IsMaximalCompactSubgroup F G K)
    (hKmin : IsIwasawaCompact (fam.p fam.bot) K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (I : Idx) {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKmin.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ)
    (Q : Idx) [Fintype (fam.OmittedLeviSimpleRoot I Q)] (hQI : Q < I)
    {s : Finset (ComplexCharacterParameter F (fam.P Q))}
    {c : ComplexCharacterParameter F (fam.P Q) → AdelicGroupPoints F G → ℂ}
    (hDec : fam.IsAutomorphicExponentDecomposition hsmooth (K.comap (ofInfinite F G).toMonoidHom)
      rho Q (fam.constantTerm Q φ) s c)
    {mu : ComplexCharacterParameter F (fam.P Q)} (hmu : mu ∈ s) (hne : c mu ≠ 0) :
    fam.HasNegativeRelativeExponentCoefficients I Q mu := by
  obtain ⟨T₀, j, hsetup⟩ :=
    exists_isSiegelAlgebraicSetup fam.connectedReductive fam.i fam.maximalSplit fam.ν fam.generic
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    have hsub := subsingleton_adelicGroupPoints_of_rank_zero rho hrho
    obtain ⟨β, hβI, _⟩ := Set.not_subset.mp (show ¬ I.val ⊆ Q.val from hQI.not_ge)
    let α : simpleRelativeRoots fam.i fam.ν := ⟨β, I.property hβI⟩
    obtain ⟨r, _, hpos, _, _⟩ := fam.exists_siegelFundamentalRays j hsetup
    let t := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) (r α).val
    let : IsAffineHom fam.T.X.hom := fam.maximalSplit.isSplitSubtorus.1.isAffineHom
    let : IsAffine fam.T.X.left := isAffine_of_isAffineHom fam.T.X.hom
    have ht : t = 1 :=
      (isClosedEmbedding_map_of_isClosedSubgroup F fam.i
        fam.maximalSplit.isSplitSubtorus.2).injective (hsub.elim _ _)
    have h := hpos α
    rw [characterLog_comp] at h
    change 0 < characterLog F fam.T.toGrp t α.val at h
    rw [ht, characterLog_one] at h
    exact (lt_irrefl (0 : ℝ) h).elim
  · have hDecay := squareIntegrableInducedFormAmbientDecay F G fam.connectedReductive K rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) hKmax hrho hN fam hKmin I φ hφ T₀ j
      hsetup
    exact fam.inducingConstantTermStrictSigns T₀ j hsetup rho hN hrho I Q hQI.le hsmooth
      (K.comap (ofInfinite F G).toMonoidHom) φ hφ.1 hφ.2.1 hDecay s c hDec mu hmu hne

set_option maxHeartbeats 1600000 in
/-- **Constant terms of square-integrable inducing forms.** Let `Q ⊊ I` be standard indices and
`φ ∈ 𝒜²_I`. Then `φ_Q = ∑_j f_j` for finitely many functions `f_j` with polynomial orbits
`f_j(a g) = a^{λ_j} p_{j,g}(H_Q(a))` under the positive split component `A_Q`, of degree at most
`n`, and there are `d_{j,α} < 0` such that
`|x^{λ_j}| = |x^{ρ_Q}| e^{∑_{α ∈ Δ_0^I ∖ Δ_0^Q} d_{j,α} ⟨α, v⟩}`
for every point `x` of `P_Q(𝔸)` with the same image in `G(𝔸)` as a point of the maximal split torus
whose logarithm is the functional of a real cocharacter `v ∈ 𝔞_Q`.

The `f_j` are the nonzero components of the decomposition of `φ_Q` into automorphic forms with
normalized exponents `μ_j` (`adelicNormalizedExponentDecompositionReduction`), `λ_j = μ_j + ρ_Q`,
and the signs are those of `hasNegativeRelativeExponentCoefficients_of_squareIntegrable`. -/
theorem exists_polynomialOrbits_constantTerm_of_squareIntegrable
    {K : Subgroup (AdelicGroupPoints F G)} (hKmax : IsMaximalCompactSubgroup F G K)
    (hKmin : IsIwasawaCompact (fam.p fam.bot) K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (I Q : Idx) (hQI : Q < I) {φ : AdelicGroupPoints F G → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKmin.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (fam.p I) (fam.iU I) (fam.l I) φ) :
    ∃ (k n : ℕ) (lam : Fin k → ComplexCharacterParameter F (fam.P Q))
      (f : Fin k → AdelicGroupPoints F G → ℂ) (dc : Fin k → characterLattice fam.T → ℝ),
      (∀ j, fam.HasPolynomialOrbit Q (lam j) n (f j)) ∧ fam.constantTerm Q φ = ∑ j, f j ∧
      (∀ j α, dc j α < 0) ∧
      ∀ j, ∀ S : Finset (characterLattice fam.T),
        (S : Set (characterLattice fam.T)) = I.val \ Q.val →
        ∀ (x : AdelicGroupPoints F (fam.P Q)) (t : AdelicGroupPoints F fam.T.toGrp)
          (v : V fam.T), v ∈ rootAnnihilator fam.T Q.val →
          map F (fam.P Q) G (fam.p Q) x = map F fam.T.toGrp G fam.i t →
          characterLog F fam.T.toGrp t = cocharacterFunctional v →
          ‖parameterPower F (fam.P Q) (lam j) x‖ =
            ‖fam.halfModulus Q x‖ * Real.exp (∑ α ∈ S, dc j α * eval fam.T α v) := by
  classical
  have hfin : Finite (simpleRelativeRoots fam.i fam.ν) :=
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).to_subtype
  let : Fintype (fam.OmittedLeviSimpleRoot I Q) := Fintype.ofFinite _
  have hCT := constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth
    hrho I Q hQI.le φ hφ.1
  obtain ⟨s, c, hDec⟩ :=
    (adelicNormalizedExponentDecompositionReduction parabolicHarishChandraFiniteness)
      F G fam.connectedReductive K rho hsmooth hKmax hrho fam hKmin Q _ hCT
  let s' := s.filter fun mu => c mu ≠ 0
  have hsum : fam.constantTerm Q φ = ∑ mu ∈ s', c mu := by
    rw [hDec.sum_eq, Finset.sum_filter_ne_zero]
  have hexp : ∀ mu ∈ s', ∃ n : ℕ,
      fam.HasPolynomialOrbit Q (mu + halfModulusParameter F (fam.P Q)) n (c mu) := fun mu hmu =>
    (fam.hasExponent_iff Q mu (c mu)).mp (hDec.exponent mu (Finset.mem_filter.mp hmu).1)
  have hsg : ∀ mu ∈ s', ∃ d : characterLattice fam.T → ℝ, (∀ α, d α < 0) ∧
      ∀ S : Finset (characterLattice fam.T),
        (S : Set (characterLattice fam.T)) = I.val \ Q.val →
        ∀ v ∈ rootAnnihilator fam.T Q.val,
          pair fam.T (fam.chamberEmbedding Q (parameterRealPart F (fam.P Q) mu)) v =
            ∑ α ∈ S, d α * eval fam.T α v := fun mu hmu =>
    fam.exists_pair_chamberEmbedding_eq_sum I Q
      (fam.hasNegativeRelativeExponentCoefficients_of_squareIntegrable hKmax hKmin rho hsmooth hrho
        I hφ Q hQI hDec (Finset.mem_filter.mp hmu).1 (Finset.mem_filter.mp hmu).2)
  choose! nn hnn using hexp
  choose! dd hdd using hsg
  let e := s'.equivFin
  refine ⟨s'.card, s'.sup nn, fun j => (e.symm j).val + halfModulusParameter F (fam.P Q),
    fun j => c (e.symm j).val, fun j => dd (e.symm j).val, fun j => ?_, ?_, fun j α => ?_,
    fun j S hS x t v hv hxt htv => ?_⟩
  · exact (hnn _ (e.symm j).property).mono (Finset.le_sup (e.symm j).property)
  · rw [hsum, ← Finset.sum_coe_sort s' (fun mu => c mu)]
    exact (Equiv.sum_comp e.symm fun x : s' => c x.val).symm
  · exact (hdd _ (e.symm j).property).1 α
  · have h1 := fam.norm_parameterPower_eq_exp_pair Q (e.symm j).val hxt htv
    rw [(hdd _ (e.symm j).property).2 S hS v hv] at h1
    rw [parameterPower_add, norm_mul, mul_comm, h1]
    rfl

end Langlands.Global.StandardParabolicFamily
