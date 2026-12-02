import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.EisensteinConstantTerm.CellSeries
import Langlands.Global.EisensteinConstantTerm.Reduction
import Langlands.Global.EisensteinConstantTerm.GeometricLemmaUnfoldingProof

/-! # Constant terms of partial Eisenstein series over standard Bruhat cells

* `exists_rationalImage_mul_iff_mem_doubleCoset`: for rational normalizer points `n`, `m` of the
  maximal split torus and standard parabolics `P = P_I`, `Q = P_J`, the point `n` lies in the
  rational double coset `Q(F) m P(F)` exactly when the Weyl element of `n` lies in the Weyl
  double coset `W_Q w_m W_P`.
* `StandardBruhatConstantTermData.constantTerm_cellSeries`: for standard Bruhat data of the pair
  `(P, Q)`, suppose `D ⊆ G(𝔸)` intersects `G(F)` in the union of the double cosets `Q(F) w P(F)`
  indexed by `S`. The constant term along `Q` of the partial Eisenstein series of `φ_λ` over the cosets
  `P(F) γ` with `γ⁻¹ ∈ D` is the sum of the Bruhat summands
  `∑_{w ∈ S} E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)`, provided the Eisenstein series converges absolutely
  and locally uniformly at `λ`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing
  Langlands.GroupScheme.GaloisPointComparison EisensteinConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

section Geometry

variable {CM : CoxeterMatrix (SimpleRoot fam.i fam.ν)}
  (cs : CoxeterSystem CM (relativeWeylGroup fam.i))
  (P Q : Finset (SimpleRoot fam.i fam.ν))
  (I J : StandardIndex F G fam.i fam.ν)

set_option maxHeartbeats 1800000 in
/-- **Rational and Weyl double cosets.** For rational normalizer points `n`, `m`, the point `n`
lies in `Q(F) m P(F)` (for the standard parabolics `P = P_I`, `Q = P_J` with simple roots `P`,
`Q`) exactly when its Weyl element lies in the double coset `W_Q w_m W_P`. -/
theorem exists_rationalImage_mul_iff_mem_doubleCoset
    (hcs : IsRelativeWeylCoxeterRealization fam.i fam.ν cs)
    (hI : rootSet fam.i fam.ν P = I.val) (hJ : rootSet fam.i fam.ν Q = J.val)
    (n m : normalizerPoints fam.i) :
    (∃ x ∈ rationalImage F (fam.p J), ∃ t ∈ rationalImage F (fam.p I),
      innerAdelicPoint F G n.val = x * innerAdelicPoint F G m.val * t) ↔
    (QuotientGroup.mk n : relativeWeylGroup fam.i) ∈
      doubleCoset cs Q P (QuotientGroup.mk m : relativeWeylGroup fam.i) := by
  classical
  obtain ⟨e, he⟩ := (standardParabolicPointsStatement_proof F G fam.connectedReductive
    fam.T fam.i fam.maximalSplit fam.ν fam.generic).2.2.2
    (rootSet fam.i fam.ν Q) (rootSet fam.i fam.ν P)
    (rootSet_subset fam.i fam.ν Q) (rootSet_subset fam.i fam.ν P)
  let WP := standardRelativeWeylGroup fam.i fam.ν (rootSet fam.i fam.ν P)
  let WQ := standardRelativeWeylGroup fam.i fam.ν (rootSet fam.i fam.ν Q)
  let PP := standardParabolicPoints fam.i fam.ν (rootSet fam.i fam.ν P)
  let PQ := standardParabolicPoints fam.i fam.ν (rootSet fam.i fam.ν Q)
  have hclass (w v : relativeWeylGroup fam.i) :
      DoubleCoset.mk WQ WP w = DoubleCoset.mk WQ WP v ↔ v ∈ doubleCoset cs Q P w := by
    rw [DoubleCoset.eq]
    change (∃ a ∈ WQ, ∃ b ∈ WP, v = a * w * b) ↔ _
    rw [show WQ = standardSubgroup cs Q from (hcs.2.2.2.2 Q).symm,
      show WP = standardSubgroup cs P from (hcs.2.2.2.2 P).symm]
    rfl
  have hI' : rationalImage F (fam.p I) = PP.map (principalPoint F G) := by
    rw [rationalImage_eq_map_range, (fam.isCompatible I).parabolic_eq, ← hI]
  have hJ' : rationalImage F (fam.p J) = PQ.map (principalPoint F G) := by
    rw [rationalImage_eq_map_range, (fam.isCompatible J).parabolic_eq, ← hJ]
  have hinj : Function.Injective (principalPoint F G) :=
    (rational_injective F G).comp (rationalCoeffEquiv F G).injective
  rw [← hclass, ← e.injective.eq_iff, he m, he n, DoubleCoset.eq, hI', hJ',
    ← principalPoint_eq_innerAdelicPoint, ← principalPoint_eq_innerAdelicPoint]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨t, ht, rfl⟩, hz⟩
    exact ⟨x, hx, t, ht, hinj (by simpa only [map_mul] using hz)⟩
  · rintro ⟨x, hx, t, ht, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨t, ht, rfl⟩, by rw [h, map_mul, map_mul]⟩

end Geometry

section Cell

variable {fam}
variable {I J : StandardIndex F G fam.i fam.ν} [IsClosedImmersion (fam.p I).hom.hom.left]
  (b : StandardBruhatConstantTermData fam I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKI : IsIwasawaCompact (fam.p I) K)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)

local notation "A" => AdelicGroupPoints F G
local notation "rad(" L ")" => SubgroupFunctor.range (fam.iU L ≫ fam.p L)

/-- The twist `φ_λ` of a function left invariant under `U_P(𝔸) M_P(F)` is left invariant under
the rational points `P(F)`. -/
theorem parameterTwist_rationalImage_mul {φ : A → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    ∀ z ∈ rationalImage F (fam.p I), ∀ x,
      hKI.parameterTwist φ lam (z * x) = hKI.parameterTwist φ lam x := by
  rintro _ ⟨y, rfl⟩ x
  have hz : map F (fam.P I) G (fam.p I) (rational F (fam.P I) y) ∈
      parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I) :=
    rationalImage_le_parabolicQuotientSubgroup (fam.p I) (fam.iU I) (fam.l I)
      (fam.isCompatible I).levi (fam.isUnipotentRadical I) ⟨y, rfl⟩
  change φ (map F (fam.P I) G (fam.p I) (rational F (fam.P I) y) * x) *
      hKI.heightPower lam (map F (fam.P I) G (fam.p I) (rational F (fam.P I) y) * x) =
    φ x * hKI.heightPower lam x
  rw [hφ _ hz x, hKI.heightPower_rational_mul]

set_option maxHeartbeats 1400000 in
/-- **The constant term of a partial Eisenstein series over standard Bruhat cells.** Let
`φ` be continuous and left invariant under `U_P(𝔸) M_P(F)`, and assume the terms of the
Eisenstein series `E(φ, λ)` are bounded on every compact set by a summable sequence. Let
`D ⊆ G(𝔸)` contain a point `x w y` (`x ∈ Q(F)`, `y ∈ P(F)`, `w` the chosen rational lift of a
minimal Weyl element) exactly when `w ∈ S`. Then the constant term along `Q` of the partial
series `∑_{γ ∈ P(F) \ G(F), γ⁻¹ ∈ D} φ_λ(γ g)` is `∑_{w ∈ S} b.summand w φ λ`. -/
theorem StandardBruhatConstantTermData.constantTerm_cellSeries
    {φ : A → ℂ} (hφc : Continuous φ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ)
    (lam : ComplexCharacterParameter F (fam.P I))
    (hconv : ∀ C : Set A, IsCompact C →
      ∃ β : ParabolicRationalCosets F (fam.p I) → ℝ, Summable β ∧
        ∀ c, ∀ g ∈ C, ‖hKI.eisensteinTerm φ lam g c‖ ≤ β c)
    (D : Set A) (S : Finset b.Index)
    (hD : ∀ w, ∀ x ∈ rationalImage F (fam.p J), ∀ y ∈ rationalImage F (fam.p I),
      (x * innerAdelicPoint F G (b.lift w).val * y ∈ D ↔ w ∈ S)) :
    fam.constantTerm J (cellSeries (fam.p I) D (hKI.parameterTwist φ lam)) =
      ∑ w ∈ S, b.summand hKmin w φ lam := by
  classical
  -- the twisted function `Φ = φ_λ` and its invariances
  set Φ := hKI.parameterTwist φ lam with hΦdef
  have hΦc : Continuous Φ := hKI.continuous_parameterTwist hφc lam
  have hΦP : ∀ z ∈ rationalImage F (fam.p I), ∀ x, Φ (z * x) = Φ x :=
    parameterTwist_rationalImage_mul hKI hφ lam
  have hΦU : ∀ u ∈ parabolicUnipotentImage F (fam.p I) (fam.iU I), ∀ x, Φ (u * x) = Φ x := by
    rintro _ ⟨y, rfl⟩ x
    have hu : map F (fam.U I) G (fam.iU I ≫ fam.p I) y ∈
        parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I) :=
      Subgroup.mem_sup_left ⟨y, rfl⟩
    change φ (map F (fam.U I) G (fam.iU I ≫ fam.p I) y * x) *
        hKI.heightPower lam (map F (fam.U I) G (fam.iU I ≫ fam.p I) y * x) =
      φ x * hKI.heightPower lam x
    rw [hφ _ hu x, hKI.heightPower_unipotent_mul (fam.isUnipotentRadical I).1.isUnipotent]
  -- compactness of `U_Q(F) \ U_Q(𝔸)` and normality of `U_Q` in `Q`
  have hN : (SubgroupFunctor.range (fam.iU J)).IsNormal := (fam.isUnipotentRadical J).1.isNormal
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G rad(J)) :=
    fam.compactSpace_radicalRationalQuotient J
  funext g
  -- the bound on the series of absolute values over `U_Q(𝔸) g`
  obtain ⟨CV, hCV, hCVrep⟩ := exists_isCompact_mul_mem
    (AdelicSubgroupPoints.rationalSubgroup F G rad(J))
  obtain ⟨β, hβsum, hβ⟩ := hconv ((fun v : AdelicSubgroupPoints.adelicPoints F G rad(J) =>
      (v : A) * g) '' CV) (hCV.image (continuous_subtype_val.mul continuous_const))
  obtain ⟨-, -, v₁, hv₁, -⟩ := hCVrep 1
  have hβnn : ∀ c, 0 ≤ β c := fun c => (norm_nonneg _).trans (hβ c _ ⟨v₁, hv₁, rfl⟩)
  have hΦPm : ∀ z ∈ (rationalSubgroup F (fam.P I)).map (map F (fam.P I) G (fam.p I)).toMonoidHom,
      ∀ x, ‖Φ (z * x)‖ₑ = ‖Φ x‖ₑ := by
    rw [← rationalImage_eq_map]
    intro z hz x
    rw [hΦP z hz x]
  set B₀ : ℝ≥0∞ := ENNReal.ofReal (∑' c, β c) with hB₀def
  have hS : ∀ v : AdelicSubgroupPoints.adelicPoints F G rad(J),
      ∑' c : ParabolicRationalCosets F (fam.p I),
        ‖Φ (((c.out : rationalSubgroup F G) : A) * ((v : A) * g))‖ₑ ≤ B₀ := by
    intro v
    obtain ⟨δ, hδ, v₀, hv₀, rfl⟩ := hCVrep v
    have hδG : ((δ : AdelicSubgroupPoints.adelicPoints F G rad(J)) : A) ∈
        rationalSubgroup F G :=
      rationalImage_le_rationalSubgroup _ ((mem_rationalSubgroup_range_iff _ _).mp hδ)
    have h := tsum_out_mul_left (Gr := rationalSubgroup F G)
      (P := (rationalSubgroup F (fam.P I)).map (map F (fam.P I) G (fam.p I)).toMonoidHom)
      (g := fun z => ‖Φ z‖ₑ) hΦPm hδG ((v₀ : A) * g)
    rw [show (((δ * v₀ : AdelicSubgroupPoints.adelicPoints F G rad(J))) : A) * g =
        ((δ : AdelicSubgroupPoints.adelicPoints F G rad(J)) : A) * ((v₀ : A) * g) by
      simp [mul_assoc]]
    refine (le_of_eq h).trans ?_
    rw [hB₀def, ENNReal.ofReal_tsum_of_nonneg hβnn hβsum]
    refine ENNReal.tsum_le_tsum fun c => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hβ c _ ⟨v₀, hv₀, rfl⟩)
  -- the parabolics of the Bruhat pieces
  have hP (w : b.Index) : IsParabolicSubgroup ((b.piece w).source.inclusion ≫ fam.p I) := by
    rw [(b.piece w).source.inclusion_comp]
    exact (fam.isCompatible (b.sourceIndex w)).parabolic
  have hQ (w : b.Index) : IsParabolicSubgroup ((b.piece w).target.inclusion ≫ fam.p J) := by
    rw [(b.piece w).target.inclusion_comp]
    exact (fam.isCompatible (b.targetIndex w)).parabolic
  -- the constant-term computation over the cells in `S`
  have hcore := constantTerm_cellSeries_eq_of_measurable (q := fam.p J) (iV := fam.iU J)
    (p := fam.p I) b.isDoubleCosetRepresentatives
    (fun w => rationalImage F ((b.piece w).target.inclusion ≫ fam.p J))
    (fun w => (b.piece w).geometry.rationalImage_right) hN hΦc.measurable hΦP g
    B₀ ENNReal.ofReal_ne_top hS D S hD
    (fun w y => ∫ x, subgroupConstantTerm F
        (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion ≫ fam.p I) Φ
        ((innerAdelicPoint F G (b.lift w).val)⁻¹ *
          ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range
            (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J))) : A) * y)
      ∂intertwiningMeasure F ((b.piece w).source.inclusion ≫ fam.p I) (fam.iU (b.sourceIndex w))
        (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J)
        (innerAdelicPoint F G (b.lift w).val))
    (fun w y => Integrable (fun x => subgroupConstantTerm F
        (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion ≫ fam.p I) Φ
        ((innerAdelicPoint F G (b.lift w).val)⁻¹ *
          ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range
            (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J))) : A) * y))
      (intertwiningMeasure F ((b.piece w).source.inclusion ≫ fam.p I) (fam.iU (b.sourceIndex w))
        (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J)
        (innerAdelicPoint F G (b.lift w).val)))
    (fun w y hfin => geometricLemmaUnfolding F G (fam.P I) (fam.U I) (fam.P J) (fam.U J)
      (fam.P (b.sourceIndex w)) (fam.U (b.sourceIndex w)) (fam.P (b.targetIndex w))
      (fam.U (b.targetIndex w)) (fam.p I) (fam.iU I) (fam.p J) (fam.iU J) (b.lift w).val
      (b.piece w).source.inclusion (fam.iU (b.sourceIndex w)) (b.piece w).target.inclusion
      (fam.iU (b.targetIndex w)) fam.connectedReductive (fam.isCompatible I).parabolic
      (fam.isUnipotentRadical I) (fam.isCompatible J).parabolic (fam.isUnipotentRadical J)
      (hP w) (fam.isUnipotentRadical (b.sourceIndex w)) (hQ w)
      (fam.isUnipotentRadical (b.targetIndex w)) (b.piece w).geometry Φ hΦc.measurable hΦU hΦP
      y hfin)
  -- twist matching: the intertwining value is the integral of the identification
  have hII : ∀ (w : b.Index) (y : A), b.intertwiningValue hKmin w φ lam y =
      ∫ x, subgroupConstantTerm F
        (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion ≫ fam.p I) Φ
        ((innerAdelicPoint F G (b.lift w).val)⁻¹ *
          ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range
            (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J))) : A) * y)
      ∂intertwiningMeasure F ((b.piece w).source.inclusion ≫ fam.p I) (fam.iU (b.sourceIndex w))
        (fam.iU (b.targetIndex w) ≫ (b.piece w).target.inclusion ≫ fam.p J)
        (innerAdelicPoint F G (b.lift w).val) := by
    intro w y
    have hm : ∀ u ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range
        (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion ≫ fam.p I)), ∀ z,
        hKI.heightPower lam (u * z) = hKI.heightPower lam z := by
      intro u hu z
      obtain ⟨y', hy'⟩ : ∃ y' : AdelicGroupPoints F (fam.U (b.sourceIndex w)),
          map F (fam.U (b.sourceIndex w)) G
            (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion ≫ fam.p I) y' = u := hu
      subst hy'
      have := hKI.heightPower_unipotent_mul
        (fam.isUnipotentRadical (b.sourceIndex w)).1.isUnipotent
        (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion) lam y' z
      rwa [Category.assoc] at this
    unfold StandardBruhatConstantTermData.intertwiningValue IsIwasawaCompact.intertwiningIntegral
    congr 1
    funext x
    simp only [IsIwasawaCompact.intertwiningIntegrand, IsIwasawaCompact.parameterTwist]
    rw [hKI.heightPower_restrict (b.piece w).source.inclusion (b.sourceIwasawa hKmin w) lam,
      hΦdef, show hKI.parameterTwist φ lam = fun x => φ x * hKI.heightPower lam x from rfl,
      subgroupConstantTerm_mul_invariant
        (fam.iU (b.sourceIndex w) ≫ (b.piece w).source.inclusion ≫ fam.p I) φ _ hm]
  obtain ⟨-, -, h3⟩ := hcore
  change subgroupConstantTerm F (fam.iU J ≫ fam.p J) (cellSeries (fam.p I) D Φ) g = _
  rw [h3, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold StandardBruhatConstantTermData.summand
  exact tsum_congr fun c => (hII w _).symm

end Cell

end Langlands.Global.StandardParabolicFamily
