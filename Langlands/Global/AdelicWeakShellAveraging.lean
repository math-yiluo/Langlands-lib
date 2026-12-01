import Langlands.Global.AdelicNestedNormalizedPairing
import Langlands.Global.AdelicNestedCorootIwasawaMeasure
import Langlands.Global.AdelicRelativeCorootHaar
import Langlands.Global.AdelicWeakPairingConeIdentification

/-! # Averaging lower pairing expansions over the compact subgroup

Let `I ≤ J` be standard indices, `M = M_J` and `L` the intrinsic standard index of `P_I ∩ M` in
the intrinsic standard family of `M`. Suppose that the normalized slices of two functions `A` and
`g` along `M` at the split point with coordinates `y` and at `k ∈ K` are, on the norm-one points
of `M`, the combinations `∑_j α j y k · B j` and `∑_l β l y k · h l` of fixed functions on
`M(𝔸)`. If the ordinary normalized pairings of `A` and `g` along `P_I` are described by an
expansion `dataI`, and the ordinary normalized pairings of `B j` and `h l` along the intrinsic
parabolic by expansions `Ei (j, l)`, then the `K`-averages of the coefficients
`α j y k · conj (β l y k)`, weighted by `Ei (j, l)` at `c'`, give the ambient expansion at the
nested coordinates of `(y, c')`, times the Haar scalar of the intrinsic Levi isomorphism. This is
the computation behind "integrating over `K`" in the proof of Lemma 7.2 of P. Delorme, *On the
spectral theorem of Langlands*, Adv. Math. 426 (2023), journal p. 29. There the pairings are the
extended pairings of journal p. 15, which retain only the square-integrable part of the first
argument, so the statement applies with `A` and the `B j` equal to those square-integrable parts;
the finite decompositions come from `K`-finiteness (compact variable) and the exponential
polynomial expansion (3.2) (split coordinates). Here the decompositions and expansions are
hypotheses.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicGroupPoints.ParabolicIwasawaMeasure

section SplitPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- The parabolic logarithm of the relative split point with coroot coordinates `c` is
`∑_α c_α α̌_Q`. -/
theorem characterLog_relativeParabolicSplitPoint (Q : StandardIndex F G fam.i fam.ν)
    (c : fam.relativeSimpleRoots Q → ℝ) :
    characterLog F (fam.P Q)
        (fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm c)) =
      ∑ α, c α • fam.relativeCoroot Q α := by
  have h := ((fam.relativeCorootHaar Q).choose_spec.1
    ((fam.relativeSplitCoordinatesEquiv Q).symm c)).2
  have hc : ((fam.relativeCorootHaar Q).choose
      ((fam.relativeSplitCoordinatesEquiv Q).symm c)).toAdd = c :=
    (fam.relativeSplitCoordinatesEquiv Q).apply_symm_apply c
  rw [hc] at h
  exact h

/-- At the relative split point with coroot coordinates `c`, a normalized pairing expansion
gives the integrability of the pairing integrand of the sum of the first arguments and the value
of the pairing of that sum. -/
theorem IsNormalizedPairingExpansion.sum_splitPoint {K : Subgroup (AdelicGroupPoints F G)}
    {hKc : IsCompact (K : Set (AdelicGroupPoints F G))} {Q : StandardIndex F G fam.i fam.ν}
    {κ : Type*} {s : Finset κ} {u : κ → AdelicGroupPoints F G → ℂ}
    {g : AdelicGroupPoints F G → ℂ} {e : fam.UnitaryPairingExpansion Q}
    (h : fam.IsNormalizedPairingExpansion K hKc Q s u g e) (c : fam.relativeSimpleRoots Q → ℝ) :
    Integrable (fam.squareIntegrablePairingIntegrand K Q
        (fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm c))
        (∑ i ∈ s, u i) g) (fam.squareIntegrablePairingMeasure K hKc Q) ∧
      fam.normalizedPairing K hKc Q
        (fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm c))
        (∑ i ∈ s, u i) g = e.eval c := by
  set x := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm c)
  obtain ⟨hint, heq⟩ := h x (fam.relativeParabolicSplitPoint_mem Q _) c
    (fam.characterLog_relativeParabolicSplitPoint Q c)
  have hfun : fam.squareIntegrablePairingIntegrand K Q x (∑ i ∈ s, u i) g =
      fun z => ∑ i ∈ s, fam.squareIntegrablePairingIntegrand K Q x (u i) g z := by
    funext z
    simp only [squareIntegrablePairingIntegrand, Finset.sum_apply, Finset.sum_mul]
  refine ⟨hfun ▸ integrable_finsetSum s hint, ?_⟩
  rw [fam.normalizedPairing_finsetSum hKc x s u g hint, heq]

end SplitPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)

private local instance weakShellAveragingAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance weakShellAveragingAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance weakShellAveragingFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "M" => fam.M J
local notation "low" => fam.intrinsicStandardFamily J
local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "dk" => compactHaarProbability F G K hK.isCompact
set_option quotPrecheck false in
local notation "KM" => K.comap (map F M G (fam.l J ≫ fam.p J)).toMonoidHom
local notation "Lₗ(" I ", " h ")" => fam.intrinsicStandardIndex J I h
set_option quotPrecheck false in
local notation "splitPoint[" f "," Q "," x "]" =>
  (f).relativeParabolicSplitPoint Q (((f).relativeSplitCoordinatesEquiv Q).symm x)

/-- Two positive multiples of one measure carried by the same map to a measure with a set of
finite positive mass have equal scalars. -/
private theorem weakShellAveraging_smul_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} {μ₀ : Measure α} {ν : Measure β} {a b : ℝ≥0}
    (ha : MeasurePreserving f μ₀ ((a : ℝ≥0∞) • ν)) (hb : MeasurePreserving f μ₀ ((b : ℝ≥0∞) • ν))
    {s : Set β} (hs0 : ν s ≠ 0) (hstop : ν s ≠ ⊤) : a = b := by
  have h := ha.map_eq.symm.trans hb.map_eq
  have hs := congrArg (fun (ρ : Measure β) => ρ s) h
  simp only [Measure.smul_apply, smul_eq_mul] at hs
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hs0 hstop).mp hs)

/-- The relative split point of the intrinsic family composed with a norm-one point of the inner
Levi and a point of the inherited compact is a norm-one point of the outer Levi. -/
private theorem weakShellAveraging_mem_normOne (hKM : IsIwasawaCompact ((low).p (low).bot) KM)
    {I : Idx} (hI : I ≤ J) (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ)
    (m : normOneSubgroup F ((low).M (Lₗ(I, hI)))) (k' : KM) :
    map F ((low).P (Lₗ(I, hI))) M ((low).p (Lₗ(I, hI))) splitPoint[low, Lₗ(I, hI), c'] *
        map F ((low).M (Lₗ(I, hI))) M ((low).l (Lₗ(I, hI)) ≫ (low).p (Lₗ(I, hI))) m.val *
        (k' : AdelicGroupPoints F M) ∈ normOneSubgroup F M := by
  rw [(low).map_relativeParabolicSplitPoint]
  have ht : (low).relativeSplitAdelicPoint (Lₗ(I, hI)) c' ∈ normOneSubgroup F M :=
    (((low).relativeSplitCoordinatesEquiv (Lₗ(I, hI))).symm c').property
  exact (normOneSubgroup F M).mul_mem ((normOneSubgroup F M).mul_mem ht
    (mapNormOne F ((low).M (Lₗ(I, hI))) M ((low).l (Lₗ(I, hI)) ≫ (low).p (Lₗ(I, hI))) m).property)
    (compactSubgroup_le_normOneSubgroup F M KM hKM.isCompact k'.property)

/-- **Averaging lower pairing expansions over `K`.** Let `I ≤ J`, let `sc` be the Haar scalar of
the intrinsic Levi isomorphism from the inner Levi of the intrinsic family of `M_J` to `M_I`
(on norm-one points), and let `A`, `g` be functions on `G(𝔸)` invariant under left translation
by the rational points of `M_I`. Suppose that

* `dataI` describes the normalized pairings `(A, g)^X_{P_I}` at the relative split points of
  `P_I` (with integrable pairing integrands);
* `Ei (j, l)` describes the normalized pairings of `B j` and `h l` along the intrinsic parabolic
  `P^M_L` at its relative split points (with integrable pairing integrands);
* at every relative split point of `P_J` with coordinates `y`, every `k ∈ K` and every norm-one
  point `m` of `M`, the normalized slices of `A` and `g` are `∑_j α j y k · B j m` and
  `∑_l β l y k · h l m`;
* the coefficient products `k ↦ α j y k · conj (β l y k)` are integrable on `K`.

Then for every `y` and every coordinate vector `c'` of `L`, the sum over the pairs `(j, l)` of
the `K`-integral of `α j y k · conj (β l y k)` times `Ei (j, l)` at `c'` equals `sc` times
`dataI` at the nested coordinates of `(y, c')`. -/
def WeakShellAveragingStatement (hKM : IsIwasawaCompact ((low).p (low).bot) KM) : Prop :=
  ∀ (I : Idx) (hI : I ≤ J) (sc : ℝ≥0),
    MeasurePreserving (normOnePointsIso (fam.intrinsicNestedLeviIso J I hI))
      (Measure.haar : Measure (normOneSubgroup F ((low).M (Lₗ(I, hI)))))
      ((sc : ℝ≥0∞) • (Measure.haar : Measure (normOneSubgroup F (fam.M I)))) →
  ∀ (A g : AdelicGroupPoints F G → ℂ),
    (∀ (r : RationalGroupPoints F (fam.M I)) (z : AdelicGroupPoints F G),
      A (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * z) = A z) →
    (∀ (r : RationalGroupPoints F (fam.M I)) (z : AdelicGroupPoints F G),
      g (map F (fam.M I) G (fam.l I ≫ fam.p I) (rational F (fam.M I) r) * z) = g z) →
  ∀ (dataI : fam.UnitaryPairingExpansion I),
    (∀ c : fam.relativeSimpleRoots I → ℝ,
      Integrable (fam.squareIntegrablePairingIntegrand K I splitPoint[fam, I, c] A g)
          (fam.squareIntegrablePairingMeasure K hK.isCompact I) ∧
        fam.normalizedPairing K hK.isCompact I splitPoint[fam, I, c] A g = dataI.eval c) →
  ∀ {Iu Iv : Type} [Fintype Iu] [Fintype Iv] (B : Iu → AdelicGroupPoints F M → ℂ)
    (h : Iv → AdelicGroupPoints F M → ℂ)
    (Ei : Iu × Iv → (low).UnitaryPairingExpansion (Lₗ(I, hI))),
    (∀ (p : Iu × Iv) (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
      Integrable ((low).squareIntegrablePairingIntegrand KM (Lₗ(I, hI))
          splitPoint[low, Lₗ(I, hI), c'] (B p.1) (h p.2))
          ((low).squareIntegrablePairingMeasure KM hKM.isCompact (Lₗ(I, hI))) ∧
        (low).normalizedPairing KM hKM.isCompact (Lₗ(I, hI)) splitPoint[low, Lₗ(I, hI), c']
          (B p.1) (h p.2) = (Ei p).eval c') →
  ∀ (α : Iu → X → K → ℂ) (β : Iv → X → K → ℂ),
    (∀ (y : X) (p : Iu × Iv), Integrable (fun k => α p.1 y k * starRingEnd ℂ (β p.2 y k)) dk) →
    (∀ (y : X) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice y k A m = ∑ j, α j y k * B j m) →
    (∀ (y : X) (k : K) (m : normOneSubgroup F M),
      fam.normalizedRelativeLeviSlice y k g m = ∑ l, β l y k * h l m) →
  ∀ (y : X) (c' : (low).relativeSimpleRoots (Lₗ(I, hI)) → ℝ),
    ∑ p : Iu × Iv, (∫ k, α p.1 y k * starRingEnd ℂ (β p.2 y k) ∂dk) * (Ei p).eval c' =
      ((sc : ℝ) : ℂ) * dataI.eval (fam.nestedRelativeSplitAdd hI (y, c'))

/-- The Haar scalar `sc` agrees with the common scalar of `intrinsicNestedLeviIsoHaar`, so the
nested normalized pairing identity applies with `sc`. At every `k ∈ K` the lower pairing
integrand of the two slices is, on the norm-one points where it is evaluated, the combination of
the integrands of the pairs `(B j, h l)` with coefficients `α j y k · conj (β l y k)`; hence the
lower normalized pairing of the slices is `∑_{(j, l)} α j y k · conj (β l y k) · (Ei (j, l)).eval c'`.
Integrating over `K` gives the left side, and `nestedNormalizedPairing` identifies the
`K`-integral of the lower pairings with `sc` times the ambient pairing at the nested
coordinates, which is `dataI` there. -/
theorem weakShellAveraging (hKM : IsIwasawaCompact ((low).p (low).bot) KM) :
    fam.WeakShellAveragingStatement J hK hKM := by
  intro I hI sc hsc A g hA hg dataI hdataI Iu Iv _ _ B h Ei hEi α β hαβ hAfac hgfac y c'
  obtain ⟨s, -, hsu, hsq⟩ := fam.intrinsicNestedLeviIsoHaar hI
  have hs : s = sc := by
    obtain ⟨S, hSc, hS1⟩ := exists_compact_mem_nhds (1 : normOneSubgroup F (fam.M I))
    exact weakShellAveraging_smul_eq hsu hsc (Measure.measure_pos_of_mem_nhds _ hS1).ne'
      hSc.measure_lt_top.ne
  subst hs
  have hN := fam.nestedNormalizedPairing hI hK hKM s hsq A g hA hg y c'
    (hdataI (fam.nestedRelativeSplitAdd hI (y, c'))).1
  have hAfac' : ∀ (k : K) (z : AdelicGroupPoints F M), z ∈ normOneSubgroup F M →
      fam.normalizedRelativeLeviSlice y k A z = ∑ j, α j y k * B j z :=
    fun k z hz => hAfac y k ⟨z, hz⟩
  have hgfac' : ∀ (k : K) (z : AdelicGroupPoints F M), z ∈ normOneSubgroup F M →
      fam.normalizedRelativeLeviSlice y k g z = ∑ l, β l y k * h l z :=
    fun k z hz => hgfac y k ⟨z, hz⟩
  have hpt : ∀ (k : K) (z : KM × NormOneRationalQuotient F ((low).M (Lₗ(I, hI)))),
      (low).squareIntegrablePairingIntegrand KM (Lₗ(I, hI)) splitPoint[low, Lₗ(I, hI), c']
          (fam.normalizedRelativeLeviSlice y k A) (fam.normalizedRelativeLeviSlice y k g) z =
        ∑ p : Iu × Iv, (α p.1 y k * starRingEnd ℂ (β p.2 y k)) *
          (low).squareIntegrablePairingIntegrand KM (Lₗ(I, hI)) splitPoint[low, Lₗ(I, hI), c']
            (B p.1) (h p.2) z := by
    intro k z
    have hm := fam.weakShellAveraging_mem_normOne J hKM hI c'
      (Quotient.out z.2 : normOneSubgroup F ((low).M (Lₗ(I, hI)))) z.1
    simp only [squareIntegrablePairingIntegrand]
    rw [hAfac' k _ hm, hgfac' k _ hm, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    ring
  have hk : ∀ k : K, (low).normalizedPairing KM hKM.isCompact (Lₗ(I, hI))
        splitPoint[low, Lₗ(I, hI), c']
        (fam.normalizedRelativeLeviSlice y k A) (fam.normalizedRelativeLeviSlice y k g) =
      ∑ p : Iu × Iv, (α p.1 y k * starRingEnd ℂ (β p.2 y k)) * (Ei p).eval c' := by
    intro k
    unfold normalizedPairing
    simp only [hpt k]
    rw [integral_finsetSum _ (fun p _ => ((hEi p c').1).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, ← (hEi p c').2]
    unfold normalizedPairing
    ring
  rw [← (hdataI (fam.nestedRelativeSplitAdd hI (y, c'))).2, ← hN]
  simp only [hk]
  rw [integral_finsetSum _ (fun p _ => (hαβ y p).mul_const _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_mul_const]

end Langlands.Global.StandardParabolicFamily
