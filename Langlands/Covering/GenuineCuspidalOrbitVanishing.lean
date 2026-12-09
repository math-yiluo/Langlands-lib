import Batteries.Tactic.OpenPrivate
import Langlands.Covering.GenuineBorelAverageComparison
import Langlands.Analysis.FundamentalDomainUnfolding
import Langlands.Group.GL.BorelParabolicOrbits
import Langlands.Covering.UnitriangularPatternDomain
import Langlands.Covering.GenuineBorelLiftConjugation
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Global.AdelicConstantTermAverage
import Langlands.Representation.Aubert.CutTransitionMaps

/-! # Vanishing of the Bruhat orbit terms of a cuspidal pairing on a cover

Let `E` be a cover of `GL_r(𝔸_K)` with the lifts of the rational points and of the unipotent
radicals, `P` a standard block parabolic subgroup, `w` a permutation increasing on the blocks of
`P`, and `a + b = r` a block shape. For a function `Φ` on `E` left invariant under the lifted
rational Borel subgroup and the lifted adelic upper unitriangular group, and a function `χ` left
invariant under the lifted rational points of `P` and under the lifts of the `(a, b)` radical
lying in the unipotent radical of `P`, the integral of `g ↦ Φ(σ(w) g) χ(g)` over a fundamental
domain of the lifted stabilizer `σ(P(K) ∩ w⁻¹ B(K) w)` vanishes as soon as the average of `χ` along
the lifted `(a, b)` radical vanishes (`setIntegral_orbitTerm_eq_zero`).

The proof averages over the fibres of the group `V` of the matrices with entries only at
the positions `(i, j)` with `i < a ≤ j` and `w i < w j`: `Φ(σ(w) ·)` is left invariant under the
lift of `V`, and the average of `χ` over `V(K) \ V(𝔸_K)` is the average along the lifted `(a, b)`
radical (`setIntegral_cutPattern_eq_blockUnipotentAverage`), since the remaining entries of the
radical lie in the unipotent radical of `P`.

See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Function Langlands.GeneralLinear Langlands.Global NumberField Multiplicative
open Langlands.GeneralLinear.BorelParabolicOrbits Langlands.Geometric BlockShape

universe u v

section Entries

variable {r a b : ℕ} {R : Type u} [CommRing R]

export private blockUpper from Langlands.Covering.GenuineBorelAverageComparison

section

open private blockUpper_entry from Langlands.Covering.GenuineBorelAverageComparison

private alias blockUpperEntryFormula := blockUpper_entry

/-- The strictly upper entries of a block matrix. -/
theorem blockUpper_entry (h : a + b = r) (C : Matrix (Fin a) (Fin b) R)
    (ij : UpperEntryPair r) : unitriangularEntryEquiv (blockUpper h C) ij =
      if hc : ij.val.1.val < a ∧ a ≤ ij.val.2.val then
        C ⟨ij.val.1.val, hc.1⟩ ⟨ij.val.2.val - a, by
          have hj : ij.val.2.val < r := ij.val.2.isLt
          have := hc.2
          omega⟩ else 0 :=
  blockUpperEntryFormula h C ij

end

variable (R) in
/-- The upper unitriangular group lies in the upper triangular group. -/
theorem upperUnipotent_le_borel : upperUnipotent r R ≤ (singletons r).parabolic R :=
  fun g hg => by rw [singletons_mem_parabolic_iff]; exact hg.1

variable (h : a + b = r) (w : Equiv.Perm (Fin r))

/-- The positions of the `(a, b)` block lying in the cut pattern of `w`. -/
def IsCutBlockEntry (q : Fin a × Fin b) : Prop :=
  cutPattern a w (blockCut h (Sum.inl q.1)) (blockCut h (Sum.inr q.2))

instance : DecidablePred (IsCutBlockEntry h w) :=
  fun _ => inferInstanceAs (Decidable (cutPattern a w _ _))

/-- The position in the `(a, b)` block of an entry of the cut pattern. -/
def cutEntryBlock (ij : UnitriangularPatternEntry (cutPattern a w)) : Fin a × Fin b :=
  (⟨ij.val.val.1.val, ij.property.1⟩, ⟨ij.val.val.2.val - a, by
    have hj : ij.val.val.2.val < r := ij.val.val.2.isLt
    have := ij.property.2.1
    omega⟩)

theorem cutEntryBlock_injective : Injective (cutEntryBlock h w) := by
  intro x y hxy
  simp only [cutEntryBlock, Prod.mk.injEq, Fin.mk.injEq] at hxy
  have h₁ := x.property.2.1
  have h₂ := y.property.2.1
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Fin.ext hxy.1) (Fin.ext (by omega))

/-- The entries of a block matrix at the cut positions. -/
def cutBlockPart (M : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun i j => if IsCutBlockEntry h w (i, j) then M i j else 0

/-- The entries of a block matrix away from the cut positions. -/
def restBlockPart (M : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin b) R :=
  Matrix.of fun i j => if IsCutBlockEntry h w (i, j) then 0 else M i j

theorem restBlockPart_add_cutBlockPart (M : Matrix (Fin a) (Fin b) R) :
    restBlockPart h w M + cutBlockPart h w M = M := by
  ext i j
  simp only [restBlockPart, cutBlockPart, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The cut part of a block matrix is the element of the cut pattern group with the same
entries. -/
theorem blockUpper_cutBlockPart (M : Matrix (Fin a) (Fin b) R) :
    blockUpper h (cutBlockPart h w M) =
      ((unitriangularPatternEquiv (R := R) (cutPattern a w) (cutPattern_trans a w)).symm
        (fun ij => M (cutEntryBlock h w ij).1 (cutEntryBlock h w ij).2)).val := by
  apply unitriangularEntryEquiv.injective
  funext ij
  rw [blockUpper_entry, unitriangularPatternEquiv_symm_entry, unitriangularPatternExtension]
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hjr : j.val < r := j.isLt
  have hrw (hc : i.val < a ∧ a ≤ j.val) :
      IsCutBlockEntry h w (⟨i.val, hc.1⟩, ⟨j.val - a, by omega⟩) ↔ cutPattern a w i j := by
    have hi : blockCut h (Sum.inl ⟨i.val, hc.1⟩) = i := Fin.ext (by simp)
    have hj : blockCut h (Sum.inr ⟨j.val - a, by omega⟩) = j :=
      Fin.ext (by simp only [blockCut_inr_val]; omega)
    rw [IsCutBlockEntry, hi, hj]
  by_cases hc : cutPattern a w i j
  · have hc' : i.val < a ∧ a ≤ j.val := ⟨hc.1, hc.2.1⟩
    simp only [hc, hc', and_self, dite_true, cutBlockPart, Matrix.of_apply, (hrw hc').mpr hc,
      ↓reduceIte]
    rfl
  · simp only [hc, dite_false]
    split_ifs with hc'
    · simp only [cutBlockPart, Matrix.of_apply, (hrw hc').not.mpr hc, ↓reduceIte]
    · rfl

/-- For `w` increasing on the blocks of `P`, the part of a block matrix away from the cut
positions lies in the unipotent radical of `P`. -/
theorem blockUnipotent_restBlockPart_mem {P : BlockShape r} (hw : IsBlockIncreasing P w)
    (M : Matrix (Fin a) (Fin b) R) :
    blockUnipotent h (restBlockPart h w M) ∈ P.unipotentSubgroup R := by
  rw [Aubert.mem_unipotentSubgroup_iff_blockIndex]
  intro x y hxy
  obtain ⟨x, rfl⟩ := (blockCut h).surjective x
  obtain ⟨y, rfl⟩ := (blockCut h).surjective y
  rw [blockUnipotent_apply_blockCut]
  simp only [(blockCut h).injective.eq_iff]
  rcases x with i | i <;> rcases y with j | j
  · simp [Matrix.one_apply]
  · simp only [Matrix.fromBlocks_apply₁₂, restBlockPart, Matrix.of_apply, reduceCtorEq,
      ↓reduceIte]
    have hlt : blockCut h (Sum.inl i) < blockCut h (Sum.inr j) :=
      Fin.lt_def.mpr (by simp only [blockCut_inl_val, blockCut_inr_val]; omega)
    have heq : blockIndex P (blockCut h (Sum.inl i)) = blockIndex P (blockCut h (Sum.inr j)) :=
      le_antisymm (blockIndex_monotone P hlt.le) hxy
    have hcut : IsCutBlockEntry h w (i, j) := ⟨by simp, by simp, hw _ _ heq hlt⟩
    simp only [hcut, ↓reduceIte]
  · simp
  · simp [Matrix.one_apply]

end Entries

section Marginal

/-- Restricting a product of probability measures along an injection of the index sets. -/
theorem measurePreserving_comp_of_injective {I J X : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace X] (η : Measure X) [IsProbabilityMeasure η] {ι : J → I}
    (hι : Injective ι) :
    MeasurePreserving (fun Y : I → X => Y ∘ ι) (Measure.pi fun _ => η)
      (Measure.pi fun _ => η) := by
  classical
  let e : J ≃ {x : I // ∃ j, ι j = x} := Equiv.ofInjective ι hι
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : I => η) (fun x => ∃ j, ι j = x)
  have h2 := (measurePreserving_piCongrLeft (fun _ : J => η) e.symm).comp
    (measurePreserving_fst.comp h1)
  convert h2 using 1
  funext Y
  funext j
  obtain ⟨q, rfl⟩ := e.symm.surjective j
  simp only [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [show ι (e.symm q) = q.val from Equiv.apply_ofInjective_symm hι q]
  rfl

end Marginal

section Adelic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : MeasurableSpace (AdeleQuotient K) := borel _
private local instance : BorelSpace (AdeleQuotient K) := ⟨rfl⟩
private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) :=
  borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    MeasurableSpace (unitriangularPattern (R := Adeles K) P hP) := borel _
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) :
    BorelSpace (unitriangularPattern (R := Adeles K) P hP) := ⟨rfl⟩
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : SecondCountableTopology (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology
private local instance (P : Fin r → Fin r → Prop) (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j)
    [DecidableRel P] : LocallyCompactSpace (unitriangularPattern (R := Adeles K) P hP) :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).isOpenEmbedding.locallyCompactSpace

section InnerAverage

variable {E : Type v} [Group E] [TopologicalSpace E] [ContinuousMul E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  [CompactSpace (AdeleQuotient K)] (U : UnipotentLiftFamily p s)

/-- The average along a lifted block radical as an integral over the adelic entries in the
covolume-one domain. -/
theorem blockUnipotentAverage_eq_integral {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ)
    {a b : ℕ} (h : a + b = r) (ψ : E → ℂ) (hψ : Continuous ψ)
    (hrat : ∀ (C : Matrix (Fin a) (Fin b) K) (g : E),
      ψ (U.lift h (ofAdd (C.map (Langlands.Global.diagonal K))) * g) = ψ g) (g : E) :
    blockUnipotentAverage (U.lift h) ψ g =
      ∫ X : Fin a × Fin b → Adeles K, ψ (U.lift h (ofAdd (Matrix.of fun i j => X (i, j))) * g)
        ∂(Measure.pi fun _ => μ.restrict (adeleCovolumeDomain K)) := by
  have hrep (Y : Matrix (Fin a) (Fin b) (Adeles K)) :
      constantTermIntegrand (U.lift h) ψ g (matrixQuotientMap Y) = ψ (U.lift h (ofAdd Y) * g) := by
    obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
      (matrixQuotientMap_matrixLift (matrixQuotientMap Y)).symm
    unfold constantTermIntegrand
    rw [hC, ofAdd_add, map_mul, mul_assoc, hrat]
  have hcont : Continuous (constantTermIntegrand (U.lift h) ψ g) := by
    rw [← (isOpenQuotientMap_matrixQuotientMap (K := K) a b).continuous_comp_iff,
      show constantTermIntegrand (U.lift h) ψ g ∘ matrixQuotientMap = _ from funext hrep]
    exact hψ.comp (((U.continuous_lift h).comp continuous_ofAdd).mul continuous_const)
  have hm := measurePreserving_matrixQuotientMap_entries K hμ a b
  unfold blockUnipotentAverage
  rw [← hm.map_eq, integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  simp only [hrep]

/-- **The average over the cut pattern group.** For `w` increasing on the blocks of `P`, a lift
`l` of the adelic upper unitriangular group restricting to the lifted block radicals, and a
continuous function `χ` left invariant under the lifted rational `(a, b)` radical and under the
lifted elements of the `(a, b)` radical lying in the unipotent radical of `P`, the integral of
`v ↦ χ(l(v) g)` over the product domain of the cut pattern group is the average of `χ` along the
lifted `(a, b)` radical at `g`. -/
theorem setIntegral_cutPattern_eq_blockUnipotentAverage
    (l : upperUnipotent r (Adeles K) →* E) (hlc : Continuous l)
    (hblock : ∀ {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) (Adeles K)),
      l ⟨blockUnipotent h X, blockUnipotent_mem_upperUnipotent h X⟩ = U.lift h (ofAdd X))
    {μ : Measure (Adeles K)} (hμ : IsCovolumeOneAdeleHaar μ)
    {P : BlockShape r} {w : Equiv.Perm (Fin r)} (hw : IsBlockIncreasing P w)
    {a b : ℕ} (h : a + b = r) (χ : E → ℂ) (hχ : Continuous χ)
    (hrat : ∀ (C : Matrix (Fin a) (Fin b) K) (g : E),
      χ (U.lift h (ofAdd (C.map (Langlands.Global.diagonal K))) * g) = χ g)
    (hN : ∀ X, p (U.lift h X) ∈ P.unipotentSubgroup (Adeles K) → ∀ g, χ (U.lift h X * g) = χ g)
    (g : E) :
    ∫ v in patternAdeleDomain K (cutPattern a w) (cutPattern_trans a w), χ (l v.val * g)
        ∂(patternAdeleMeasure K (cutPattern a w) (cutPattern_trans a w) μ) =
      blockUnipotentAverage (U.lift h) χ g := by
  have := hμ.1
  let η := μ.restrict (adeleCovolumeDomain K)
  have : IsProbabilityMeasure η := ⟨by
    rw [Measure.restrict_apply_univ, measure_adeleCovolumeDomain K hμ]⟩
  let e := unitriangularPatternHomeomorph (R := Adeles K) (cutPattern a w) (cutPattern_trans a w)
  have hmp : MeasurePreserving e.symm (Measure.pi fun _ => η)
      ((patternAdeleMeasure K (cutPattern a w) (cutPattern_trans a w) μ).restrict
        (patternAdeleDomain K (cutPattern a w) (cutPattern_trans a w))) :=
    ⟨e.symm.measurable, map_patternAdeleDomain K _ _ μ⟩
  let F : (UnitriangularPatternEntry (cutPattern a w) → Adeles K) → ℂ :=
    fun X => χ (l (e.symm X).val * g)
  have hF : Continuous F :=
    hχ.comp ((hlc.comp (continuous_subtype_val.comp e.symm.continuous)).mul continuous_const)
  rw [← hmp.integral_comp e.symm.toMeasurableEquiv.measurableEmbedding
    (fun v => χ (l v.val * g)), blockUnipotentAverage_eq_integral U hμ h χ hχ hrat g]
  change ∫ X, F X ∂_ = _
  have hρ := measurePreserving_comp_of_injective η (cutEntryBlock_injective h w)
  have hpt (Y : Fin a × Fin b → Adeles K) :
      χ (U.lift h (ofAdd (Matrix.of fun i j => Y (i, j))) * g) = F (Y ∘ cutEntryBlock h w) := by
    set M : Matrix (Fin a) (Fin b) (Adeles K) := Matrix.of fun i j => Y (i, j)
    have hcut : (e.symm (Y ∘ cutEntryBlock h w)).val = blockUpper h (cutBlockPart h w M) :=
      (blockUpper_cutBlockPart h w M).symm
    have hrest : p (U.lift h (ofAdd (restBlockPart h w M))) ∈ P.unipotentSubgroup (Adeles K) := by
      rw [U.isUnipotentLift h]
      exact blockUnipotent_restBlockPart_mem h w hw _
    simp only [F, hcut]
    rw [show blockUpper h (cutBlockPart h w M) = ⟨blockUnipotent h (cutBlockPart h w M),
      blockUnipotent_mem_upperUnipotent h _⟩ from rfl, hblock h,
      ← hN _ hrest (U.lift h (ofAdd (cutBlockPart h w M)) * g), ← mul_assoc, ← map_mul, ← ofAdd_add,
      restBlockPart_add_cutBlockPart]
  calc ∫ X, F X ∂(Measure.pi fun _ => η)
      = ∫ X, F X ∂((Measure.pi fun _ => η).map fun Y => Y ∘ cutEntryBlock h w) := by
        rw [hρ.map_eq]
    _ = ∫ Y, F (Y ∘ cutEntryBlock h w) ∂(Measure.pi fun _ => η) :=
        integral_map hρ.measurable.aemeasurable hF.aestronglyMeasurable
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun Y => (hpt Y).symm)

end InnerAverage

section Orbit

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableMul₂ E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

variable (s) in
/-- The lift `σ(P(K) ∩ w⁻¹ B(K) w)` of the stabilizer in `P(K)` of the Borel coset of the
permutation matrix of `w`. -/
abbrev liftedStabilizer (P : BlockShape r) (w : Equiv.Perm (Fin r)) : Subgroup E :=
  (cosetStabilizer ((singletons r).parabolic K) (P.parabolic K) (permutation r K w)).map s

omit [NumberField K] [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableMul₂ E] in
/-- The orbit integrand `g ↦ Φ(σ(w) g) χ(g)` is left invariant under the lifted stabilizer
`σ(P(K) ∩ w⁻¹ B(K) w)` when `Φ` is left invariant under `σ(B(K))` and `χ` under `σ(P(K))`. -/
theorem orbitTerm_liftedStabilizer_mul {P : BlockShape r} {w : Equiv.Perm (Fin r)} (Φ χ : E → ℂ)
    (hΦB : ∀ γ ∈ (singletons r).parabolic K, ∀ e, Φ (s γ * e) = Φ e)
    (hχP : ∀ γ ∈ P.parabolic K, ∀ e, χ (s γ * e) = χ e) (q : liftedStabilizer s P w) (x : E) :
    Φ (s (permutation r K w) * ((q : E) * x)) * χ ((q : E) * x) =
      Φ (s (permutation r K w) * x) * χ x := by
  obtain ⟨t, ht, hte⟩ := Subgroup.mem_map.mp q.2
  obtain ⟨htP, htB⟩ := (mem_cosetStabilizer _ _).mp ht
  have hmove : s (permutation r K w) * (s t * x) =
      s (permutation r K w * t * (permutation r K w)⁻¹) * (s (permutation r K w) * x) := by
    simp only [map_mul, map_inv]
    group
  rw [← hte, hχP t htP x, hmove, hΦB _ htB]

/-- **Vanishing of a Bruhat orbit term.** Let `l` be a continuous lift of the adelic upper
unitriangular group through `p`, agreeing with `s` on the rational points and with the lifted
block radicals, `w` a permutation increasing on the blocks of `P`, and `D` a measurable strict
fundamental domain of the lifted stabilizer `σ(P(K) ∩ w⁻¹ B(K) w)`. Let `Φ` be continuous and left
invariant under `σ(B(K))` and the image of `l`, and `χ` continuous, left invariant under `σ(P(K))`
and under the lifted elements of the `(a, b)` radical lying in the unipotent radical of `P`, with
vanishing average along the lifted `(a, b)` radical. If `g ↦ Φ(σ(w) g) χ(g)` is integrable on `D`,
its integral over `D` is zero. -/
theorem setIntegral_orbitTerm_eq_zero [CompactSpace (AdeleQuotient K)]
    (U : UnipotentLiftFamily p s) {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : ∀ x, p (l x) = x.val) (hlc : Continuous l)
    (hlrat : ∀ x : upperUnipotent r K, l (rationalUpperUnipotent x) = s x.val)
    (hblock : ∀ {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) (Adeles K)),
      l ⟨blockUnipotent h X, blockUnipotent_mem_upperUnipotent h X⟩ = U.lift h (ofAdd X))
    {μA : Measure (Adeles K)} (hμA : IsCovolumeOneAdeleHaar μA)
    (μ : Measure E) [μ.IsMulLeftInvariant] [SFinite μ]
    {P : BlockShape r} {w : Equiv.Perm (Fin r)} (hw : IsBlockIncreasing P w)
    {D : Set E} (hDm : MeasurableSet D)
    (hD : ∀ x : E, ∃! q : liftedStabilizer s P w, (q : E) * x ∈ D)
    (Φ : E → ℂ) (hΦc : Continuous Φ)
    (hΦB : ∀ γ ∈ (singletons r).parabolic K, ∀ e, Φ (s γ * e) = Φ e)
    (hΦN : ∀ x e, Φ (l x * e) = Φ e)
    (χ : E → ℂ) (hχc : Continuous χ) (hχP : ∀ γ ∈ P.parabolic K, ∀ e, χ (s γ * e) = χ e)
    {a b : ℕ} (h : a + b = r)
    (hN : ∀ X, p (U.lift h X) ∈ P.unipotentSubgroup (Adeles K) → ∀ e, χ (U.lift h X * e) = χ e)
    (hcusp : blockUnipotentAverage (U.lift h) χ = 0)
    (hint : IntegrableOn (fun e => Φ (s (permutation r K w) * e) * χ e) D μ) :
    ∫ e in D, Φ (s (permutation r K w) * e) * χ e ∂μ = 0 := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : IsUnit (n : Adeles K) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hnK).map (algebraMap K (Adeles K))
  have := hμA.1
  have : Countable K := numberField_countable K
  have : Countable (RationalGL K r) := Function.Injective.countable
    (f := fun (g : RationalGL K r) (i j : Fin r) => (g : Matrix (Fin r) (Fin r) K) i j)
    fun g g' hgg => Units.ext (Matrix.ext fun i j => congrFun (congrFun hgg i) j)
  -- The cut pattern group, its rational subgroup, product domain and measure.
  let V := CutPattern (Adeles K) a w
  let Γ := rationalPatternSubgroup K (cutPattern a w) (cutPattern_trans a w)
  let C := patternAdeleDomain K (cutPattern a w) (cutPattern_trans a w)
  let ν := patternAdeleMeasure K (cutPattern a w) (cutPattern_trans a w) μA
  let ch := unitriangularPatternHomeomorph (R := Adeles K) (cutPattern a w) (cutPattern_trans a w)
  have : ν.IsMulLeftInvariant := patternAdeleMeasure_isMulLeftInvariant K _ _ μA
  have : ν.IsMulRightInvariant := patternAdeleMeasure_isMulRightInvariant K _ _ μA
  have : IsFiniteMeasureOnCompacts ν := ⟨fun Kc hK => by
    change Measure.map ch.symm (Measure.pi fun _ => μA) Kc < ⊤
    rw [ch.symm.measurableEmbedding.map_apply, Homeomorph.preimage_symm]
    exact (hK.image ch.continuous).measure_lt_top⟩
  have : ν.IsOpenPosMeasure := ch.symm.continuous.isOpenPosMeasure_map ch.symm.surjective
  have : ν.IsHaarMeasure := {}
  have : ν.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant ν
  have : Countable Γ := countable_rationalPatternSubgroup K _ _
  have hCm : MeasurableSet C := measurableSet_patternAdeleDomain K _ _
  have hC : IsFundamentalDomain Γ C ν := isFundamentalDomain_patternAdeleDomain K _ _ ν
  have hC1 : ν C = 1 := patternAdeleMeasure_domain K _ _ μA hμA
  have hC0 : ν C ≠ 0 := by rw [hC1]; exact one_ne_zero
  have hCtop : ν C ≠ ⊤ := by rw [hC1]; exact ENNReal.one_ne_top
  -- The lifted stabilizer.
  let Λ := liftedStabilizer s P w
  have : Countable Λ := by
    have hc : (Λ : Set E).Countable := (Set.countable_range s).mono
      (by rintro _ ⟨t, -, rfl⟩; exact ⟨t, rfl⟩)
    exact hc.to_subtype
  -- The lift of the cut pattern group.
  let j : V →* E := l.comp V.subtype
  have hj : Measurable j := (hlc.comp continuous_subtype_val).measurable
  have hjinj : Injective j := fun v v' hvv => by
    have h' := congrArg p hvv
    simp only [j, MonoidHom.comp_apply, Subgroup.subtype_apply, hl] at h'
    exact Subtype.ext (Subtype.ext h')
  have hΓ : ∀ v ∈ Γ, j v ∈ Λ := by
    rintro _ ⟨γ, rfl⟩
    change l (rationalUpperUnipotent γ.val) ∈ Λ
    rw [hlrat]
    refine Subgroup.mem_map_of_mem s ((mem_cosetStabilizer _ _).mpr ⟨?_, ?_⟩)
    · exact borel_le_parabolic K P (upperUnipotent_le_borel K γ.val.2)
    · exact upperUnipotent_le_borel K
        (weylPlusConjugate w ⟨γ.val, cutPattern_le_weylPlus K a w γ.2⟩).2
  -- Conjugation by the stabilizer.
  have hent : ∀ q : Λ, ∀ i k, (p q : GeneralLinear r (Adeles K)) i k ≠ 0 →
      i ≤ k ∧ w i ≤ w k := by
    intro q i k hik
    obtain ⟨t, ht, hte⟩ := Subgroup.mem_map.mp q.2
    rw [← hte, U.map_rational, AdelicGL.rational_apply] at hik
    exact entry_ne_zero_of_mem_cosetStabilizer K hw ht i k (fun h0 => hik (by rw [h0, map_zero]))
  have hent' : ∀ q : Λ, ∀ i k, ((p q)⁻¹ : GeneralLinear r (Adeles K)) i k ≠ 0 →
      i ≤ k ∧ w i ≤ w k :=
    fun q i k hik => hent q⁻¹ i k (by rwa [Subgroup.coe_inv, map_inv])
  let cj : Λ → V → V := fun q => cutPatternConj (p q) (hent q) (hent' q)
  have hcj : ∀ (q : Λ) (v : V), j (cj q v) = q * j v * (q : E)⁻¹ := by
    intro q v
    have hL : l.comp (V.subtype.comp (cutPatternConj (p q) (hent q) (hent' q))) =
        (MulAut.conj (q : E)).toMonoidHom.comp (l.comp V.subtype) :=
      hom_eq_of_pow_surjective hcent hpow
        (pattern_pow_surjective (cutPattern a w) (cutPattern_trans a w) n he) _ _ (fun v => by
          simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply, map_mul, map_inv, hl]
          rfl)
    exact DFunLike.congr_fun hL v
  have hΓc : ∀ (q : Λ) (v : V), v ∈ Γ → cj q v ∈ Γ := by
    rintro q _ ⟨γ, rfl⟩
    obtain ⟨t, ht, hte⟩ := Subgroup.mem_map.mp q.2
    refine ⟨cutPatternConj t (entry_ne_zero_of_mem_cosetStabilizer K hw ht)
      (entry_ne_zero_of_mem_cosetStabilizer K hw (inv_mem ht)) γ, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change AdelicGL.rational K r (t * γ.val.val * t⁻¹) =
      p q * AdelicGL.rational K r γ.val.val * (p q)⁻¹
    rw [← hte, U.map_rational, map_mul, map_mul, map_inv]
  have hinv : ∀ (q : Λ) (v : V), cj q⁻¹ (cj q v) = v := by
    intro q v
    apply Subtype.ext
    apply Subtype.ext
    change p ((q⁻¹ : Λ) : E) * (p q * v.val.val * (p q)⁻¹) * (p ((q⁻¹ : Λ) : E))⁻¹ = v.val.val
    rw [Subgroup.coe_inv, map_inv]
    group
  have hinv' : ∀ (q : Λ) (v : V), cj q (cj q⁻¹ v) = v := by
    intro q v
    apply Subtype.ext
    apply Subtype.ext
    change p q * (p ((q⁻¹ : Λ) : E) * v.val.val * (p ((q⁻¹ : Λ) : E))⁻¹) * (p q)⁻¹ = v.val.val
    rw [Subgroup.coe_inv, map_inv]
    group
  have hcont : ∀ q : Λ, Continuous (cj q) := fun q =>
    continuous_induced_rng.2 (continuous_induced_rng.2
      ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const))
  let φ : Λ → (V ≃ₜ* V) := fun q =>
    { toFun := cj q
      invFun := cj q⁻¹
      left_inv := hinv q
      right_inv := hinv' q
      map_mul' := map_mul (cutPatternConj (p q) (hent q) (hent' q))
      continuous_toFun := hcont q
      continuous_invFun := hcont q⁻¹ }
  have hcjm : ∀ q : Λ, MeasurePreserving (cj q) ν ν := fun q =>
    ConstantTermAverage.measurePreserving_of_preserves_fundamentalDomain ν (φ q) Γ
      (fun v => ⟨hΓc q v, fun hv => by
        have h' := hΓc q⁻¹ _ hv
        rwa [show cj q⁻¹ ((φ q) v) = v from hinv q v] at h'⟩) hCm hC hC0 hCtop
  -- The integrand and its invariance.
  have hrat : ∀ (Cm : Matrix (Fin a) (Fin b) K) (g : E),
      χ (U.lift h (ofAdd (Cm.map (Langlands.Global.diagonal K))) * g) = χ g := by
    intro Cm g
    rw [U.lift_rational h]
    exact hχP _ (borel_le_parabolic K P
      (upperUnipotent_le_borel K (blockUnipotent_mem_upperUnipotent h Cm))) g
  let ψ : E → ℂ := fun e => Φ (s (permutation r K w) * e) * χ e
  have hψm : Measurable ψ :=
    ((hΦc.comp (continuous_const.mul continuous_id)).mul hχc).measurable
  have hψΛ : ∀ (q : Λ) (x : E), ψ ((q : E) * x) = ψ x :=
    orbitTerm_liftedStabilizer_mul Φ χ hΦB hχP
  have havg : ∀ g, ∫ v in C, ψ (j v * g) ∂ν = 0 := by
    intro g
    have hpt : ∀ v : V, ψ (j v * g) = Φ (s (permutation r K w) * g) * χ (l v.val * g) := by
      intro v
      have hc := borelLift_weylPlus_conjugate U hn hcent hpow l hl w
        ⟨v.val, cutPattern_le_weylPlus (Adeles K) a w v.2⟩
      have hmove : s (permutation r K w) * (l v.val * g) =
          l (weylPlusConjugate w ⟨v.val, cutPattern_le_weylPlus (Adeles K) a w v.2⟩) *
            (s (permutation r K w) * g) := by
        rw [← hc]
        group
      simp only [ψ, j, MonoidHom.comp_apply, Subgroup.subtype_apply]
      rw [hmove, hΦN]
    simp_rw [hpt]
    rw [integral_const_mul, setIntegral_cutPattern_eq_blockUnipotentAverage U l hlc hblock hμA hw
      h χ hχc hrat hN g, hcusp]
    simp
  exact Langlands.Analysis.FundamentalDomainUnfolding.setIntegral_eq_zero_of_fibreAverage_eq_zero
    μ Λ D hDm hD j hj
    hjinj Γ hΓ cj hcj hΓc ν hcjm C hCm hC hψm hψΛ hC0 hCtop hint havg

end Orbit

end Adelic

end Langlands.Covering.GenuineAutomorphic
