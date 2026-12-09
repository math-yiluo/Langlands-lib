import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCharacterCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexTemperedLeviDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtension
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence

/-!
# The normalized cocycle over `ℂ` by descent from character blocks

Every irreducible admissible block of `GL_n(ℂ)` is a distributional quotient of the principal
series of the characters of its Langlands parameter, and the Levi quotient maps intertwine the
normalized operators of the character blocks with those of the given blocks. Descending the
cocycle of the character blocks gives the cleared normalized cocycle over `ℂ` for arbitrary
irreducible admissible blocks. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape

open private values_comp_of_clearedComposition clearedComposition_of_values_on_open
  openDense_inter openDense_den regularLocus_permuted
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle
open private normalizingNumerator_eq_of_perm
  from Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

local instance complexLeviCocycleCompactMeasurable (n : ℕ) :
    MeasurableSpace (unitaryCompact ℂ n) := borel _
local instance complexLeviCocycleCompactBorel (n : ℕ) : BorelSpace (unitaryCompact ℂ n) := ⟨rfl⟩

local notation "PS" => complexParameterSystem

/-- Permuting the blocks by `e` and then the permuted blocks by `f` moves the coordinates as
permuting the blocks by `e * f`. -/
theorem blockPermutation_permute_mul {n : ℕ} (B : BlockShape n) (e f : Equiv.Perm (Fin B.length)) :
    (B.permute e).blockPermutation f * B.blockPermutation e = B.blockPermutation (e * f) := by
  refine Equiv.ext fun p => ?_
  obtain ⟨⟨k, x⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨j, rfl⟩ := (e * f).surjective k
  have h1 : B.blockPermutation e (B.index (e (f j)) x) = (B.permute e).index (f j) x :=
    BlockShape.blockPermutation_index B e (f j) x
  have h2 : (B.permute e).blockPermutation f ((B.permute e).index (f j) x) =
      ((B.permute e).permute f).index j x :=
    BlockShape.blockPermutation_index (B.permute e) f j x
  have h3 : B.blockPermutation (e * f) (B.index ((e * f) j) x) =
      (B.permute (e * f)).index j x :=
    BlockShape.blockPermutation_index B (e * f) j x
  change (B.permute e).blockPermutation f (B.blockPermutation e (B.index (e (f j)) x)) =
    B.blockPermutation (e * f) (B.index ((e * f) j) x)
  rw [h1, h2, h3]
  rfl

/-- The refinement of `σ' σ` is the product of the refinements of `σ'` (on the permuted shape)
and of `σ`. -/
theorem singletonPermutation_mul {N : ℕ} (B : BlockShape N) (σ σ' : Equiv.Perm (Fin B.length)) :
    singletonPermutation (permutedShape B σ) σ' * singletonPermutation B σ =
      singletonPermutation B (σ' * σ) := by
  change (B.permute σ⁻¹).blockPermutation σ'⁻¹ * B.blockPermutation σ⁻¹ =
    B.blockPermutation (σ' * σ)⁻¹
  rw [blockPermutation_permute_mul, mul_inv_rev]

/-- The character blocks of a Levi datum carry a normalized presentation for the refinement of
`σ` which is regular somewhere on the refined coarse parameters. -/
theorem exists_complexLeviFine_presentation (a : ℂˣ) {N : ℕ} (B : BlockShape N)
    (d : ∀ i, Fin (B.size i) → ComplexCharacterData) (σ : Equiv.Perm (Fin B.length))
    {πt : Blocks ℂ (singletons N)} (hπt : πt = complexLeviFineBlocks B d) :
    ∃ P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt) id
        (permutedParameter (singletonPermutation B σ)),
      IsNormalizedPresentation PS a (singletonPermutation B σ) πt P ∧
        ∃ s, P.IsRegularAt (singletonParameter B s) := by
  subst hπt
  let δ := complexLeviFineBlocks B d
  let τ := singletonPermutation B σ
  have hδ (p : Fin N) : (δ p).IsIrreducibleAdmissible :=
    GLOneBlock.isIrreducibleAdmissible_complexCharacterBlock (complexLeviCharacter B d p)
  have hds : IsBlockParameters PS δ (complexSingletonParameters B d) := fun p =>
    GLOneBlock.isComplexLanglandsParameter_complexCharacterBlock _
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence.2 (complexParameterSystem.selfDualMeasure a) N
    (singletons N) δ hδ τ
  obtain ⟨c, hc⟩ := hP₀
  let s₀ : Fin B.length → ℂ := fun i => ((-((|c| + 1) * ((i : ℕ) : ℝ)) : ℝ) : ℂ)
  have hreg₀ : P₀.IsRegularAt (singletonParameter B s₀) := by
    refine (hc _ fun pq hpq => ?_).1
    have hcoarse := mem_permutationInversions_of_singletonPermutation B σ hpq
    rw [mem_permutationInversions_iff] at hcoarse
    have hlt : ((B.coordinateBlock pq.1 : ℕ) : ℝ) + 1 ≤ ((B.coordinateBlock pq.2 : ℕ) : ℝ) := by
      exact_mod_cast hcoarse.1
    change c < (s₀ (B.coordinateBlock pq.1) - s₀ (B.coordinateBlock pq.2)).re
    simp only [s₀, Complex.sub_re, Complex.ofReal_re]
    have habs : c ≤ |c| := le_abs_self c
    have hpos : 0 ≤ |c| := abs_nonneg c
    nlinarith
  have hp : Differentiable ℂ (singletonParameter (N := N) B) :=
    differentiable_pi.mpr fun _ => differentiable_apply _
  have hden : Dense {s : Fin B.length → ℂ | P₀.den (singletonParameter B s) ≠ 0} :=
    dense_ne_zero_of_differentiable (P₀.den_differentiable.comp hp) ⟨s₀, hreg₀⟩
  have hnum : Dense {s : Fin B.length → ℂ |
      normalizingNumerator PS σ (fun i => List.ofFn (d i)) s ≠ 0} :=
    dense_ne_zero_of_differentiable (normalizingNumerator_differentiable σ _)
      (exists_normalizingNumerator_ne_zero
        (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) σ _)
  have hopen : IsOpen {s : Fin B.length → ℂ | P₀.den (singletonParameter B s) ≠ 0} :=
    isOpen_ne_fun (P₀.den_differentiable.comp hp).continuous continuous_const
  obtain ⟨s₁, hs₁P, hs₁n⟩ := (hden.inter_of_isOpen_left hnum hopen).nonempty
  have hs₁n' : normalizingNumerator PS τ (complexSingletonParameters B d)
      (singletonParameter B s₁) ≠ 0 := by
    rw [normalizingNumerator_complexSingletonParameters B σ d s₁]
    exact hs₁n
  have h : ∃ t, normalizingNumerator PS τ (complexSingletonParameters B d) t ≠ 0 ∧
      P₀.IsRegularAt t := ⟨_, hs₁n', hs₁P⟩
  refine ⟨normalizePresentation P₀ (complexPairEpsilon_differentiable a) h,
    normalizePresentation_isNormalized hds ⟨c, hc⟩ (complexPairEpsilon_differentiable a) h,
    s₁, mul_ne_zero hs₁n' hs₁P⟩

set_option maxHeartbeats 2000000 in
/-- A normalized presentation of the refined operator on the character blocks which is regular
at the refinement of `s` descends along the Levi quotient maps to a normalized presentation for
`σ` on `π`, regular at `s`, whose value at `s` is the descended fine value. -/
theorem exists_complexLevi_descent (a : ℂˣ) {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {d : ∀ i, Fin (B.size i) → ComplexCharacterData}
    (hpar : IsBlockParameters PS π (fun i => List.ofFn (d i)))
    (Q : ComplexLeviQuotientData π d) (σ : Equiv.Perm (Fin B.length))
    {πt : Blocks ℂ (singletons N)} (hπt : πt = complexLeviFineBlocks B d)
    {s : Fin B.length → ℂ} {u : Fin (singletons N).length → ℂ} (hu : u = singletonParameter B s)
    (P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt) id
      (permutedParameter (singletonPermutation B σ)))
    (hP : IsNormalizedPresentation PS a (singletonPermutation B σ) πt P)
    (hPs : P.IsRegularAt u) :
    ∃ R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation PS a σ π R ∧ R.IsRegularAt s ∧
      ∀ (f : inducedKFinite πt u) (v : inducedKFinite π s),
        v.val = leviDistributionTransform B Q.words Q.coeff Q.measures f.val →
        ((R.value s).val v).val = leviDistributionTransform (permutedShape B σ)
          (fun i => Q.words (σ⁻¹ i)) (fun i => Q.coeff (σ⁻¹ i)) (fun i => Q.measures (σ⁻¹ i))
          ((P.value u).val f).val := by
  subst hπt hu
  let δ := complexLeviFineBlocks B d
  let τ := singletonPermutation B σ
  have hδ (p : Fin N) : (δ p).IsIrreducibleAdmissible :=
    GLOneBlock.isIrreducibleAdmissible_complexCharacterBlock (complexLeviCharacter B d p)
  have hd (p : Fin N) : IsComplexLanglandsParameter (δ p) [complexLeviCharacter B d p] :=
    GLOneBlock.isComplexLanglandsParameter_complexCharacterBlock _
  have hp : (permutedBlocks τ δ : Blocks ℂ (singletons N)) =
      complexLeviFineBlocks (permutedShape B σ) (fun i => d (σ⁻¹ i)) := by
    funext p
    exact congrArg GLOneBlock.complexCharacterBlock (complexLeviCharacter_perm B d σ p)
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks τ δ : Blocks ℂ (singletons N)) (r := fun i => Q.order (σ⁻¹ i))
      (fun i => Q.words (σ⁻¹ i)) (fun i => Q.coeff (σ⁻¹ i)) (fun i => Q.measures (σ⁻¹ i)) := by
    rw [hp]
    exact (Q.permute σ).isLeviQuotient
  have hfact (ds' : Fin N → List ComplexCharacterData) (hds' : IsBlockParameters PS δ ds') :
      ∃ dss, IsBlockParameters PS π dss ∧
        (∃ u, normalizingNumerator PS σ dss u ≠ 0) ∧
        ∀ u, normalizingNumerator PS τ ds' (singletonParameter B u) =
            normalizingNumerator PS σ dss u ∧
          normalizingDenominator PS τ ds' a (singletonParameter B u) =
            normalizingDenominator PS σ dss a u := by
    have hd' : ds' = complexSingletonParameters B d := by
      funext p
      exact List.perm_singleton.mp (complexLanglandsParameter_perm (hδ p) (hds' p) (hd p))
    subst ds'
    refine ⟨fun i => List.ofFn (d i), hpar, ?_, fun u =>
      ⟨normalizingNumerator_complexSingletonParameters B σ d u,
        normalizingDenominator_complexSingletonParameters B σ d a u⟩⟩
    exact exists_normalizingNumerator_ne_zero
      (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) σ _
  obtain ⟨R, hR, hden, hcomm⟩ := exists_normalizedPresentation_of_leviQuotient
    complexParameterSystem a Q.isLeviQuotient hQ'
    (complexLeviFineCharacter B d) (complexLeviFineCharacter_apply B d)
    (complexLeviFineCharacter_mem B d)
    (fun p => complexLeviFineCharacter B d (τ⁻¹ p))
    (fun p => complexLeviFineCharacter_apply B d (τ⁻¹ p))
    (fun p => complexLeviFineCharacter_mem B d (τ⁻¹ p))
    (complexLeviFineBlocks_hasLeviQuotientMajorants B d _ σ) (fun i => (hπ (σ⁻¹ i)).2)
    (complexPairEpsilon_differentiable a) hfact P hP hPs
  have hRs : R.IsRegularAt s := by rwa [MeromorphicFamily.IsRegularAt, congrFun hden s]
  refine ⟨R, hR, hRs, fun f v hv => ?_⟩
  have hv' : v = Q.isLeviQuotient.toLinearMap s _ rfl f := Subtype.ext hv
  subst hv'
  exact congrArg Subtype.val (hcomm f)

/-- Two regular normalized presentations for complex blocks have the same value at a point where
the numerator of the normalizing factor does not vanish. -/
theorem complexNormalizedValue_eq (a : ℂˣ) {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ : Equiv.Perm (Fin B.length))
    {ds : Fin B.length → List ComplexCharacterData} (hds : IsBlockParameters PS π ds)
    {t : Fin B.length → ℂ} (hn : normalizingNumerator PS σ ds t ≠ 0)
    {P R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation PS a σ π P) (hR : IsNormalizedPresentation PS a σ π R)
    (hPt : P.IsRegularAt t) (hRt : R.IsRegularAt t) : P.value t = R.value t := by
  have hpar (i : Fin B.length) {xs ys : List ComplexCharacterData}
      (hx : IsComplexLanglandsParameter (π i) xs) (hy : IsComplexLanglandsParameter (π i) ys) :
      xs.Perm ys :=
    complexLanglandsParameter_perm (hπ i) hx hy
  refine normalizedValue_eq_of_normalizingNumerator_ne_zero hpar
    (fun hx hy => complexPairLFactor_perm hx hy)
    (fun hx hy z => complexPairEpsilon_perm hx hy a _ _ z)
    (complexPairEpsilon_differentiable a) (fun es hes => ?_) ⟨P, hP, hPt, rfl⟩ ⟨R, hR, hRt, rfl⟩
  rwa [normalizingNumerator_eq_of_perm (S := complexParameterSystem) σ
    (fun hx hy => complexPairLFactor_perm hx hy) (fun i => hpar i (hes i) (hds i))]

private theorem openDense_ne_zero {ι : Type} [Fintype ι] {g : (ι → ℂ) → ℂ}
    (hg : Differentiable ℂ g) (hne : ∃ t, g t ≠ 0) : IsOpen {t | g t ≠ 0} ∧ Dense {t | g t ≠ 0} :=
  ⟨isOpen_ne_fun hg.continuous continuous_const, dense_ne_zero_of_differentiable hg hne⟩

/-- On character blocks the values of regular normalized presentations compose. -/
theorem complexSingleton_value_comp (a : ℂˣ) {n : ℕ} {δ : Blocks ℂ (singletons n)}
    (hδ : ∀ p, (δ p).IsIrreducibleAdmissible) (τ τ' ρ : Equiv.Perm (Fin (singletons n).length))
    (hρ : τ' * τ = ρ)
    (Pf : MeromorphicFamily δ (permutedBlocks τ δ) id (permutedParameter τ))
    (Qf : MeromorphicFamily (permutedBlocks τ δ)
      (permutedBlocks (B := permutedShape (singletons n) τ) τ' (permutedBlocks τ δ)) id
      (permutedParameter (B := permutedShape (singletons n) τ) τ'))
    (Rf : MeromorphicFamily δ (permutedBlocks ρ δ) id (permutedParameter ρ))
    (hP : IsNormalizedPresentation PS a τ δ Pf)
    (hQ : IsNormalizedPresentation PS a (B := permutedShape (singletons n) τ) τ'
      (permutedBlocks τ δ) Qf)
    (hR : IsNormalizedPresentation PS a ρ δ Rf)
    {t : Fin (singletons n).length → ℂ} (hPt : Pf.IsRegularAt t)
    (hQt : Qf.IsRegularAt (permutedParameter τ t)) (hRt : Rf.IsRegularAt t)
    (f : inducedKFinite δ t) :
    ((Qf.value (permutedParameter τ t)).val ((Pf.value t).val f)).val =
      ((Rf.value t).val f).val := by
  subst hρ
  have h := values_comp_of_clearedComposition
    (complexSingletonNormalizedCocycle a n δ hδ τ τ' Pf Qf Rf hP hQ hR) hPt hQt hRt
  exact congrArg (fun A => (A f).val) h

set_option maxHeartbeats 8000000 in
/-- The cleared normalized cocycle for arbitrary irreducible admissible blocks of `GL_N(ℂ)`. -/
theorem complexNormalizedCocycleAt (a : ℂˣ) {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ σ' : Equiv.Perm (Fin B.length)) :
    NormalizedCocycleAt PS a σ σ' π := by
  intro P₁ Q₁ P₃ hP₁ hQ₁ hP₃
  obtain ⟨ds, hds⟩ := exists_complexBlockParameters hπ
  let d (i : Fin B.length) (j : Fin (B.size i)) : ComplexCharacterData :=
    (ds i).get (Fin.cast (hds i).1.symm j)
  have hlist (i : Fin B.length) : List.ofFn (d i) = ds i :=
    (List.ofFn_congr (hds i).1 (ds i).get).symm.trans (List.ofFn_get _)
  have hpar : IsBlockParameters PS π (fun i => List.ofFn (d i)) := by
    intro i
    change IsComplexLanglandsParameter (π i) (List.ofFn (d i))
    rw [hlist i]
    exact hds i
  obtain ⟨Q⟩ := exists_complexLeviQuotientData complexPrincipalSeriesBanachExtension π d hπ hpar
  let δ := complexLeviFineBlocks B d
  let τ := singletonPermutation B σ
  let τ' := singletonPermutation (permutedShape B σ) σ'
  have hp : (permutedBlocks τ δ : Blocks ℂ (singletons N)) =
      complexLeviFineBlocks (permutedShape B σ) (fun i => d (σ⁻¹ i)) := by
    funext p
    exact congrArg GLOneBlock.complexCharacterBlock (complexLeviCharacter_perm B d σ p)
  have hδ (p : Fin N) : (δ p).IsIrreducibleAdmissible :=
    GLOneBlock.isIrreducibleAdmissible_complexCharacterBlock (complexLeviCharacter B d p)
  have hπ' (i : Fin B.length) : (permutedBlocks σ π i).IsIrreducibleAdmissible := hπ (σ⁻¹ i)
  have hpar' : IsBlockParameters PS (permutedBlocks σ π) (fun i => List.ofFn (d (σ⁻¹ i))) :=
    fun i => hpar (σ⁻¹ i)
  obtain ⟨Pf, hPf, sP, hsP⟩ := exists_complexLeviFine_presentation a B d σ rfl
  obtain ⟨Qf, hQf, sQ, hsQ⟩ := exists_complexLeviFine_presentation a (permutedShape B σ)
    (fun i => d (σ⁻¹ i)) σ' (πt := (permutedBlocks τ δ : Blocks ℂ (singletons N))) hp
  obtain ⟨Rf, hRf, sR, hsR⟩ := exists_complexLeviFine_presentation a B d (σ' * σ) rfl
  let sp := singletonParameter (N := N) B
  let sp' := singletonParameter (N := N) (permutedShape B σ)
  have hsp : Differentiable ℂ sp := differentiable_pi.mpr fun _ => differentiable_apply _
  have hsp' : Differentiable ℂ sp' := differentiable_pi.mpr fun _ => differentiable_apply _
  have hLreg : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys,
      0 < z.re + complexParameterSystem.exponentRe x + complexParameterSystem.exponentRe y) →
      (complexParameterSystem.pairL xs ys).denominator z ≠ 0 :=
    fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h
  have h1 := openDense_den P₁
  have h2 := regularLocus_permuted (B := B) Q₁.den_differentiable Q₁.den_ne_zero σ
  have h3 := openDense_den P₃
  have h4 := openDense_ne_zero (normalizingNumerator_differentiable σ _)
    (exists_normalizingNumerator_ne_zero hLreg σ (fun i => List.ofFn (d i)))
  have h5 := regularLocus_permuted (B := B) (normalizingNumerator_differentiable σ' _)
    (exists_normalizingNumerator_ne_zero hLreg σ' (fun i => List.ofFn (d (σ⁻¹ i)))) σ
  have h6 := openDense_ne_zero (normalizingNumerator_differentiable (σ' * σ) _)
    (exists_normalizingNumerator_ne_zero hLreg (σ' * σ) (fun i => List.ofFn (d i)))
  have h7 := openDense_ne_zero (Pf.den_differentiable.comp hsp) ⟨sP, hsP⟩
  have h8 := regularLocus_permuted (B := B) (Qf.den_differentiable.comp hsp') ⟨sQ, hsQ⟩ σ
  have h9 := openDense_ne_zero (Rf.den_differentiable.comp hsp) ⟨sR, hsR⟩
  have hO := openDense_inter (openDense_inter (openDense_inter (openDense_inter
    (openDense_inter (openDense_inter (openDense_inter (openDense_inter h1 h2) h3) h4) h5) h6)
    h7) h8) h9
  refine clearedComposition_of_values_on_open P₁ Q₁ P₃ (fun i => (hπ (σ⁻¹ i)).2) hO.1
    hO.2.nonempty ?_
  rintro t ⟨⟨⟨⟨⟨⟨⟨⟨hP₁t, hQ₁t⟩, hP₃t⟩, hα₁⟩, hα₂⟩, hα₃⟩, hPft⟩, hQft⟩, hRft⟩
  refine ⟨hP₁t, hQ₁t, hP₃t, ?_⟩
  have hu : permutedParameter τ (sp t) = sp' (permutedParameter σ t) :=
    permutedParameter_singletonParameter B σ t
  have hQft' : Qf.IsRegularAt (permutedParameter τ (sp t)) := by
    rw [MeromorphicFamily.IsRegularAt, hu]
    exact hQft
  obtain ⟨R₁, hR₁, hR₁t, hc₁⟩ := exists_complexLevi_descent a hπ hpar Q σ rfl
    (s := t) rfl Pf hPf hPft
  obtain ⟨R₂, hR₂, hR₂t, hc₂⟩ := exists_complexLevi_descent a hπ' hpar' (Q.permute σ) σ' hp
    (s := permutedParameter σ t) hu Qf hQf hQft'
  obtain ⟨R₃, hR₃, hR₃t, hc₃⟩ := exists_complexLevi_descent a hπ hpar Q (σ' * σ) rfl
    (s := t) rfl Rf hRf hRft
  have hv₁ : P₁.value t = R₁.value t :=
    complexNormalizedValue_eq a hπ σ hpar hα₁ hP₁ hR₁ hP₁t hR₁t
  have hv₂ : Q₁.value (permutedParameter σ t) = R₂.value (permutedParameter σ t) := by
    have hQ₁t' : Q₁.IsRegularAt (permutedParameter σ t) := hQ₁t
    have hα₂' : normalizingNumerator PS σ' (fun i => List.ofFn (d (σ⁻¹ i)))
        (permutedParameter σ t) ≠ 0 := hα₂
    exact complexNormalizedValue_eq (B := permutedShape B σ) (π := permutedBlocks σ π) a hπ' σ'
      hpar' hα₂' hQ₁ hR₂ hQ₁t' hR₂t
  have hv₃ : P₃.value t = R₃.value t :=
    complexNormalizedValue_eq a hπ (σ' * σ) hpar hα₃ hP₃ hR₃ hP₃t hR₃t
  refine LinearMap.ext fun v => Subtype.ext ?_
  obtain ⟨f, rfl⟩ := Q.isLeviQuotient.toLinearMap_surjective t (sp t) rfl v
  have e₁ := hc₁ f (Q.isLeviQuotient.toLinearMap t (sp t) rfl f) rfl
  have e₂ := hc₂ ((Pf.value (sp t)).val f)
    ((R₁.value t).val (Q.isLeviQuotient.toLinearMap t (sp t) rfl f)) e₁
  have e₃ := hc₃ f (Q.isLeviQuotient.toLinearMap t (sp t) rfl f) rfl
  have hfine := complexSingleton_value_comp a hδ τ τ' (singletonPermutation B (σ' * σ))
    (singletonPermutation_mul B σ σ') Pf Qf Rf hPf hQf hRf hPft hQft' hRft f
  rw [LinearMap.comp_apply, hv₁, hv₂, hv₃]
  exact e₂.trans ((congrArg (leviDistributionTransform (permutedShape B (σ' * σ))
    (fun i => Q.words ((σ' * σ)⁻¹ i)) (fun i => Q.coeff ((σ' * σ)⁻¹ i))
    (fun i => Q.measures ((σ' * σ)⁻¹ i))) hfine).trans e₃.symm)

/-- The cleared normalized cocycle over `ℂ`. -/
theorem complexNormalizedCocycleFor : NormalizedCocycleFor ℂ complexParameterSystem :=
  fun a _ _ _ hπ σ σ' => complexNormalizedCocycleAt a hπ σ σ'

end Langlands.NormalizedIntertwining.Archimedean
