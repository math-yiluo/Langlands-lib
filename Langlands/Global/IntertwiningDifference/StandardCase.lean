import Langlands.Global.IntertwiningDifference.SummandExponent
import Langlands.Global.IntertwiningDifference.StandardFamily
import Langlands.Global.IntertwiningDifference.Assembly
import Langlands.Global.AdelicIntertwiningWeakContinuationReduction
import Langlands.Global.AdelicRootHyperplaneReduction

/-! # The difference operator of Bernstein–Lapid §8.5 for standard parabolics -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

/-- If `D(T) v = 0` for an endomorphism `T` of a complex vector space and `D ∣ D'`, then
`D'(T) v = 0`. -/
theorem aeval_eq_zero_of_dvd {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W)
    {D D' : ℂ[X]} (h : D ∣ D') {v : W} (hD : aeval T D v = 0) : aeval T D' v = 0 := by
  obtain ⟨R, rfl⟩ := h
  rw [mul_comm, map_mul, Module.End.mul_apply, hD, map_zero]

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]

/-- Bernstein–Lapid §8.5 for standard parabolics and finitely many inducing functions, assuming
the constant-term formula and split-component finiteness. In the setting of
`IntertwiningConstantTermDifferenceStatement`, let `P` have the root presentation `r`, let the
images of `Q` and of its Levi be the standard parabolic and standard Levi of a finite set `Qf` of
simple roots for the maximal split torus and generic cocharacter of `r`, let `(n, c)` be a Weyl
conjugation from `(P, M)` to `(Q, M')` by a normalizer point `n`, and let the maximal compact `K`
have Iwasawa coverage for `P`, for `Q` and for the minimal standard parabolic. Then the conclusion
of `IntertwiningConstantTermDifferenceStatement` holds with one point `t` in the image of `Q(𝔸)`,
one polynomial `f`, one family of root functions and one regularity threshold for all the
automorphic functions `φ j` of a finite family. -/
theorem exists_difference_of_standard
    (hCT : EisensteinConstantTermStatement.{u})
    (hExp : ConstantTermSplitComponentFinitenessStatement.{u})
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (π' : Q ⟶ M') (n : normalizerPoints r.data.i) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hπ' : l' ≫ π' = 𝟙 M') (hW : IsWeylConjugation p l q l' n.val c)
    (Qf : Finset (SimpleRoot r.data.i r.data.ν))
    (hq : SubgroupFunctor.range q =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf))
    (hlq : SubgroupFunctor.range (l' ≫ q) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf))
    (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom r.data.i r.data.ν ∅) K)
    (hmax : IsMaximalCompactSubgroup F G K) {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    {Ix : Type*} [Fintype Ix] (φ : Ix → AdelicGroupPoints F G → ℂ)
    (hφ : ∀ j, IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho (φ j)) :
    ∃ (t : AdelicGroupPoints F G) (f : ℂ[X]) (k : ℕ)
      (root : Fin k → ComplexCharacterParameter F P → ℂ),
      (∃ x : AdelicGroupPoints F Q, t = map F Q G q x) ∧
      (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
        Differentiable ℂ (root j ∘ e)) ∧
      (∃ lam₀ : ComplexCharacterParameter F P, ∀ j, f.eval (root j lam₀) ≠ 0) ∧
      ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
        ∀ j : Ix,
          IsTranslationPolynomialSolution t f
            (hK.intertwiningOperator hK' iU l iV c π' n.val (φ j) lam) ∧
          IsTranslationPolynomialSolution t (∏ m, (X - C (root m lam)))
            (fun x => hK'.heightPower (-weylParameter l c π' lam) x *
                subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries (φ j) lam) x -
              hK.intertwiningOperator hK' iU l iV c π' n.val (φ j) lam x) := by
  classical
  have hi := r.isCompatible.maximalSplit
  have hν := r.isCompatible.generic
  have hl := r.isCompatible.levi
  have hP := r.isCompatible.parabolic
  -- the simple roots of `P` as a finite set
  have := r.finite_simpleRoots.to_subtype
  let Pf : Finset (SimpleRoot r.data.i r.data.ν) :=
    (Set.toFinite {α : SimpleRoot r.data.i r.data.ν | α.val ∈ r.data.J}).toFinset
  have hI (α : SimpleRoot r.data.i r.data.ν) : α ∈ Pf ↔ α.val ∈ r.data.J := by
    simp only [Pf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hPf : rootSet r.data.i r.data.ν Pf = r.data.J := by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact (hI β).mp hβ
    · intro hα
      exact ⟨⟨α, r.isCompatible.subset_simpleRoots hα⟩, (hI _).mpr hα, rfl⟩
  have hp : SubgroupFunctor.range p =
      standardParabolic r.data.i r.data.ν (rootSet r.data.i r.data.ν Pf) := by
    rw [hPf]
    exact r.isCompatible.parabolic_eq
  have hlp : SubgroupFunctor.range (l ≫ p) =
      standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Pf) := by
    rw [hPf]
    exact r.isCompatible.levi_eq
  -- the torus in the two Levis
  have hlpC : IsClosedSubgroup (l ≫ p) :=
    hl.isClosedSubgroup.comp (show IsClosedImmersion p.hom.hom.left from inferInstance)
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlpC
  have hrepL : (standardLevi r.data.i r.data.ν r.data.J).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.isCompatible.levi_eq⟩
  have hτ : standardLeviTorusFactor r.data.i r.data.ν r.data.J hrepL ≫ l ≫ p = r.data.i :=
    standardLeviTorusFactor_comp _ _ _ hrepL
  have hlqC : IsClosedSubgroup (l' ≫ q) :=
    hl'.isClosedSubgroup.comp (show IsClosedImmersion q.hom.hom.left from inferInstance)
  have : IsClosedImmersion (l' ≫ q).hom.hom.left := hlqC
  have hrepL' : (standardLevi r.data.i r.data.ν (rootSet r.data.i r.data.ν Qf)).IsRepresentedBy
      (l' ≫ q) := ⟨Over.mono_of_mono_left _, hlq⟩
  set τ' := standardLeviTorusFactor r.data.i r.data.ν _ hrepL' with hτ'def
  have hτ' : τ' ≫ l' ≫ q = r.data.i := standardLeviTorusFactor_comp _ _ _ hrepL'
  -- the family of summands of the constant-term formula
  obtain ⟨I, hIfin, S, hS0, hrep⟩ := exists_standardFamily hG hi hν Pf Qf hp hl hlp hU hq hl'
    hlq hV hK₀ hP hQ hmulQ n hW hK _ hτ τ' hτ'
  -- the separating torus point
  obtain ⟨mu₀, τt, hτtpos, hcent, hsep⟩ := r.exists_separating_torusPoint hG hA n.property hW
  set t := map F r.data.T.toGrp G r.data.i τt with htdef
  set y₀ := map F M P l (map F M' M c (map F r.data.T.toGrp M' τ' τt)) with hy₀def
  -- the annihilators of the single summands
  have hVQ : (SubgroupFunctor.range iV).IsNormal := hV.1.isNormal
  have hann := fun (j : Unit ⊕ I) (j₀ : Ix) => (S j).exists_annihilation_exp hExp hG hP hU hl hi
    hmulQ hVQ hmax rho hsmooth hcalc hrho (φ j₀) (hφ j₀) hτtpos hcent hK' c π' hπ' τ' hτ'
  choose D κ hD0 hDe hκ hDann using hann
  -- the constant-term formula
  have hform := fun j₀ : Ix => exists_constantTerm_eq_sum_summands r hA hT hCT S hG hU hQ hV
    hrep hK rho hsmooth hcalc (φ j₀) hmax hrho (hφ j₀)
  choose R hR using hform
  set R₀ : ℝ := ∑ j₀, |R j₀| with hR₀
  have hRle : ∀ j₀, R j₀ ≤ R₀ := fun j₀ => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀))
  have hreg : ∀ lam, r.IsRegularParameter hA hT R₀ lam → ∀ j₀,
      r.IsRegularParameter hA hT (R j₀) lam := fun lam hlam j₀ =>
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT (hRle j₀) hlam
  have hint : ∀ lam, r.IsRegularParameter hA hT R₀ lam → ∀ j₀ (j : Unit ⊕ I) g,
      Integrable ((S j).iwasawa.intertwiningIntegrand (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q)
        (S j).w (subgroupConstantTerm F ((S j).iU' ≫ (S j).f ≫ p) (φ j₀))
        (parameterRestrict (S j).f lam) g)
        (intertwiningMeasure F ((S j).f ≫ p) (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q)
          (innerAdelicPoint F G (S j).w)) := by
    intro lam hlam j₀ j g
    let c₀ : RelativeRationalCosets F ((S j).g' ≫ q) q := Quotient.mk _ 1
    have h := (hR j₀ lam (hreg lam hlam j₀)
      ((((Quotient.out c₀ : rationalImage F q) : AdelicGroupPoints F G))⁻¹ * g)).1 j c₀
    rwa [mul_inv_cancel_left] at h
  have hsum : ∀ lam, r.IsRegularParameter hA hT R₀ lam → ∀ j₀ (j : Unit ⊕ I) g,
      Summable fun c : RelativeRationalCosets F ((S j).g' ≫ q) q =>
        (S j).iwasawa.intertwiningIntegral (S j).iU' ((S j).iV' ≫ (S j).g' ≫ q) (S j).w
          (subgroupConstantTerm F ((S j).iU' ≫ (S j).f ≫ p) (φ j₀))
          (parameterRestrict (S j).f lam)
          (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g) :=
    fun lam hlam j₀ j g => (hR j₀ lam (hreg lam hlam j₀) g).2.1 j
  -- the identity summand
  have hpinj : Function.Injective (map F P G p) := (isClosedEmbedding_map F P G p).injective
  have htq : map F Q G q (map F M' Q l' (map F r.data.T.toGrp M' τ' τt)) = t := by
    rw [← map_comp_apply_of_hom (p := q) l', ← map_comp_apply_of_hom (p := l' ≫ q) τ', hτ']
  have hy₀ : map F P G p y₀ = (innerAdelicPoint F G n.val)⁻¹ * t *
      innerAdelicPoint F G n.val := by
    rw [hy₀def, hW.adelic_comp_eq, htq]
  have hw0 : (S (Sum.inl ())).w = n.val := by rw [hS0]; rfl
  have hx0 : (S (Sum.inl ())).torusPoint τt = y₀ :=
    hpinj (by rw [ConstantTermSummand.map_torusPoint, hw0, hy₀])
  -- the exponents of the summands, and their separation at `μ₀`
  let Aexp : Unit ⊕ I → ComplexCharacterParameter F P →ₗ[ℂ] ℂ := fun j =>
    complexParameterEval (characterLog F P ((S j).torusPoint τt) - characterLog F P y₀)
  have hA0 : ∀ lam, Aexp (Sum.inl ()) lam = 0 := by
    intro lam
    simp only [Aexp, hx0, sub_self, complexParameterEval_apply, map_zero]
  have hsepj : ∀ j : I, realParameterPairing F P mu₀
      (characterLog F P ((S (Sum.inr j)).torusPoint τt) - characterLog F P y₀) ≠ 0 := by
    intro j
    refine hsep (S (Sum.inr j)).w (S (Sum.inr j)).normalizing ?_ _ _
      (ConstantTermSummand.map_torusPoint _ _) hy₀
    rintro ⟨x, hx, y, hy, hxy⟩
    have hz : innerAdelicPoint F G (S (Sum.inr j)).w ∈ rationalSubgroup F G := by
      rw [innerAdelicPoint_eq_rational]
      exact ⟨_, rfl⟩
    obtain ⟨j', -, huniq⟩ := hrep _ hz
    have h1 := huniq (Sum.inr j) ⟨1, one_mem _, 1, one_mem _, by rw [one_mul, mul_one]⟩
    have h2 := huniq (Sum.inl ()) ⟨x, hx, y, hy, by beta_reduce; rw [hw0]; exact hxy⟩
    exact Sum.inr_ne_inl (h1.trans h2.symm)
  have hcA : ∀ j : I, Aexp (Sum.inr j) (parameterOfReal mu₀) =
      ((realParameterPairing F P mu₀
        (characterLog F P ((S (Sum.inr j)).torusPoint τt) - characterLog F P y₀) : ℝ) : ℂ) := by
    intro j
    simp only [Aexp, complexParameterEval_apply, complexParameterPairing_parameterOfReal]
  -- the polynomial `f` of the identity summand
  let f : ℂ[X] := ∏ j₀, ((D (Sum.inl ()) j₀).roots.map
    fun z => X - C (κ (Sum.inl ()) j₀ * z)).prod
  have hfmonic : f.Monic := monic_prod_of_monic _ _ fun j₀ _ =>
    monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C _
  -- the identity summand is the intertwining integral
  have hterm0 : ∀ j₀ lam x, (S (Sum.inl ())).term (φ j₀) lam x =
      hK.intertwiningIntegral iU (iV ≫ q) n.val (φ j₀) lam x := by
    intro j₀ lam x
    rw [hS0]
    exact ConstantTermSummand.ofWeylConjugation_term_eq hP hU hl hQ hV hmulQ hW n.property hK
      _ hτ τ' hτ' (hφ j₀).1 lam x
  have hfann : ∀ lam, r.IsRegularParameter hA hT R₀ lam → ∀ j₀,
      aeval (leftTranslationEnd t) f
        (hK.intertwiningOperator hK' iU l iV c π' n.val (φ j₀) lam) = 0 := by
    intro lam hlam j₀
    have h := hDann (Sum.inl ()) j₀ lam (hint lam hlam j₀ _) (hsum lam hlam j₀ _)
    have hfun : (fun z => X - C (κ (Sum.inl ()) j₀ * Complex.exp (Aexp (Sum.inl ()) lam) * z)) =
        fun z => X - C (κ (Sum.inl ()) j₀ * z) := by
      funext z
      rw [hA0, Complex.exp_zero, mul_one]
    change aeval (leftTranslationEnd t) ((D (Sum.inl ()) j₀).roots.map
      fun z => X - C (κ (Sum.inl ()) j₀ * Complex.exp (Aexp (Sum.inl ()) lam) * z)).prod
        (fun g => hK'.heightPower (-weylParameter l c π' lam) g *
          (S (Sum.inl ())).term (φ j₀) lam g) = 0 at h
    rw [hfun] at h
    have hop : hK.intertwiningOperator hK' iU l iV c π' n.val (φ j₀) lam =
        fun g => hK'.heightPower (-weylParameter l c π' lam) g *
          (S (Sum.inl ())).term (φ j₀) lam g := by
      funext g
      rw [hterm0]
      rfl
    rw [hop]
    exact aeval_eq_zero_of_dvd _ (Finset.dvd_prod_of_mem
      (fun j₀ => ((D (Sum.inl ()) j₀).roots.map fun z => X - C (κ (Sum.inl ()) j₀ * z)).prod)
      (Finset.mem_univ j₀)) h
  -- the difference is the sum of the other summands
  let Φ : Ix → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ := fun j₀ lam x =>
    hK'.heightPower (-weylParameter l c π' lam) x *
        subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries (φ j₀) lam) x -
      hK.intertwiningOperator hK' iU l iV c π' n.val (φ j₀) lam x
  let Ψ : I → Ix → ComplexCharacterParameter F P → AdelicGroupPoints F G → ℂ :=
    fun j j₀ lam x => hK'.heightPower (-weylParameter l c π' lam) x *
      (S (Sum.inr j)).term (φ j₀) lam x
  let Sreg : Set (ComplexCharacterParameter F P) := {lam | r.IsRegularParameter hA hT R₀ lam}
  have hΦ : ∀ lam ∈ Sreg, ∀ j₀, Φ j₀ lam = ∑ j, Ψ j j₀ lam := by
    intro lam hlam j₀
    funext x
    have hfx := (hR j₀ lam (hreg lam hlam j₀) x).2.2
    change subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries (φ j₀) lam) x =
      ∑ j, (S j).term (φ j₀) lam x at hfx
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at hfx
    simp only [Φ, Ψ, Finset.sum_apply]
    rw [hfx, hterm0, ← Finset.mul_sum]
    change _ - hK'.heightPower (-weylParameter l c π' lam) x *
      hK.intertwiningIntegral iU (iV ≫ q) n.val (φ j₀) lam x = _
    ring
  have hΨ : ∀ lam ∈ Sreg, ∀ j j₀, aeval (leftTranslationEnd t)
      ((D (Sum.inr j) j₀).roots.map fun z =>
        X - C (κ (Sum.inr j) j₀ * Complex.exp (Aexp (Sum.inr j) lam) * z)).prod
        (Ψ j j₀ lam) = 0 := fun lam hlam j j₀ =>
    hDann (Sum.inr j) j₀ lam (hint lam hlam j₀ _) (hsum lam hlam j₀ _)
  obtain ⟨k, root, hdiff, ⟨lam₁, hlam₁⟩, hroot⟩ := exists_roots_of_terms t f hfmonic.ne_zero
    (fun j j₀ => κ (Sum.inr j) j₀) (fun j j₀ => hκ _ _) (fun j => Aexp (Sum.inr j))
    (fun j j₀ => D (Sum.inr j) j₀) (fun j j₀ => hDe _ _) Sreg Φ Ψ hΦ hΨ (parameterOfReal mu₀)
    _ hcA hsepj
  refine ⟨t, f, k, root, ⟨_, htq.symm⟩, hdiff, ⟨lam₁, hlam₁⟩, R₀, fun lam hlam j₀ => ⟨?_, ?_⟩⟩
  · exact (isTranslationPolynomialSolution_iff t f _).mpr (hfann lam hlam j₀)
  · exact (isTranslationPolynomialSolution_iff t _ _).mpr (hroot lam hlam j₀)

end Langlands.Global
