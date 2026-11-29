import Langlands.Global.IntertwiningDifference.Conclusion
import Langlands.Global.IntertwiningDifference.EisensteinContinuity
import Langlands.Global.AdelicEisensteinFiniteCompactOperatorComparison
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicInducedRightTranslate

/-! # Change of the compact subgroup in the difference statement -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- For two subgroups `K` and `L` with Iwasawa coverage for `Q`, the ratio
`m^K_Q(g)^{-μ} m^L_Q(g)^{μ}` of their height powers is left invariant under the image of `Q(𝔸)`. -/
theorem AdelicGroupPoints.IsIwasawaCompact.heightPower_crossCompact_ratio_map_mul
    {K L : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact q K) (hL : IsIwasawaCompact q L) (mu : ComplexCharacterParameter F Q)
    (x : AdelicGroupPoints F Q) (g : AdelicGroupPoints F G) :
    hK.heightPower (-mu) (map F Q G q x * g) * hL.heightPower mu (map F Q G q x * g) =
      hK.heightPower (-mu) g * hL.heightPower mu g := by
  rw [hK.heightPower_map_mul, hL.heightPower_map_mul]
  have h : parameterPower F Q (-mu) x * parameterPower F Q mu x = 1 := by
    rw [parameterPower, parameterPower, ← Complex.exp_add, map_neg, LinearMap.neg_apply,
      neg_add_cancel, Complex.exp_zero]
  calc parameterPower F Q (-mu) x * hK.heightPower (-mu) g *
        (parameterPower F Q mu x * hL.heightPower mu g)
      = (parameterPower F Q (-mu) x * parameterPower F Q mu x) *
          (hK.heightPower (-mu) g * hL.heightPower mu g) := by ring
    _ = _ := by rw [h, one_mul]

/-- Change of compact. Let `K` and `L` be maximal compact subgroups with the same infinite
projection, both with Iwasawa coverage for `P` and for `Q`, in the setting of the difference
statement (`G` connected reductive, `iU` and `iV` geometric unipotent radicals, `q` parabolic with
rational Levi `l'`, `M' × V → Q` an isomorphism, `(w, c)` a Weyl conjugation, `rho` closed, `φ`
automorphic for the infinite part of `K`). If the conclusion of the difference statement holds for
`L` simultaneously for every finite family of functions automorphic for the infinite part of `L`,
with a point `t` in the image of `Q(𝔸)` (`hcore`), then it holds for `K` and `φ`: by the finite
comparison, `m^K_Q{}^{-wλ} C_Q E^K(φ) - M^K(w, λ)φ` is the product of the `Q(𝔸)`-invariant ratio of
height powers and a finite combination of the corresponding functions for `L`, and so is
`M^K(w, λ)φ`. No property of `L ∩ M(𝔸)` for Levi subgroups `M` is used. -/
theorem DifferenceConclusion.of_compactChange (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hQ : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    (hl' : IsRationalLeviSubgroup l') (hmulQ : IsIso (subgroupMultiplication l' iV))
    (hW : IsWeylConjugation p l q l' w c)
    {K L : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hL : IsIwasawaCompact p L) (hKQ : IsIwasawaCompact q K) (hLQ : IsIwasawaCompact q L)
    (hmaxK : IsMaximalCompactSubgroup F G K) (hmaxL : IsMaximalCompactSubgroup F G L)
    (hinf : K.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (hrho : IsClosedSubgroup rho)
    (φ : AdelicGroupPoints F G → ℂ)
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    (hcore : ∀ {Ix : Type u} [Fintype Ix] (ψ : Ix → AdelicGroupPoints F G → ℂ),
      (∀ j, IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
        (L.comap (ofInfinite F G).toMonoidHom) rho (ψ j)) →
      ∃ (t : AdelicGroupPoints F G) (f : ℂ[X]) (k : ℕ)
        (root : Fin k → ComplexCharacterParameter F P → ℂ),
        (∃ x : AdelicGroupPoints F Q, t = map F Q G q x) ∧
        (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
          Differentiable ℂ (root j ∘ e)) ∧
        (∃ lam₀ : ComplexCharacterParameter F P, ∀ j, f.eval (root j lam₀) ≠ 0) ∧
        ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
          ∀ j : Ix,
            IsTranslationPolynomialSolution t f
              (hL.intertwiningOperator hLQ iU l iV c π' w (ψ j) lam) ∧
            IsTranslationPolynomialSolution t (∏ m, (X - C (root m lam)))
              (fun x => hLQ.heightPower (-weylParameter l c π' lam) x *
                  subgroupConstantTerm F (iV ≫ q) (hL.eisensteinSeries (ψ j) lam) x -
                hL.intertwiningOperator hLQ iU l iV c π' w (ψ j) lam x)) :
    DifferenceConclusion r hA hT q iU iV π' w c hK hKQ φ := by
  classical
  obtain ⟨S, cut, hcut, R₁, hR₁⟩ := eisensteinFiniteCompactOperatorComparison F G P M U Q M' V A
    p iU l a r hA hT q iV l' w c π' hG hU hQ hV hl' hmulQ hW K L hK hL hKQ hLQ hmaxK hmaxL hinf
    rho hsmooth hcalc φ hrho hφ
  let ψ : S → AdelicGroupPoints F G → ℂ := fun v => cut v.val
  obtain ⟨t, f, k, root, ⟨x, htx⟩, hdiff, hsep, R₀, hR₀⟩ :=
    hcore ψ (fun v => hcut v.val v.property)
  -- continuity of the Eisenstein series of the cutoffs
  have hcontE := fun v : S => exists_continuous_eisensteinSeries r hA hT hG hU hL rho hsmooth
    hcalc hmaxL hrho (hcut v.val v.property)
  choose R₂ hR₂ using hcontE
  set R : ℝ := max (max R₀ R₁) (∑ v, |R₂ v|) with hRdef
  have hreg₀ : ∀ lam, r.IsRegularParameter hA hT R lam → r.IsRegularParameter hA hT R₀ lam :=
    fun lam h => ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_max_left _ _).trans (le_max_left _ _)) h
  have hreg₁ : ∀ lam, r.IsRegularParameter hA hT R lam → r.IsRegularParameter hA hT R₁ lam :=
    fun lam h => ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_max_right _ _).trans (le_max_left _ _)) h
  have hreg₂ : ∀ lam, r.IsRegularParameter hA hT R lam → ∀ v,
      r.IsRegularParameter hA hT (R₂ v) lam :=
    fun lam h v => ParabolicRootPresentation.IsRegularParameter.mono r hA hT
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun v => |R₂ v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ v)).trans (le_max_right _ _))) h
  refine ⟨t, f, k, root, hdiff, hsep, R, fun lam hlam => ?_⟩
  set mu := weylParameter l c π' lam with hmu
  set ratio : AdelicGroupPoints F G → ℂ := fun g =>
    hKQ.heightPower (-mu) g * hLQ.heightPower mu g with hratio
  have hρ : ∀ g, ratio (t * g) = ratio g := by
    intro g
    simp only [hratio, htx]
    exact hKQ.heightPower_crossCompact_ratio_map_mul hLQ mu x g
  set coef : S → ℂ := fun v => Complex.exp (complexParameterPairing F P lam v.val) with hcoef
  -- the operator for `K`
  have hop : ∀ g, hK.intertwiningOperator hKQ iU l iV c π' w φ lam g =
      ratio g * ∑ v : S, coef v * hL.intertwiningOperator hLQ iU l iV c π' w (ψ v) lam g := by
    intro g
    have h := (hR₁ lam (hreg₁ lam hlam) g).2
    simp only [IsIwasawaCompact.parameterTwist] at h
    rw [← Finset.sum_coe_sort S] at h
    have hinvK := hKQ.heightPower_neg_mul mu g
    calc hK.intertwiningOperator hKQ iU l iV c π' w φ lam g
        = hKQ.heightPower (-mu) g * (hK.intertwiningOperator hKQ iU l iV c π' w φ lam g *
            hKQ.heightPower mu g) := by
          rw [mul_comm (hKQ.heightPower (-mu) g), mul_assoc, mul_comm (hKQ.heightPower mu g),
            hinvK, mul_one]
      _ = _ := by
          rw [h, hratio, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
  have hrad := hV.1
  have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
      (SubgroupFunctor.range (iV ≫ q))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iV ≫ q) hrad.smooth
      hrad.connectedSpace hrad.isUnipotent
  refine ⟨?_, ?_⟩
  · -- `f` annihilates `M^K(w, λ)φ`
    have hfun : hK.intertwiningOperator hKQ iU l iV c π' w φ lam = fun g =>
        ratio g * ∑ v ∈ (Finset.univ : Finset S),
          coef v * hL.intertwiningOperator hLQ iU l iV c π' w (ψ v) lam g := funext hop
    rw [hfun]
    exact IsTranslationPolynomialSolution.mul_sum Finset.univ hρ coef
      (fun v _ => (hR₀ lam (hreg₀ lam hlam) v).1)
  · -- the difference
    have hdiffeq : (fun x => hKQ.heightPower (-mu) x *
          subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries φ lam) x -
        hK.intertwiningOperator hKQ iU l iV c π' w φ lam x) = fun g =>
        ratio g * ∑ v ∈ (Finset.univ : Finset S), coef v *
          (hLQ.heightPower (-mu) g *
              subgroupConstantTerm F (iV ≫ q) (hL.eisensteinSeries (ψ v) lam) g -
            hL.intertwiningOperator hLQ iU l iV c π' w (ψ v) lam g) := by
      funext g
      have hEeq : hK.eisensteinSeries φ lam =
          fun x => ∑ v ∈ (Finset.univ : Finset S), coef v * hL.eisensteinSeries (ψ v) lam x := by
        funext x
        rw [(hR₁ lam (hreg₁ lam hlam) x).1, ← Finset.sum_coe_sort S]
      have hCT : subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries φ lam) g =
          ∑ v ∈ (Finset.univ : Finset S), coef v *
            subgroupConstantTerm F (iV ≫ q) (hL.eisensteinSeries (ψ v) lam) g := by
        rw [hEeq]
        exact subgroupConstantTerm_finset_sum (iV ≫ q) Finset.univ coef _
          (fun v _ => hR₂ v lam (hreg₂ lam hlam v))
          (fun v _ => eisensteinSeries_leftRationalInvariant hL (hcut v.val v.property).1 hU
            r.isCompatible.levi lam) g
      have hk : hKQ.heightPower (-mu) g = ratio g * hLQ.heightPower (-mu) g := by
        simp only [hratio]
        rw [mul_assoc, mul_comm (hLQ.heightPower mu g), hLQ.heightPower_neg_mul mu g, mul_one]
      rw [hCT, hop g, hk, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hdiffeq]
    exact IsTranslationPolynomialSolution.mul_sum Finset.univ hρ coef
      (fun v _ => (hR₀ lam (hreg₀ lam hlam) v).2)

end Langlands.Global
