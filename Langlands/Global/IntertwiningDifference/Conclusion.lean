import Langlands.Global.IntertwiningDifference.TranslationTransfer
import Langlands.Global.IntertwiningDifference.ConstantTermConjugation
import Langlands.Global.AdelicIntertwiningDifferenceStatement
import Langlands.Global.AdelicIntertwiningConjugateTarget
import Langlands.Global.AdelicEisensteinConjugateParabolicHeight

/-! # The conclusion of the difference statement for one set of data, and its transport -/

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
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {a : A.toGrp ⟶ M}

/-- The conclusion of `IntertwiningConstantTermDifferenceStatement` for one set of data: a point
`t`, a polynomial `f` and finitely many root functions, differentiable in every linear coordinate
system and with no `root j λ₀` a root of `f` at some parameter `λ₀`, such that for some `R₀` and
every `R₀`-regular `λ`, `f` in left translation by `t` annihilates `M(w, λ)φ` and
`∏ (X - root j λ)` annihilates `m_Q^{-wλ} C_Q E(φ, λ) - M(w, λ)φ`. -/
def DifferenceConclusion (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iU : U ⟶ P) (iV : V ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) (φ : AdelicGroupPoints F G → ℂ) : Prop :=
  ∃ (t : AdelicGroupPoints F G) (f : ℂ[X]) (k : ℕ)
    (root : Fin k → ComplexCharacterParameter F P → ℂ),
    (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      Differentiable ℂ (root j ∘ e)) ∧
    (∃ lam₀ : ComplexCharacterParameter F P, ∀ j, f.eval (root j lam₀) ≠ 0) ∧
    ∃ R₀ : ℝ, ∀ lam : ComplexCharacterParameter F P, r.IsRegularParameter hA hT R₀ lam →
      IsTranslationPolynomialSolution t f
          (hK.intertwiningOperator hK' iU l iV c π' w φ lam) ∧
        IsTranslationPolynomialSolution t (∏ j, (X - C (root j lam)))
          (fun x => hK'.heightPower (-weylParameter l c π' lam) x *
              subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries φ lam) x -
            hK.intertwiningOperator hK' iU l iV c π' w φ lam x)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
/-- Transport of the conclusion along a rational conjugation `s` of the target parabolic, with
the representative `s w`. Let `iV` be a geometric unipotent radical, let `q ≫ Int(s)` and
`iV ≫ q ≫ Int(s)` be closed immersions, and let `K` have Iwasawa coverage for `P`, `Q` and
`q ≫ Int(s)` (written `s Q s⁻¹`). Assume that `E(φ, λ)` is left `G(F)`-invariant (`hE`), that the
operator for `s Q s⁻¹` and `s w` at `s g` is the one for `Q` and `w` at `g` times the target height
power `m_{sQs⁻¹}(s)^{-wλ}` (`hop`), and that
`m_{sQs⁻¹}(s g)^{μ} = m_Q(g)^{μ} m_{sQs⁻¹}(s)^{μ}` (`hheight`). Then the conclusion for `s Q s⁻¹`
and `s w` implies the conclusion for `Q` and `w`. -/
theorem DifferenceConclusion.of_conjugate_target (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iU : U ⟶ P} {iV : V ⟶ Q}
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    {π' : Q ⟶ M'} {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    [IsClosedImmersion (q ≫ (G.innerIso s).hom).hom.hom.left]
    [IsClosedImmersion (iV ≫ q ≫ (G.innerIso s).hom).hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
    (hK' : IsIwasawaCompact q K) (hKs : IsIwasawaCompact (q ≫ (G.innerIso s).hom) K)
    {φ : AdelicGroupPoints F G → ℂ}
    (hE : ∀ lam, ∀ z ∈ rationalSubgroup F G, ∀ x,
      hK.eisensteinSeries φ lam (z * x) = hK.eisensteinSeries φ lam x)
    (hop : ∀ lam g,
      hK.intertwiningOperator hKs iU l iV c π' (s * w) φ lam (innerAdelicPoint F G s * g) =
        hKs.heightPower (-weylParameter l c π' lam) (innerAdelicPoint F G s) *
          hK.intertwiningOperator hK' iU l iV c π' w φ lam g)
    (hheight : ∀ (mu : ComplexCharacterParameter F Q) g,
      hKs.heightPower mu (innerAdelicPoint F G s * g) =
        hK'.heightPower mu g * hKs.heightPower mu (innerAdelicPoint F G s))
    (h : DifferenceConclusion r hA hT (q ≫ (G.innerIso s).hom) iU iV π' (s * w) c hK hKs φ) :
    DifferenceConclusion r hA hT q iU iV π' w c hK hK' φ := by
  obtain ⟨t₁, f, k, root, hdiff, hsep, R, hR⟩ := h
  set S := innerAdelicPoint F G s with hS
  refine ⟨S⁻¹ * t₁ * S, f, k, root, hdiff, hsep, R, fun lam hlam => ⟨?_, ?_⟩⟩
  · set κ := hKs.heightPower (-weylParameter l c π' lam) S with hκ
    have hκ0 : κ ≠ 0 := Complex.exp_ne_zero _
    refine IsTranslationPolynomialSolution.of_left_mul κ⁻¹ (fun g => ?_) (hR lam hlam).1
    rw [hop, ← mul_assoc, inv_mul_cancel₀ hκ0, one_mul]
  · set κ := hKs.heightPower (-weylParameter l c π' lam) S with hκ
    have hκ0 : κ ≠ 0 := Complex.exp_ne_zero _
    refine IsTranslationPolynomialSolution.of_left_mul κ⁻¹ (fun g => ?_) (hR lam hlam).2
    have hrad := hV.1
    have : IsClosedImmersion ((iV ≫ q) ≫ (G.innerIso s).hom).hom.hom.left := by
      rw [Category.assoc]
      infer_instance
    have : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
        (SubgroupFunctor.range ((iV ≫ q) ≫ (G.innerIso s).hom))) :=
      AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F
        ((iV ≫ q) ≫ (G.innerIso s).hom) hrad.smooth hrad.connectedSpace hrad.isUnipotent
    have hCT : subgroupConstantTerm F (iV ≫ q ≫ (G.innerIso s).hom)
        (hK.eisensteinSeries φ lam) (S * g) =
          subgroupConstantTerm F (iV ≫ q) (hK.eisensteinSeries φ lam) g := by
      rw [← subgroupConstantTerm_comp_innerIso (iV ≫ q) s _ (hE lam) g]
      exact subgroupConstantTerm_eq_of_range_eq _ _ (by rw [Category.assoc]) _ _
    rw [hop, hheight, hCT]
    field_simp
    ring

end Langlands.Global
