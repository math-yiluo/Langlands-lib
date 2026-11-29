import Langlands.Global.IntertwiningDifference.Roots
import Langlands.Global.AdelicIntertwiningAutomorphyReduction
import Langlands.Global.IntertwiningDifference.Summation
import Langlands.Global.IntertwiningDifference.RationalLevi
import Langlands.Global.EisensteinConstantTerm.Points

/-! # Annihilation of one term of the constant-term formula -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G Q M' V P₁ U₁ M₁ Q₁ V₁ M₁' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine V₁.X.left] [IsAffineHom V₁.X.hom] [LocallyOfFiniteType V₁.X.hom]
  [IsAffine P₁.X.left]

/-- The twisted constant-term summand `g ↦ χ(g) ∑'_c ∫ ψ_λ(w⁻¹ v γ_c g) dv`, with `c` running
over the right cosets of `Q₁(F) ∩ Q(F)` in `Q(F)` and `γ_c` their chosen representatives, is
annihilated by `∏_{r ∈ roots D} (T_t - κ x^λ h r)` when the intertwining integrand is integrable
and the coset sum is summable for every `g` at the chosen parameter `λ`.
Here `M' × V → Q` is an isomorphism with the image of `V` normal, `(w, c)` is a Weyl conjugation
from `(P₁, M₁)` to `(Q₁, M₁')`, the images of `U₁` in `P₁` and of `V₁` in `Q₁` are normal, `U₁` is
unipotent and closed in `G`, `V₁` is smooth, connected and unipotent, and `V(𝔸) ⊆ V₁(𝔸)`. The
point `t` is the common image of `m ∈ M₁'(𝔸)` and `m₀ ∈ M'(𝔸)` and commutes with the image of
`M'(𝔸)`; `x = l₁(c(m))`, with image `w⁻¹ t w` in `G(𝔸)`; `K` has Iwasawa coverage for `P₁`; and
`D ≠ 0` annihilates the continuous, left `U₁(𝔸)`-invariant `ψ` under translation by the image of
`x`. The factor `χ` satisfies `χ(tᵏ g) = hᵏ χ(g)` with `h ≠ 0`, and `κ ≠ 0` depends only on the
group data and `m`. -/
theorem exists_aeval_term_eq_zero
    {q : Q ⟶ G} {l' : M' ⟶ Q} {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left]
    (hmulQ : IsIso (subgroupMultiplication l' iV)) (hVQ : (SubgroupFunctor.range iV).IsNormal)
    {p₁ : P₁ ⟶ G} [IsClosedImmersion p₁.hom.hom.left] {iU₁ : U₁ ⟶ P₁} {l₁ : M₁ ⟶ P₁}
    {q₁ : Q₁ ⟶ G} {iV₁ : V₁ ⟶ Q₁} {l₁' : M₁' ⟶ Q₁} [IsClosedImmersion (iV₁ ≫ q₁).hom.hom.left]
    {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M₁' ⟶ M₁}
    (hw : IsWeylConjugation p₁ l₁ q₁ l₁' w c)
    (hU₁ : (SubgroupFunctor.range iU₁).IsNormal) (hV₁ : (SubgroupFunctor.range iV₁).IsNormal)
    (hi : IsClosedSubgroup (iU₁ ≫ p₁)) (hVs : Smooth V₁.X.hom) (hVc : ConnectedSpace V₁.X.left)
    (hVu : IsUnipotent V₁) (hUu : IsUnipotent U₁)
    (hVV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) ≤
      AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV₁ ≫ q₁)))
    (m : AdelicGroupPoints F M₁') (m₀ : AdelicGroupPoints F M')
    (hm : map F Q₁ G q₁ (map F M₁' Q₁ l₁' m) = map F Q G q (map F M' Q l' m₀))
    (hcent : ∀ y : AdelicGroupPoints F M',
      map F Q G q (map F M' Q l' m₀) * map F Q G q (map F M' Q l' y) =
        map F Q G q (map F M' Q l' y) * map F Q G q (map F M' Q l' m₀)) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p₁ K)
        (ψ : AdelicGroupPoints F G → ℂ), Continuous ψ →
        IsLeftInvariantUnder F G (parabolicUnipotentImage F p₁ iU₁) ψ →
        ∀ (D : ℂ[X]), D ≠ 0 → IsTranslationPolynomialSolution
            (map F P₁ G p₁ (map F M₁ P₁ l₁ (map F M₁' M₁ c m))) D ψ →
        ∀ (lam : ComplexCharacterParameter F P₁) (χ : AdelicGroupPoints F G → ℂ) (h : ℂ),
          h ≠ 0 → (∀ (k : ℕ) g, χ ((map F Q G q (map F M' Q l' m₀)) ^ k * g) = h ^ k * χ g) →
          (∀ g, Integrable (hK.intertwiningIntegrand iU₁ (iV₁ ≫ q₁) w ψ lam g)
            (intertwiningMeasure F p₁ iU₁ (iV₁ ≫ q₁) (innerAdelicPoint F G w))) →
          (∀ g, Summable fun c : RelativeRationalCosets F q₁ q =>
            hK.intertwiningIntegral iU₁ (iV₁ ≫ q₁) w ψ lam
              (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)) →
          aeval (leftTranslationEnd (map F Q G q (map F M' Q l' m₀)))
              (D.roots.map fun r => X - C (κ *
                parameterPower F P₁ lam (map F M₁ P₁ l₁ (map F M₁' M₁ c m)) * h * r)).prod
              (fun g => χ g * ∑' c : RelativeRationalCosets F q₁ q,
                hK.intertwiningIntegral iU₁ (iV₁ ≫ q₁) w ψ lam
                  (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * g)) = 0 := by
  obtain ⟨κ, hκ, hT⟩ := IsIwasawaCompact.exists_aeval_intertwiningIntegral_eq_zero iU₁ iV₁ hw
    hU₁ hV₁ hi hVs hVc hVu hUu m
  refine ⟨κ, hκ, fun K hK ψ hψc hψ D hD0 hD lam χ h hh hχ hint hsum => ?_⟩
  set t := map F Q G q (map F M' Q l' m₀) with ht
  set x := map F M₁ P₁ l₁ (map F M₁' M₁ c m) with hx
  set I := fun g => hK.intertwiningIntegral iU₁ (iV₁ ≫ q₁) w ψ lam g with hI
  have hIzero := hT K hK ψ hψc hψ D hD lam hint
  rw [hm] at hIzero
  -- the radical `V(𝔸)` of `Q` leaves `I` invariant
  let Vsub := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
  have hIinv : ∀ v ∈ Vsub, ∀ z, I (v * z) = I z := fun v hv z =>
    hK.intertwiningIntegral_radical_mul iU₁ (iV₁ ≫ q₁) w hVs hVc hVu hUu hψ lam
      ⟨v, hVV hv⟩ z
  -- points of `Q(F)` pass through the powers of `t`
  have hcomm : ∀ (c : RelativeRationalCosets F q₁ q) (k : ℕ) (z : AdelicGroupPoints F G),
      I (((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * t ^ k * z) =
        I (t ^ k * ((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G) * z) := by
    intro c k z
    obtain ⟨mq, ⟨y, rfl⟩, v, hv, hmv⟩ := exists_rationalImage_levi_mul_radical l' iV hmulQ
      (Quotient.out c).property
    have hvV : v ∈ Vsub := by
      obtain ⟨n, rfl⟩ := hv
      exact ⟨_, rfl⟩
    have hnorm : ∀ (a : AdelicGroupPoints F Q), ∀ x ∈ Vsub,
        map F Q G q a * x * (map F Q G q a)⁻¹ ∈ Vsub :=
      fun a x hx => conj_mem_adelicPoints_range q iV hVQ a hx
    have hmq : ∀ x ∈ Vsub, map F M' G (l' ≫ q) (rational F M' y) * x *
        (map F M' G (l' ≫ q) (rational F M' y))⁻¹ ∈ Vsub := by
      intro x hx
      rw [map_comp_apply_of_hom]
      exact hnorm _ x hx
    have hmt : map F M' G (l' ≫ q) (rational F M' y) * t =
        t * map F M' G (l' ≫ q) (rational F M' y) := by
      rw [map_comp_apply_of_hom, ht]
      exact (hcent _).symm
    rw [hmv]
    exact apply_mul_pow_mul_eq_of_leftInvariant hIinv hvV hmq
      (fun x hx => hnorm _ x hx) hmt k z
  have hterm := aeval_leftTranslationEnd_tsum_eq_zero t _ hIzero
    (fun c : RelativeRationalCosets F q₁ q =>
      ((Quotient.out c : rationalImage F q) : AdelicGroupPoints F G)) hcomm hsum
  have htw := aeval_comp_leftTranslationEnd_mul_eq_zero t D hh hχ hterm
  have hb : κ * parameterPower F P₁ lam x * h ≠ 0 :=
    mul_ne_zero (mul_ne_zero hκ (Complex.exp_ne_zero _)) hh
  have := aeval_prod_roots_eq_zero_of_comp t hD0 hb htw
  simpa only [mul_assoc] using this

end Langlands.Global.AdelicGroupPoints
