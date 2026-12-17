import Langlands.Ngo.CameralFixedValues
import Langlands.Ngo.CameralJPointToral

/-! # The normalization of a comparison given by a fixed point

Let `a₀` be a point of the regular centralizer `J` over an algebra `O` of the invariant ring and
`u` a point of the fixed Weil restriction over `O` lifting the character values of the toral
part of `a₀`. A homomorphism `j` from `J` to the fixed Weil restriction whose value at every
point `a'` is the image of `u` under an algebra map carrying `a₀` to `a'` satisfies the
normalization `Cameral.IsComparison`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo.CameralValues

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

set_option hygiene false in
local notation "𝔅" => toralAlgebra k (characterLattice p.torus)
set_option hygiene false in
local notation "ℜ" => toralInvariants k p.rootDatum

attribute [local instance] smulCommClass_toralInvariants

variable {O : Type u} [CommRing O] [Algebra k O] [Algebra ℜ O] [IsScalarTower k ℜ O]
  {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

/-- **The normalization at a lift over a tower.** Under the hypotheses of
`isComparison_of_values`, for an algebra `A` over the invariant ring, a lift `x` with unit
discriminant and a conjugator `g` of the toral vector at `x` into the section, every point `a'`
of `J` over `A` is `g t g⁻¹` for a point `t` of the torus whose character values are the
evaluations at `x` of `j(a')`. -/
theorem comparison_at_of_values (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a₀ : Lie.AffinePoints (R := CommRingCat.of ℜ) (regularCentralizer b ε) O)
    (u : Cameral.fixedPoints k p.rootDatum (CommAlgCat.of (CommRingCat.of ℜ) O))
    (hu : ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (u.val lam : 𝔅 ⊗[ℜ] O) =
      (coverValues p ε O (Cameral.jPoint b ε O a₀) lam : Cover p O))
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed k p.rootDatum}
    (hj : ∀ (A : Type u) [CommRing A] [Algebra ℜ A]
      (a' : affinePoints (regularCentralizer b ε) (CommAlgCat.of (CommRingCat.of ℜ) A)),
      ∃ c : O →ₐ[ℜ] A, a' = Lie.affineMap (R := CommRingCat.of ℜ) (regularCentralizer b ε) c a₀ ∧
        j.app (CommAlgCat.of (CommRingCat.of ℜ) A) a' =
          (Cameral.fixed k p.rootDatum).map (CommAlgCat.ofHom c) u)
    {A : Type u} [CommRing A] [Algebra k A] [Algebra ℜ A] [IsScalarTower k ℜ A]
    (x : 𝔅 →ₐ[ℜ] A) (hx : IsUnit (algebraMap ℜ A (rootDiscriminant k p.rootDatum)))
    (ξ : lieKernel p.torus.toGrp A) (hξ : IsToralTangent ξ (x.restrictScalars k))
    (g : Lie.AffinePoints G A)
    (hg : Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k ℜ A)).op ≫ ε)
    (a' : affinePoints (regularCentralizer b ε) (CommAlgCat.of (CommRingCat.of ℜ) A)) :
    ∃ t : Lie.AffinePoints p.torus.toGrp A,
      (a' ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom =
          (g * (t ≫ p.inclusion.hom.hom) * g⁻¹).left ∧
      ∀ lam : characterLattice p.torus,
        Cameral.evalPoint p.rootDatum x (j.app (CommAlgCat.of (CommRingCat.of ℜ) A) a')
          (.ofAdd lam) = SplitCharacterPoint.value lam t := by
  have hx' : IsUnit (x (rootDiscriminant k p.rootDatum).val) := by
    have e := x.commutes (rootDiscriminant k p.rootDatum)
    rw [← e] at hx
    exact hx
  have hs : (x.restrictScalars k).comp (ℜ).val = IsScalarTower.toAlgHom k ℜ A := by
    ext r
    exact x.commutes r
  have hg' : Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
      sectionValue p ε (x.restrictScalars k) := by
    rw [sectionValue, hs]
    exact hg
  obtain ⟨c, hac, hjc⟩ := hj A a'
  obtain ⟨t, h1, h2⟩ := exists_conj_value hc hb hχ hε a₀ u hu x hx' ξ hξ g hg' c
  rw [← hac] at h1
  refine ⟨t, (jPoint_left_toralBase b ε a').trans (congrArg (fun z => z.left) h1),
    fun lam => Units.ext ?_⟩
  have e2 : (((j.app (CommAlgCat.of (CommRingCat.of ℜ) A) a').val (.ofAdd lam) :
      𝔅 ⊗[ℜ] A)) = Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) c (u.val (.ofAdd lam)) :=
    (congrArg (fun z : Cameral.fixedPoints k p.rootDatum (CommAlgCat.of (CommRingCat.of ℜ) A) =>
      (z.val (.ofAdd lam) : 𝔅 ⊗[ℜ] A)) hjc).trans (fixed_map_val c u _)
  exact (congrArg (Cameral.evalAt p.rootDatum x) e2).trans (h2 lam)

-- The algebra structure is inlined (`letI`), as in the statement of `Cameral.IsComparison`;
-- a `let`-bound instance makes the kernel check of the final term time out.
set_option linter.style.haveILetI false in
/-- **Normalization from the values.** With `a₀`, `u` as in `exists_conj_value`, a comparison
`j` whose value at every point `a'` of the regular centralizer is the image of `u` under an
algebra map `c : O → A` carrying `a₀` to `a'` satisfies `IsComparison`. -/
theorem isComparison_of_values (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a₀ : Lie.AffinePoints (R := CommRingCat.of ℜ) (regularCentralizer b ε) O)
    (u : Cameral.fixedPoints k p.rootDatum (CommAlgCat.of (CommRingCat.of ℜ) O))
    (hu : ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (u.val lam : 𝔅 ⊗[ℜ] O) =
      (coverValues p ε O (Cameral.jPoint b ε O a₀) lam : Cover p O))
    {j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed k p.rootDatum}
    (hj : ∀ (A : Type u) [CommRing A] [Algebra ℜ A]
      (a' : affinePoints (regularCentralizer b ε) (CommAlgCat.of (CommRingCat.of ℜ) A)),
      ∃ c : O →ₐ[ℜ] A, a' = Lie.affineMap (R := CommRingCat.of ℜ) (regularCentralizer b ε) c a₀ ∧
        j.app (CommAlgCat.of (CommRingCat.of ℜ) A) a' =
          (Cameral.fixed k p.rootDatum).map (CommAlgCat.ofHom c) u) :
    Cameral.IsComparison p b ε j := by
  intro A _ _ y hy ξ hξ g hg a'
  letI := (y.comp (ℜ).val).toRingHom.toAlgebra
  haveI : IsScalarTower k ℜ A :=
    IsScalarTower.of_algebraMap_eq fun r => ((y.comp (ℜ).val).commutes r).symm
  exact comparison_at_of_values hc hb hχ hε a₀ u hu hj
    { y.toRingHom with commutes' := fun _ => rfl } hy ξ hξ g hg a'

end Langlands.Ngo.CameralValues
