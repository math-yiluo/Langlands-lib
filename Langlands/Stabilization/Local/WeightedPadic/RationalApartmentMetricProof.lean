import Langlands.Stabilization.Local.WeightedPadic.RationalApartmentMetric
import Langlands.Endoscopy.SimultaneousTransfer.RowCoverage
import Langlands.Endoscopy.Weighted.TwistedCocharacterFormProof
import Langlands.Endoscopy.Weighted.CentralizerArrangementReduction
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.RootSupportFiniteness

/-! # An invariant metric from cocharacter weights over a geometric outer period -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace GroupScheme.CocharacterWeight
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted GMFamily

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace RationalApartmentMetric

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem periodic {N : ℕ} (ρ : MatrixRepresentation G (Fin N))
    (θ : Aut G) {m : ℕ} (hm : GeometricallyInner ((θ ^ m).asIso))
    (c : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    orbitWeight ρ θ m (c ≫ θ.asIso.hom) = orbitWeight ρ θ m c := by
  obtain ⟨g, hg⟩ := hm
  have he : weightPolynomial ρ (c ≫ (θ ^ m).asIso.hom) = weightPolynomial ρ c := by
    have he' := weightPolynomial_eq_of_conj (AlgebraicClosure F) ρ (θ ^ m).asIso.hom (𝟙 G)
      (exists_conj_of_baseChange (toAlgebraicClosure F) _ _ g (by
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        exact congrArg Iso.hom hg) _) c
    rwa [Category.comp_id] at he'
  unfold orbitWeight
  have hf (j : ℕ) : weightPolynomial ρ ((c ≫ θ.asIso.hom) ≫ (θ ^ j).asIso.hom) =
      weightPolynomial ρ (c ≫ (θ ^ (j + 1)).asIso.hom) := by
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  rw [Finset.sum_congr rfl fun j _ => hf j]
  have h := (Finset.sum_range_succ' (fun j => weightPolynomial ρ (c ≫ (θ ^ j).asIso.hom)) m).symm.trans
    (Finset.sum_range_succ (fun j => weightPolynomial ρ (c ≫ (θ ^ j).asIso.hom)) m)
  rw [he, pow_zero, Aut.one_asIso, Iso.refl_hom, Category.comp_id] at h
  exact add_right_cancel h

private theorem coordinates {U : Type u} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (β : LinearMap.BilinForm ℝ U) (hs : β.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < β x x) :
    ∃ (n : ℕ) (e : U ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)), ∀ x y, ⟪e x, e y⟫ = β x y := by
  obtain ⟨n, f, hf⟩ := Langlands.LinearAlgebra.exists_linearMap_euclidean_inner_eq.{u,0} β hs hp
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    by_contra hn
    have h := hp x hn
    rw [← hf, hx, inner_zero_left] at h
    exact lt_irrefl _ h
  let a := LinearEquiv.ofInjective f hi
  let b := (stdOrthonormalBasis ℝ (LinearMap.range f)).repr
  refine ⟨_, a.trans b.toLinearEquiv, fun x y => ?_⟩
  change ⟪b (a x), b (a y)⟫ = _
  rw [b.inner_map_map]
  exact hf x y

private theorem form {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (θ : G ≅ G) (Q : ((Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) → ℝ)
    (hc : ∀ (z : rationalPoints G) c, Q (c ≫ (G.innerIso z).hom) = Q c)
    (ht : ∀ c, Q (c ≫ θ.hom) = Q c)
    (β : LinearMap.BilinForm ℝ (V T)) (hs : β.IsSymm)
    (hb : ∀ ν : cocharacterLattice T, β (1 ⊗ₜ ν) (1 ⊗ₜ ν) = Q (CommGroupScheme.groupHom ν ≫ i))
    (s : T ≅ T) (δ : G ≅ G) (hδ : δ = θ ∨ δ = Iso.refl G)
    (z : rationalPoints G) (hz : CommGroupScheme.groupHom s.hom ≫ i = i ≫ δ.hom ≫ (G.innerIso z).hom)
    (x y : V T) : β (cocharacterRealCongr s x) (cocharacterRealCongr s y) = β x y := by
  let f := (cocharacterRealCongr s).toLinearMap
  have he : β.compl₁₂ f f = β := by
    refine bilinForm_eq_of_tmul (fun x y => hs.eq _ _) hs.eq (fun ν => ?_)
    change β (1 ⊗ₜ (ν ≫ s.hom)) (1 ⊗ₜ (ν ≫ s.hom)) = _
    rw [hb, hb, groupHom_comp_assoc, hz, ← Category.assoc, ← Category.assoc, hc]
    rcases hδ with rfl | rfl
    · exact ht _
    · rw [Iso.refl_hom, Category.comp_id]
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

end RationalApartmentMetric

open RationalApartmentMetric in
theorem rationalApartmentMetric : RationalApartmentMetricStatement.{u} := by
  intro F _ _ G _ hft θ hG hθ T i hi
  have := hi.isSplitSubtorus.mono
  have hT := hi.isSplitSubtorus.1
  have := hT.finite_realCocharacterSpace
  obtain ⟨m, hm, hm'⟩ := hθ.inner_power
  let a : Aut G := Aut.of θ
  have hpow (j : ℕ) : (a ^ j).asIso = (fun e : G ≅ G => e ≪≫ θ)^[j] (Iso.refl _) := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih => rw [pow_succ', Aut.mul_asIso, ih, Function.iterate_succ_apply']
  have hinner : GeometricallyInner (a ^ m).asIso := by rw [hpow]; exact hm'
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance hft
  let Q := fun c => intPart (sqWeight (orbitWeight ρ a m c))
  have hc (g : rationalPoints G) c : Q (c ≫ (G.innerIso g).hom) = Q c := by
    simp only [Q, orbitWeight_innerIso]
  have ht (c) : Q (c ≫ θ.hom) = Q c := congrArg (fun x => intPart (sqWeight x)) (periodic ρ a hinner c)
  obtain ⟨β, hs, hp, hb⟩ := exists_bilinForm ρ hρ a hm T i hT inferInstance
  obtain ⟨n, e, he⟩ := coordinates β hs hp
  obtain ⟨D, _⟩ := relativeRootReflectionExistence F G hG T i hi
  have hw (w : normalizerPoints i) (x y) :
      ⟪e (normalizerAction i w x), e (normalizerAction i w y)⟫ = ⟪e x, e y⟫ := by
    rw [he, he]
    exact bilinForm_normalizerAction (𝟙 G) Q hc hs.eq
      (fun ν => by rw [Category.comp_id]; exact hb ν) w x y
  let fin := hT.finite_relativeRoots i
  let r := charVector e.toLinearMap e.injective
  refine ⟨n, ⟨⟨e, fin.toFinset.image r, isRootSet_charVectors e.injective hT fin D hw,
    fun v => ?_, fun s δ hδ z hz x y => ?_⟩⟩⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨χ, hχ, rfl⟩
      exact ⟨χ, fin.mem_toFinset.mp hχ, inner_charVector e.toLinearMap e.injective χ⟩
    · rintro ⟨χ, hχ, hv⟩
      refine ⟨χ, fin.mem_toFinset.mpr hχ, ext_inner_right ℝ fun w => ?_⟩
      obtain ⟨x, rfl⟩ := e.surjective w
      exact (inner_charVector e.toLinearMap e.injective χ x).trans (hv x).symm
  · rw [he, he]
    exact form i θ Q hc ht β hs hb s δ hδ z hz x y

#check rationalApartmentMetric

end Langlands.Stabilization.Local.WeightedPadic
