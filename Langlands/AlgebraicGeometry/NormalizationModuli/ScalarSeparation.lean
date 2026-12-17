import Langlands.AlgebraicGeometry.NormalizationModuli.DiscriminantIdeal
import Langlands.AlgebraicGeometry.NormalizationModuli.TraceBound
import Langlands.AlgebraicGeometry.FibreDenseOpen

/-! # Detecting the discriminant bound on a fibrewise dense open -/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

section Algebra

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]

/-- Equality can be tested after inverting each scalar in a given collection. -/
def SeparatingScalars (P : R → Prop) : Prop :=
  ∀ x y : R, (∀ r : R, P r → ∃ n : ℕ, r ^ n * x = r ^ n * y) → x = y

variable {P : R → Prop}

lemma SeparatingScalars.eq {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (h : SeparatingScalars P) (x y : M)
    (e : ∀ r : R, P r → ∃ n : ℕ, r ^ n • x = r ^ n • y) : x = y := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i, hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have he : i x = i y := by
    funext j
    apply h
    intro r hr
    obtain ⟨m, hm⟩ := e r hr
    refine ⟨m, ?_⟩
    have hm' := congrArg i hm
    rw [map_smul, map_smul] at hm'
    exact congrFun hm' j
  have ep := congrArg p he
  change (p ∘ₗ i) x = (p ∘ₗ i) y at ep
  rwa [hi] at ep

private lemma uniform_exponent {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (K : Submodule R M) (r : R) (h : ∀ c : M, ∃ m : ℕ, r ^ m • c ∈ K) :
    ∃ n : ℕ, ∀ c : M, r ^ n • c ∈ K := by
  classical
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose m hm using fun j => h (s j)
  let n := Finset.univ.sup m
  refine ⟨n, fun c => ?_⟩
  have hc : c ∈ Submodule.span R (Set.range s) := by rw [hs]; exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have hj : m j ≤ n := Finset.le_sup (f := m) (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hj, pow_add, mul_smul]
    exact K.smul_mem _ (hm j)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact K.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact K.smul_mem _ hx

variable [Algebra R B] [Algebra R C] [Module.Finite R C] [Module.Projective R C]

/-- A map that becomes bijective on a separating collection of principal
opens is injective and satisfies the discriminant bound. -/
theorem SeparatingScalars.discr_bound (h : SeparatingScalars P) (f : B →ₐ[R] C)
    {d : R} (hd : IsBasisDiscriminant (algebraMap R B) d)
    (hi : ∀ r, P r → ∀ x y, f x = f y → ∃ n : ℕ, r ^ n • x = r ^ n • y)
    (hs : ∀ r, P r → ∀ c : C, ∃ n : ℕ, r ^ n • c ∈ Set.range f) :
    Function.Injective f ∧ ∀ c : C, f (algebraMap R B d) * c ∈ Set.range f := by
  obtain ⟨n, b, rfl⟩ := hd.basis
  have : Module.Free R B := Module.Free.of_basis b
  have : Module.Finite R B := Module.Finite.of_basis b
  have hf : Function.Injective f := fun x y e => h.eq x y fun r hr => hi r hr x y e
  refine ⟨hf, discr_mul_mem_range b f hf ?_⟩
  intro x y he
  apply h.eq
  intro r hr
  obtain ⟨m, hm⟩ := uniform_exponent (LinearMap.range f.toLinearMap) r (hs r hr)
  exact ⟨m, he _ hm⟩

end Algebra

section Geometry

variable {X S : Scheme.{u}}

private lemma injective_restriction {V W : X.Opens} (e : W ≤ V) (hV : IsAffineOpen V)
    [IsSchemeTheoreticallyDominant (X.homOfLE e)] :
    Function.Injective (X.presheaf.map (homOfLE e).op) := by
  have : IsAffine V.toScheme := hV
  have hi : Function.Injective (X.homOfLE e).appTop.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have hk := (X.homOfLE e).ker_eq_bot
    rw [Scheme.ker_of_isAffine] at hk
    apply Scheme.IdealSheafData.equivOfIsAffine.symm.injective
    change _ = Scheme.IdealSheafData.equivOfIsAffine.symm (0 : Ideal Γ(V, ⊤))
    rw [map_zero]
    exact hk
  rw [Scheme.homOfLE_appTop] at hi
  have aux (V' W' : X.Opens) (ev : V' = V) (ew : W' = W) (e' : W' ≤ V')
      (h : Function.Injective (X.presheaf.map (homOfLE e').op).hom) :
      Function.Injective (X.presheaf.map (homOfLE e).op) := by
    subst V' W'
    exact h
  exact aux _ _ V.ι_image_top W.ι_image_top _ hi

/-- Principal opens inside a fibrewise dense open of a smooth scheme detect
equality on every affine chart, also over nonreduced bases. -/
theorem separatingScalars_of_dense {p : X ⟶ S} [Smooth p] {W : X.Opens}
    (h : FibreGenerizationDense p W) (V : X.affineOpens) :
    SeparatingScalars (fun r : Γ(X, V.1) => X.basicOpen r ≤ W) := by
  let e : V.1 ⊓ W ≤ V.1 := inf_le_left
  have hd : FibreGenerizationDense (V.1.ι ≫ p) (X.homOfLE e).opensRange := by
    rw [Scheme.opensRange_homOfLE]
    intro x
    obtain ⟨y, hy, he, hsp⟩ := h.preimage_flat V.1.ι x
    exact ⟨y, ⟨y.2, hy⟩, he, hsp⟩
  have := FibreGenerizationDense.schematicallyDominant _ _ hd
  intro a b hab
  apply injective_restriction e V.2
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  obtain ⟨r, hr, hxr⟩ := V.2.exists_basicOpen_le (V := W) ⟨x, hx.2⟩ hx.1
  obtain ⟨n, hn⟩ := hab r hr
  have hu := ((X.mem_basicOpen r x hx.1).mp hxr).pow n
  erw [X.presheaf.germ_res_apply (homOfLE e) x hx a, X.presheaf.germ_res_apply (homOfLE e) x hx b]
  have he := congrArg (X.presheaf.germ V.1 x hx.1) hn
  rw [map_mul, map_mul, map_pow] at he
  exact hu.mul_left_cancel he


end Geometry

end Langlands.AlgebraicGeometry.NormalizationModuli
