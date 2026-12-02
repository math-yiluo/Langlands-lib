import WeilConjectures.AlgebraicGeometry.Hilbert.CurvePower

/-! # Coordinates on fibre powers

For a morphism `f : X ⟶ S`, the fibre power `X^d = X ×_S ⋯ ×_S X` of the `weil-conjectures`
package (`AlgebraicGeometry.fiberPower`) is built recursively as `X^{d+1} = X^d ×_S X`. This
module provides its coordinate projections `X^d ⟶ X`, the morphism `T ⟶ X^d` with prescribed
coordinates, the description of the divisor `AlgebraicGeometry.fiberPowerGraphSum` as the product
of the ideal sheaves of the graphs of the coordinates, and, for a smooth geometrically integral
`k`-scheme of finite type, integrality of `X^d`. -/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

section FiberPower

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The `i`-th coordinate projection `X^d ⟶ X` of the fibre power. The last coordinate of
`X^{d+1} = X^d ×_S X` is the second projection. The earlier ones are the coordinates of `X^d`
composed with the first projection. -/
noncomputable def fiberPowerProj : ∀ d : ℕ, Fin d → ((fiberPower f d).left ⟶ X)
  | 0 => Fin.elim0
  | d + 1 => Fin.lastCases (fiberPowerSnd f d)
      (fun i ↦ (fiberPowerFst f d).left ≫ fiberPowerProj d i)

@[simp]
lemma fiberPowerProj_last (d : ℕ) :
    fiberPowerProj f (d + 1) (Fin.last d) = fiberPowerSnd f d := by
  simp [fiberPowerProj]

@[simp]
lemma fiberPowerProj_castSucc (d : ℕ) (i : Fin d) :
    fiberPowerProj f (d + 1) i.castSucc = (fiberPowerFst f d).left ≫ fiberPowerProj f d i := by
  simp [fiberPowerProj]

@[reassoc (attr := simp)]
lemma fiberPowerProj_comp (d : ℕ) (i : Fin d) :
    fiberPowerProj f d i ≫ f = (fiberPower f d).hom := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    induction i using Fin.lastCases with
    | last => rw [fiberPowerProj_last]; rfl
    | cast i => rw [fiberPowerProj_castSucc, Category.assoc, ih, Over.w]

/-- The `T`-point of the fibre power `X^d` with prescribed coordinates `x i : T ⟶ X`. -/
noncomputable def fiberPowerTuple : ∀ (d : ℕ) {T : Over S} (x : Fin d → (T.left ⟶ X)),
    (∀ i, x i ≫ f = T.hom) → (T ⟶ fiberPower f d)
  | 0, T, _, _ => Over.homMk T.hom (Category.comp_id T.hom)
  | d + 1, T, x, hx =>
    Over.homMk (pullback.lift (fiberPowerTuple d (fun i ↦ x i.castSucc) (fun i ↦ hx _)).left
      (x (Fin.last d)) (by rw [Over.w, hx]))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ f = T.hom
        rw [pullback.lift_snd_assoc, hx])

@[reassoc (attr := simp)]
lemma fiberPowerTuple_proj (d : ℕ) {T : Over S} (x : Fin d → (T.left ⟶ X))
    (hx : ∀ i, x i ≫ f = T.hom) (i : Fin d) :
    (fiberPowerTuple f d x hx).left ≫ fiberPowerProj f d i = x i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [fiberPowerProj_last]
      exact pullback.lift_snd _ _ _
    | cast i =>
      rw [fiberPowerProj_castSucc]
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc, ih]

/-- Morphisms into the fibre power with the same coordinates are equal. -/
lemma fiberPower_hom_ext {d : ℕ} {T : Over S} {p q : T ⟶ fiberPower f d}
    (h : ∀ i, p.left ≫ fiberPowerProj f d i = q.left ≫ fiberPowerProj f d i) : p = q := by
  induction d with
  | zero =>
    ext
    exact (Over.w p).trans (Over.w q).symm
  | succ d ih =>
    have h₁ : p ≫ fiberPowerFst f d = q ≫ fiberPowerFst f d := ih fun i ↦ by
      simpa using h i.castSucc
    ext
    apply pullback.hom_ext
    · exact congrArg CommaMorphism.left h₁
    · have := h (Fin.last d)
      rw [fiberPowerProj_last] at this
      exact this

/-- The ideal sheaf `AlgebraicGeometry.fiberPowerGraphSum f p` of a `T`-point `p` of `X^d`
is the product of the ideal sheaves of the graphs `⟨pᵢ, 𝟙⟩ : T ⟶ X ×_S T` of its
coordinates `pᵢ`. -/
lemma fiberPowerGraphSum_eq_prod {d : ℕ} {T : Over S} (p : T ⟶ fiberPower f d) :
    fiberPowerGraphSum f p = ∏ i, (pullback.lift (p.left ≫ fiberPowerProj f d i) (𝟙 T.left)
      (by simp [Over.w p]) : T.left ⟶ pullback f T.hom).ker := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]
    change fiberPowerGraphSum f (p ≫ fiberPowerFst f d) * _ = _
    rw [ih]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2
      simp
    · congr 2
      simp

end FiberPower

section Field

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

instance locallyOfFiniteType_fiberPower [LocallyOfFiniteType c] (d : ℕ) :
    LocallyOfFiniteType (fiberPower c d).hom := by
  induction d with
  | zero => change LocallyOfFiniteType (𝟙 _); infer_instance
  | succ d ih => change LocallyOfFiniteType (pullback.snd (fiberPower c d).hom c ≫ c); infer_instance

instance isLocallyNoetherian_fiberPower [LocallyOfFiniteType c] (d : ℕ) :
    IsLocallyNoetherian (fiberPower c d).left :=
  LocallyOfFiniteType.isLocallyNoetherian (fiberPower c d).hom

/-- The fibre powers of a geometrically integral flat `k`-scheme locally of finite presentation
are integral. -/
instance isIntegral_fiberPower [GeometricallyIntegral c] [Flat c] [LocallyOfFinitePresentation c]
    (d : ℕ) : IsIntegral (fiberPower c d).left := by
  induction d with
  | zero => change IsIntegral (Spec (.of k)); infer_instance
  | succ d ih => change IsIntegral (pullback (fiberPower c d).hom c); infer_instance

end Field

end Langlands.AbelianScheme
