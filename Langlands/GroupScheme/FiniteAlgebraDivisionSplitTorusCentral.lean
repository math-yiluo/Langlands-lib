import Langlands.GroupScheme.FiniteAlgebraRightRegularWeights
import Langlands.GroupScheme.SplitComponent.AffineTargetBridge

/-! # Split tori in the unit group of a division algebra are central

Let `A` be a finite-dimensional algebra over a field `k` in which every nonzero element is a
unit. A homomorphism from a split torus to the unit group scheme `GL₁(A)` has a nonzero weight
vector `y ∈ A` for the inverse-right-regular representation. Over every commutative
`k`-algebra `S`, a torus point `g` satisfies `(1 ⊗ y) g⁻¹ = t^m (1 ⊗ y)` with `1 ⊗ y` a unit,
so `g⁻¹` is a scalar of `S` and `g` is central. Hence every split subtorus of `GL₁(A)` is
central, and a split component of `GL₁(A)` is a maximal split torus.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Matrix

namespace Langlands.GroupScheme.FiniteAlgebraUnits

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  {d : ℕ} (b : Module.Basis (Fin d) k A)

variable (I : Type u) [Fintype I] [DecidableEq I]
  (i : splitTorus (Spec (CommRingCat.of k)) I ⟶ groupScheme b)

/-- The universal coefficient element is an eigenvector for right
multiplication by the inverse of every torus point with coefficients in any
commutative algebra. -/
theorem torusCoefficientElement_eigen_affine (m : I → ℤ) (j : Fin d)
    (S : Type u) [CommRing S] [Algebra k S] (t : I → Sˣ) :
    ((1 : S) ⊗ₜ[k] torusCoefficientElement b I i m j) *
        ((affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) S)
          ((splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom))⁻¹ :
            (S ⊗[k] A)ˣ).val =
      (splitTorus.exponentValue I t (Multiplicative.ofAdd m) : S) •
        ((1 : S) ⊗ₜ[k] torusCoefficientElement b I i m j) := by
  let R := CommAlgCat.of (CommRingCat.of k) S
  let x := (splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom
  let y := torusCoefficientElement b I i m j
  let v := GeneralLinear.CocharacterDiagonal.coefficientColumn I
    ((rightRegularRepresentation b).restrict i) m j
  have hy : (b.baseChange S).equivFun ((1 : S) ⊗ₜ[k] y) =
      fun a => algebraMap k S (v a) := by
    funext a
    rw [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, mul_one]
    change algebraMap k S (b.equivFun y a) = algebraMap k S (v a)
    rw [equivFun_torusCoefficientElement]
  have hv := GeneralLinear.CocharacterDiagonal.coefficientColumn_weight I
    ((rightRegularRepresentation b).restrict i) t m j
  change
    (((rightRegularRepresentation b).restrict i).affineMatrix R
      ((splitTorus.algebraPointsEquiv I S).symm t) : Matrix (Fin d) (Fin d) S) *ᵥ
        (fun a => algebraMap k S (v a)) =
      (splitTorus.exponentValue I t (Multiplicative.ofAdd m) : S) •
        (fun a => algebraMap k S (v a)) at hv
  rw [MatrixRepresentation.affineMatrix_restrict] at hv
  rw [← hy] at hv
  change ((rightRegularRepresentation b).affineMatrix R x :
      Matrix (Fin d) (Fin d) S) *ᵥ (b.baseChange S).repr ((1 : S) ⊗ₜ[k] y) =
    (splitTorus.exponentValue I t (Multiplicative.ofAdd m) : S) •
      (b.baseChange S).equivFun ((1 : S) ⊗ₜ[k] y) at hv
  rw [affineMatrix_rightRegular_mulVec_repr] at hv
  apply (b.baseChange S).equivFun.injective
  rw [map_smul]
  exact hv

/-- Over a nontrivial algebra some universal coefficient element is nonzero. -/
theorem exists_torusCoefficientElement_ne_zero [Nontrivial A] :
    ∃ (m : I → ℤ) (j : Fin d), torusCoefficientElement b I i m j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let ρ := (rightRegularRepresentation b).restrict i
  have hbot : Submodule.span k (Set.range (fun q : (I → ℤ) × Fin d =>
      GeneralLinear.CocharacterDiagonal.coefficientColumn I ρ q.1 q.2)) = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    rintro _ ⟨q, rfl⟩
    change GeneralLinear.CocharacterDiagonal.coefficientColumn I
      ((rightRegularRepresentation b).restrict i) q.1 q.2 = 0
    rw [← equivFun_torusCoefficientElement b I i q.1 q.2, hcon q.1 q.2, map_zero]
  have htop := (GeneralLinear.CocharacterDiagonal.span_coefficientColumn I ρ).symm.trans hbot
  have : Subsingleton (Fin d → k) :=
    (Submodule.subsingleton_iff k).mp (subsingleton_iff_bot_eq_top.mp htop.symm)
  have : Subsingleton A := b.equivFun.toEquiv.subsingleton
  exact false_of_nontrivial_of_subsingleton A

/-- If every nonzero element of `A` is a unit, every point of a split torus in the unit
group of `A`, with coefficients in any commutative algebra, is central. -/
theorem commute_splitTorus_affinePoint [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (S : Type u) [CommRing S] [Algebra k S] (t : I → Sˣ) (w : (S ⊗[k] A)ˣ) :
    Commute (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) S)
      ((splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom)) w := by
  obtain ⟨m, j, hy⟩ := exists_torusCoefficientElement_ne_zero b I i
  set g := affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) S)
    ((splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom)
  set y := torusCoefficientElement b I i m j
  set c : S := (splitTorus.exponentValue I t (Multiplicative.ofAdd m) : S)
  have he := torusCoefficientElement_eigen_affine b I i m j S t
  change ((1 : S) ⊗ₜ[k] y) * (g⁻¹ : (S ⊗[k] A)ˣ).val = c • ((1 : S) ⊗ₜ[k] y) at he
  have hu : IsUnit ((1 : S) ⊗ₜ[k] y) :=
    (hdiv y hy).map (Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A)
  have hg : (g⁻¹ : (S ⊗[k] A)ˣ).val = algebraMap S (S ⊗[k] A) c := by
    apply hu.mul_left_cancel
    rw [he, Algebra.smul_def, Algebra.commutes]
  have hc : Commute g⁻¹ w := by
    apply Units.ext
    change (g⁻¹ : (S ⊗[k] A)ˣ).val * w.val = w.val * (g⁻¹ : (S ⊗[k] A)ˣ).val
    rw [hg, Algebra.commutes]
  simpa using hc.inv_left

omit [DecidableEq I] in
/-- If every nonzero element of `A` is a unit, every homomorphism from a split torus to the
unit group of `A` is central. -/
theorem isCentral_of_splitTorus [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    IsCentral i := by
  classical
  let R := CommRingCat.of k
  let e := SplitComponent.latticeCorep R (FreeAbelianGroup I)
  let φ := (SplitComponent.torusIso R I).hom ≫ i
  have hφ : IsCentral φ := by
    rw [← Corepresented.groupSchemeMap_pointsTrans e (corepresentableBy b) φ]
    apply Corepresented.isCentral_groupSchemeMap
    intro S x w
    rw [Corepresented.pointsTrans_app]
    let z := (Corepresented.affinePointsEquiv _ e S).symm x
    let t := splitTorus.algebraPointsEquiv I S (z ≫ (SplitComponent.torusIso R I).hom.hom.hom)
    have hz : z ≫ φ.hom.hom = (splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom := by
      rw [MulEquiv.symm_apply_apply]
      simp only [φ, Grp.comp_hom_hom, Category.assoc]
    change Commute (affinePointsEquiv b S (z ≫ φ.hom.hom)) w
    rw [hz]
    exact commute_splitTorus_affinePoint b I i hdiv S t w
  have := hφ.comp (SplitComponent.torusIso R I).inv
  simpa only [φ, Iso.inv_hom_id_assoc] using this

/-- If every nonzero element of `A` is a unit, every homomorphism from a split torus to the
unit group of `A` is central, whatever splitting the torus has. -/
theorem isCentral_of_isSplitTorus [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ groupScheme b)
    (hT : IsSplitTorus T.toGrp) : IsCentral j := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := hT
  let := Fintype.ofFinite J
  have h := (isCentral_of_splitTorus b J (e.inv ≫ j) hdiv).comp e.hom
  simpa only [Iso.hom_inv_id_assoc] using h

/-- If every nonzero element of `A` is a unit, a split component of the unit group of `A` is a
maximal split torus: every split subtorus is central, so the maximality condition of a split
component applies to every split subtorus. -/
theorem isMaximalSplitTorus_of_isSplitComponent [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : T.toGrp ⟶ groupScheme b}
    (hj : IsSplitComponent j) : IsMaximalSplitTorus j :=
  ⟨hj.1.1, fun _ j' hj' f hf =>
    hj.2 _ j' ⟨hj', isCentral_of_isSplitTorus b hdiv j' hj'.1⟩ f hf⟩

end Langlands.GroupScheme.FiniteAlgebraUnits
