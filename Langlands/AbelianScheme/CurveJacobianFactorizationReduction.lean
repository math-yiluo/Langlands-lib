import Langlands.AbelianScheme.CurveJacobianFactorizationStatement
import Langlands.AbelianScheme.CurveHilbertDifferenceSumStatement
import Langlands.AbelianScheme.CurveHilbertLinearEquivalenceStatement
import Langlands.AbelianScheme.CurveAbelDifferenceQuotientStatement
import Langlands.AbelianScheme.FieldPointedMorphismRigidityProof

/-! # Factorization through the Jacobian from sum maps on Hilbert schemes of points -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace CurveJacobianFactorization

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- The ideal sheaf of the graph of a `T`-point of `C` is a point of `Hilb^1_{C/k}(T)`. -/
theorem isHilbertSubscheme_curveGraphDivisor [IsSeparated c] {T : Over (Spec (.of k))}
    (x : T.left ⟶ C) (hx : x ≫ c = T.hom) :
    IsHilbertSubscheme c 1 T (curveGraphDivisor c x hx).1 :=
  isHilbertSubscheme_ker_lift_id c x hx

/-- The product of the ideal sheaves of the graphs of `d` points `xᵢ : T ⟶ C` is a point of
`Hilb^d_{C/k}(T)`: the divisor `Σᵢ [xᵢ]`. -/
theorem isHilbertSubscheme_prod [SmoothOfRelativeDimension 1 c] [IsSeparated c]
    {T : Over (Spec (.of k))} :
    ∀ {d : ℕ} (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom),
      IsHilbertSubscheme c d T (∏ i, (curveGraphDivisor c (x i) (hx i)).1)
  | 0, x, hx => by
    have h : (∏ i, (curveGraphDivisor c (x i) (hx i)).1) = ⊤ := Fin.prod_univ_zero _
    rw [h]
    exact isHilbertSubscheme_top c T
  | d + 1, x, hx => by
    rw [Fin.prod_univ_succ]
    have h := IsHilbertSubscheme.mul c (isHilbertSubscheme_curveGraphDivisor c (x 0) (hx 0))
      (isHilbertSubscheme_prod (fun i ↦ x i.succ) (fun i ↦ hx i.succ))
    have hd : 1 + d = d + 1 := Nat.add_comm 1 d
    rw [hd] at h
    exact h

/-- The split divisor `Σᵢ [xᵢ]` as a point of `Hilb^d_{C/k}(T)`. -/
def splitDivisor [SmoothOfRelativeDimension 1 c] [IsSeparated c] {T : Over (Spec (.of k))}
    {d : ℕ} (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) :
    (hilbertPresheaf c d).obj (.op T) :=
  ⟨_, isHilbertSubscheme_prod c x hx⟩

/-- Concatenated families of `T`-points of `C` are again families of `T`-points over `k`. -/
theorem append_comp {T : Over (Spec (.of k))} {m n : ℕ} (x : Fin m → (T.left ⟶ C))
    (y : Fin n → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom) :
    ∀ i, Fin.append x y i ≫ c = T.hom := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    exact hx j
  · rw [Fin.append_right]
    exact hy j

/-- A product over a concatenated family splits into the two partial products. -/
theorem prod_append {M : Type*} [CommMonoid M] {T : Over (Spec (.of k))}
    (G : (a : T.left ⟶ C) → a ≫ c = T.hom → M) {m n : ℕ} (x : Fin m → (T.left ⟶ C))
    (y : Fin n → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
    (h : ∀ i, Fin.append x y i ≫ c = T.hom) :
    ∏ i, G (Fin.append x y i) (h i) = (∏ i, G (x i) (hx i)) * ∏ i, G (y i) (hy i) := by
  have hG : ∀ (a b : T.left ⟶ C) (ha : a ≫ c = T.hom) (hb : b ≫ c = T.hom), a = b →
      G a ha = G b hb := by
    rintro a b ha hb rfl
    rfl
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ hG _ _ _ _ (Fin.append_left x y i)
  · exact Finset.prod_congr rfl fun i _ ↦ hG _ _ _ _ (Fin.append_right x y i)

/-- A product over a pair of concatenated families splits into the two partial products. -/
theorem prod_append₂ {M : Type*} [CommMonoid M] {T : Over (Spec (.of k))}
    (G : (a b : T.left ⟶ C) → a ≫ c = T.hom → b ≫ c = T.hom → M) {m n : ℕ}
    (x y : Fin m → (T.left ⟶ C)) (x' y' : Fin n → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
    (hx' : ∀ i, x' i ≫ c = T.hom) (hy' : ∀ i, y' i ≫ c = T.hom)
    (h : ∀ i, Fin.append x x' i ≫ c = T.hom) (h' : ∀ i, Fin.append y y' i ≫ c = T.hom) :
    ∏ i, G (Fin.append x x' i) (Fin.append y y' i) (h i) (h' i) =
      (∏ i, G (x i) (y i) (hx i) (hy i)) * ∏ i, G (x' i) (y' i) (hx' i) (hy' i) := by
  have hG : ∀ (a b a' b' : T.left ⟶ C) (ha : a ≫ c = T.hom) (hb : b ≫ c = T.hom)
      (ha' : a' ≫ c = T.hom) (hb' : b' ≫ c = T.hom), a = a' → b = b' →
      G a b ha hb = G a' b' ha' hb' := by
    rintro a b a' b' ha hb ha' hb' rfl rfl
    rfl
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦
      hG _ _ _ _ _ _ _ _ (Fin.append_left x x' i) (Fin.append_left y y' i)
  · exact Finset.prod_congr rfl fun i _ ↦
      hG _ _ _ _ _ _ _ _ (Fin.append_right x x' i) (Fin.append_right y y' i)

variable (B : AbelianScheme (Spec (.of k))) {φ : pullback c c ⟶ B.X.left}
  (hφ : φ ≫ B.X.hom = pullback.fst c c ≫ c)

/-- The `T`-point `φ ∘ (a, b)` of `B` for two `T`-points `a, b` of `C`. -/
def diffPoint {T : Over (Spec (.of k))} (a b : T.left ⟶ C) (ha : a ≫ c = T.hom)
    (hb : b ≫ c = T.hom) : T ⟶ B.X :=
  Over.homMk (V := B.X) (pullback.lift a b (ha.trans hb.symm) ≫ φ)
    (by rw [Category.assoc, hφ, pullback.lift_fst_assoc, ha])

/-- On the diagonal, `φ ∘ (a, a)` is the unit point when `φ` vanishes on the diagonal. -/
theorem diffPoint_self (hΔ : pullback.diagonal c ≫ φ = c ≫ η[B.X].left)
    {T : Over (Spec (.of k))} (a : T.left ⟶ C) (ha : a ≫ c = T.hom) :
    diffPoint c B hφ a a ha ha = 1 := by
  ext
  have h1 : pullback.lift a a (ha.trans ha.symm) = a ≫ pullback.diagonal c := by
    ext <;> simp
  simp only [diffPoint, Over.homMk_left, h1, Category.assoc, hΔ, Hom.one_def, Over.comp_left]
  rw [← Category.assoc, ha]
  congr 1

end CurveJacobianFactorization

/-- `CurveJacobianFactorizationStatement` follows from three results on Hilbert schemes of
points of a curve: the existence of difference sum maps `Hilb^d × Hilb^d ⟶ B`,
`(Σᵢ [xᵢ], Σᵢ [yᵢ]) ↦ Σᵢ φ(xᵢ, yᵢ)` (`CurveHilbertDifferenceSumStatement`), the constancy of
morphisms `Hilb^d × Y ⟶ B` on linearly equivalent divisors over algebraically closed fields
(`CurveHilbertLinearEquivalenceStatement`), and, for large `d`, the factorization through the
Jacobian of morphisms out of `Hilb^d × Hilb^d` that are constant on the geometric fibres of the
Abel difference map `(D, E) ↦ [𝒪(D) ⊗ 𝒪(E)⁻¹]` (`CurveAbelDifferenceQuotientStatement`). -/
def CurveJacobianFactorizationReductionStatement : Prop :=
  CurveHilbertDifferenceSumStatement.{u} → CurveHilbertLinearEquivalenceStatement.{u} →
    CurveAbelDifferenceQuotientStatement.{u} → CurveJacobianFactorizationStatement.{u}

open CurveJacobianFactorization in
/-- The implication `CurveJacobianFactorizationReductionStatement`. For `d = d₀ + 1` the
difference sum map `Ψ : Hilb^d × Hilb^d ⟶ B` is constant on the geometric fibres of the Abel
difference map, so it factors as `f : J ⟶ B`; `f` preserves the unit (evaluate at
`(d [x], d [x])` over `C`), hence is a homomorphism by rigidity, and evaluating at
`([P₁] + d₀ [P₂], (d₀ + 1) [P₂])` over `C ×_k C` gives `F ≫ f = φ`. -/
theorem curveJacobianFactorizationReduction :
    CurveJacobianFactorizationReductionStatement.{u} := by
  intro hS hL hQ k _ C c _ _ _ J F hJF B φ hφ hΔ
  obtain ⟨r, hr, rfl⟩ := hJF
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  obtain ⟨d₀, hd₀⟩ := hQ k C c J.X r
  obtain ⟨H, ⟨e⟩⟩ := (isRepresentable_hilbertPresheaf_curve c (d₀ + 1)).has_representation
  obtain ⟨H₂, ⟨e₂⟩⟩ :=
    (isRepresentable_hilbertPresheaf_curve c ((d₀ + 1) + (d₀ + 1))).has_representation
  obtain ⟨Ψ, hΨ⟩ := hS k C c B φ hφ (d₀ + 1) H e
  obtain ⟨Ψ₂, hΨ₂⟩ := hS k C c B φ hφ ((d₀ + 1) + (d₀ + 1)) H₂ e₂
  have hΨ' : ∀ (T : Over (Spec (.of k))) (x y : Fin (d₀ + 1) → (T.left ⟶ C))
      (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
      (D E : (hilbertPresheaf c (d₀ + 1)).obj (.op T)),
      D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
      E.1 = ∏ i, (curveGraphDivisor c (y i) (hy i)).1 →
      lift (e.homEquiv.symm D) (e.homEquiv.symm E) ≫ Ψ =
        ∏ i, diffPoint c B hφ (x i) (y i) (hx i) (hy i) := hΨ
  have hΨ₂' : ∀ (T : Over (Spec (.of k))) (x y : Fin ((d₀ + 1) + (d₀ + 1)) → (T.left ⟶ C))
      (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom)
      (D E : (hilbertPresheaf c ((d₀ + 1) + (d₀ + 1))).obj (.op T)),
      D.1 = ∏ i, (curveGraphDivisor c (x i) (hx i)).1 →
      E.1 = ∏ i, (curveGraphDivisor c (y i) (hy i)).1 →
      lift (e₂.homEquiv.symm D) (e₂.homEquiv.symm E) ≫ Ψ₂ =
        ∏ i, diffPoint c B hφ (x i) (y i) (hx i) (hy i) := hΨ₂
  -- `Ψ` is constant on the geometric fibres of the Abel difference map
  obtain ⟨f, hf⟩ := hd₀ (d₀ + 1) (Nat.le_succ d₀) H e B.X inferInstance Ψ (by
    intro K _ _ _ T hT x y x' y' hx hy hx' hy' D E D' E' hD hE hD' hE' hrel
    have hxy' := append_comp c x y' hx hy'
    have hx'y := append_comp c x' y hx' hy
    have hyy' := append_comp c y y' hy hy'
    have hy'y := append_comp c y' y hy' hy
    let Z := splitDivisor c (Fin.append y y') hyy'
    have hZ : Z.1 = ∏ i, (curveGraphDivisor c (Fin.append y' y i) (hy'y i)).1 := by
      have e1 := prod_append c (fun a ha ↦ (curveGraphDivisor c a ha).1) y y' hy hy' hyy'
      have e2 := prod_append c (fun a ha ↦ (curveGraphDivisor c a ha).1) y' y hy' hy hy'y
      beta_reduce at e1 e2
      exact e1.trans ((mul_comm _ _).trans e2.symm)
    have h₁ := hΨ₂' T (Fin.append x y') (Fin.append y y') hxy' hyy'
      (splitDivisor c _ hxy') Z rfl rfl
    have h₂ := hΨ₂' T (Fin.append x' y) (Fin.append y' y) hx'y hy'y
      (splitDivisor c _ hx'y) Z rfl hZ
    have h₃ := hL k C c _ H₂ e₂ B H₂ Ψ₂ K T hT (Fin.append x y') (Fin.append x' y) hxy' hx'y
      (splitDivisor c _ hxy') (splitDivisor c _ hx'y) (e₂.homEquiv.symm Z) rfl rfl (by
        have e1 := prod_append c (fun a ha ↦ abelClass c (curveGraphDivisor c a ha)) x y'
          hx hy' hxy'
        have e2 := prod_append c (fun a ha ↦ abelClass c (curveGraphDivisor c a ha)) x' y
          hx' hy hx'y
        beta_reduce at e1 e2
        rw [e1, e2]
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at hrel
        exact hrel)
    rw [hΨ' T x y hx hy D E hD hE, hΨ' T x' y' hx' hy' D' E' hD' hE']
    have g₁ := prod_append₂ c (diffPoint c B hφ) x y y' y' hx hy hy' hy' hxy' hyy'
    have g₂ := prod_append₂ c (diffPoint c B hφ) x' y' y y hx' hy' hy hy hx'y hy'y
    simp only [diffPoint_self c B hφ hΔ, Finset.prod_const_one, mul_one] at g₁ g₂
    rw [← g₁, ← g₂]
    exact (h₁.symm.trans h₃).trans h₂)
  -- `f` preserves the unit
  have hη : η[J.X] ≫ f = η[B.X] := by
    let T₀ : Over (Spec (.of k)) := Over.mk c
    let x₀ : Fin (d₀ + 1) → (T₀.left ⟶ C) := fun _ ↦ 𝟙 C
    have hx₀ : ∀ i, x₀ i ≫ c = T₀.hom := fun _ ↦ Category.id_comp c
    let L₀ := curvePointDifference c (T := T₀) (𝟙 C) (𝟙 C) (Category.id_comp c)
      (Category.id_comp c)
    have hL₀ : L₀.1 = (1 : (pullback c T₀.hom).Pic) :=
      curvePointDifference_val_eq_one c _ _ _ _ rfl
    have h1 := hf T₀ x₀ x₀ hx₀ hx₀ (splitDivisor c x₀ hx₀) (splitDivisor c x₀ hx₀) rfl rfl L₀
      (hL₀.trans (mul_inv_cancel (G := (pullback c T₀.hom).Pic) _).symm)
    have h0 : r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app (.op T₀) L₀) = 1 :=
      homEquiv_symm_toSheafify_eq_one c hr L₀.1 L₀.2 hL₀
    rw [h0, hΨ' T₀ x₀ x₀ hx₀ hx₀ _ _ rfl rfl] at h1
    simp only [diffPoint_self c B hφ hΔ, Finset.prod_const_one] at h1
    simp only [Hom.one_def, Category.assoc] at h1
    have h2 := congrArg CommaMorphism.left h1
    simp only [Over.comp_left] at h2
    have hu : (toUnit T₀).left = c := by simp [T₀]
    rw [hu] at h2
    ext1
    exact ext_of_isDominant_of_isSeparated (X := Spec (.of k)) B.X.hom
      ((Over.w _).trans (Over.w _).symm) c (by rw [Over.comp_left]; exact h2)
  have : IsMonHom f := fieldPointedMorphismRigidity k J.toGrp B.toGrp
    ⟨J.smooth, J.proper, J.geometricallyConnected⟩ inferInstance inferInstance inferInstance f hη
  refine ⟨Additive.ofMul (Grp.homMk (A := J.toGrp) (B := B.toGrp) f), ?_⟩
  -- the factorization `F ≫ f = φ`
  let T₁ : Over (Spec (.of k)) := Over.mk (pullback.fst c c ≫ c)
  let x₁ : Fin (d₀ + 1) → (T₁.left ⟶ C) := Fin.cons (pullback.fst c c) (fun _ ↦ pullback.snd c c)
  let y₁ : Fin (d₀ + 1) → (T₁.left ⟶ C) := fun _ ↦ pullback.snd c c
  have hfst : pullback.fst c c ≫ c = T₁.hom := rfl
  have hsnd : pullback.snd c c ≫ c = T₁.hom := pullback.condition.symm
  have hx₁ : ∀ i, x₁ i ≫ c = T₁.hom := Fin.cases hfst (fun _ ↦ hsnd)
  have hy₁ : ∀ i, y₁ i ≫ c = T₁.hom := fun _ ↦ hsnd
  have hG : ∀ (a b : T₁.left ⟶ C) (ha : a ≫ c = T₁.hom) (hb : b ≫ c = T₁.hom), a = b →
      abelClass c (curveGraphDivisor c a ha) = abelClass c (curveGraphDivisor c b hb) := by
    rintro a b ha hb rfl
    rfl
  have px : ∏ i, abelClass c (curveGraphDivisor c (x₁ i) (hx₁ i)) =
      abelClass c (curveGraphDivisor c (pullback.fst c c) hfst) *
        abelClass c (curveGraphDivisor c (pullback.snd c c) hsnd) ^ d₀ := by
    rw [Fin.prod_univ_succ, Finset.prod_congr rfl fun i _ ↦
      hG (x₁ i.succ) (pullback.snd c c) (hx₁ i.succ) hsnd (Fin.cons_succ _ _ i),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hG (x₁ 0) (pullback.fst c c) (hx₁ 0) hfst (Fin.cons_zero _ _)]
  have py : ∏ i, abelClass c (curveGraphDivisor c (y₁ i) (hy₁ i)) =
      abelClass c (curveGraphDivisor c (pullback.snd c c) hsnd) ^ (d₀ + 1) := by
    rw [Finset.prod_congr rfl fun i _ ↦ hG (y₁ i) (pullback.snd c c) (hy₁ i) hsnd rfl,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := hf T₁ x₁ y₁ hx₁ hy₁ (splitDivisor c x₁ hx₁) (splitDivisor c y₁ hy₁) rfl rfl
    (curveDiagonalDifference c) (by
      rw [px, py, pow_succ', mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      rfl)
  rw [hΨ' T₁ x₁ y₁ hx₁ hy₁ _ _ rfl rfl, Fin.prod_univ_succ] at h1
  simp only [x₁, y₁, Fin.cons_zero, Fin.cons_succ, diffPoint_self c B hφ hΔ,
    Finset.prod_const_one, mul_one] at h1
  have h2 := congrArg CommaMorphism.left h1
  simp only [Over.comp_left, diffPoint, Over.homMk_left, pullback.lift_fst_snd] at h2
  exact h2

end Langlands.AbelianScheme
