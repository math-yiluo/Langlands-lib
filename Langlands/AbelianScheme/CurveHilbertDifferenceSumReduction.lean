import Langlands.AbelianScheme.CurveHilbertDifferenceSumStatement
import Langlands.AbelianScheme.CurveHilbertSymmetricDescentStatement
import Langlands.AbelianScheme.CurveJacobianFactorizationReduction
import WeilConjectures.AlgebraicGeometry.Hilbert.CurvePower
import WeilConjectures.AlgebraicGeometry.AbelianVariety.Rigidity
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-!
# Difference sum maps from the descent of symmetric families

For a smooth proper geometrically connected curve `c : C ⟶ Spec k`, an abelian variety `B` and
a morphism `φ : C ×_k C ⟶ B` over `k`, this file deduces `CurveHilbertDifferenceSumStatement`
from `CurveHilbertSymmetricDescentStatement`.

## Main statements

- `CurveHilbertDifferenceSum.diffPoint_mul_diffPoint`: the identity
  `φ(a, b) · φ(a', b') = φ(a, b') · φ(a', b)` for `T`-points `a, a', b, b'` of `C`, from the
  rigidity lemma `AlgebraicGeometry.exists_eq_snd_comp` on `C ×_k (C ×_k C)`.
- `CurveHilbertDifferenceSum.prod_diffPoint_perm_left`,
  `CurveHilbertDifferenceSum.prod_diffPoint_perm_right`: consequently `∏ᵢ φ(xᵢ, yᵢ)` is
  unchanged when the `xᵢ` or the `yᵢ` are permuted.
- `curveHilbertDifferenceSum_of_symmetricDescent`: the implication
  `CurveHilbertSymmetricDescentStatement → CurveHilbertDifferenceSumStatement`.

The coordinates and tuples of `T`-points of the fibre power `C^d = fiberPower c d` are
`CurveHilbertDifferenceSum.fiberPowerCoord` and `CurveHilbertDifferenceSum.fiberPowerTuple`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace CurveHilbertDifferenceSum

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

section FiberPower

/-- The coordinates `(p₁, …, p_d)` of a `T`-point `p` of the fibre power `C^d`. -/
def fiberPowerCoord : ∀ {d : ℕ} {T : Over (Spec (.of k))}, (T ⟶ fiberPower c d) →
    Fin d → (T.left ⟶ C)
  | 0, _, _ => Fin.elim0
  | d + 1, T, p => Fin.snoc (α := fun _ ↦ T.left ⟶ C) (fiberPowerCoord (p ≫ fiberPowerFst c d))
      (p.left ≫ fiberPowerSnd c d)

theorem fiberPowerCoord_castSucc {d : ℕ} {T : Over (Spec (.of k))} (p : T ⟶ fiberPower c (d + 1))
    (i : Fin d) : fiberPowerCoord c p i.castSucc = fiberPowerCoord c (p ≫ fiberPowerFst c d) i :=
  Fin.snoc_castSucc (α := fun _ ↦ T.left ⟶ C) _ _ _

theorem fiberPowerCoord_last {d : ℕ} {T : Over (Spec (.of k))} (p : T ⟶ fiberPower c (d + 1)) :
    fiberPowerCoord c p (Fin.last d) = p.left ≫ fiberPowerSnd c d :=
  Fin.snoc_last (α := fun _ ↦ T.left ⟶ C) _ _

/-- The coordinates of a `T`-point of `C^d` are `T`-points of `C` over `k`. -/
theorem fiberPowerCoord_comp : ∀ {d : ℕ} {T : Over (Spec (.of k))} (p : T ⟶ fiberPower c d)
    (i : Fin d), fiberPowerCoord c p i ≫ c = T.hom
  | 0, _, _, i => i.elim0
  | d + 1, T, p, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [fiberPowerCoord_last, Category.assoc, fiberPowerSnd_comp]
      exact Over.w p
    | cast j =>
      rw [fiberPowerCoord_castSucc]
      exact fiberPowerCoord_comp _ j

/-- The coordinates are natural in `T`. -/
theorem fiberPowerCoord_precomp : ∀ {d : ℕ} {T T' : Over (Spec (.of k))} (f : T' ⟶ T)
    (p : T ⟶ fiberPower c d) (i : Fin d),
    fiberPowerCoord c (f ≫ p) i = f.left ≫ fiberPowerCoord c p i
  | 0, _, _, _, _, i => i.elim0
  | d + 1, T, T', f, p, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [fiberPowerCoord_last, fiberPowerCoord_last, Over.comp_left, Category.assoc]
    | cast j =>
      rw [fiberPowerCoord_castSucc, fiberPowerCoord_castSucc, Category.assoc]
      exact fiberPowerCoord_precomp f _ j

/-- Two `T`-points of `C^d` with the same coordinates are equal. -/
theorem fiberPower_hom_ext : ∀ {d : ℕ} {T : Over (Spec (.of k))} (p q : T ⟶ fiberPower c d),
    (∀ i, fiberPowerCoord c p i = fiberPowerCoord c q i) → p = q
  | 0, T, p, q, _ => by
    ext
    have hp : p.left ≫ 𝟙 _ = T.hom := Over.w p
    have hq : q.left ≫ 𝟙 _ = T.hom := Over.w q
    rw [Category.comp_id] at hp hq
    rw [hp, hq]
  | d + 1, T, p, q, h => by
    have h₁ : p ≫ fiberPowerFst c d = q ≫ fiberPowerFst c d :=
      fiberPower_hom_ext _ _ fun i ↦ by
        rw [← fiberPowerCoord_castSucc, ← fiberPowerCoord_castSucc, h]
    have h₂ : p.left ≫ fiberPowerSnd c d = q.left ≫ fiberPowerSnd c d := by
      rw [← fiberPowerCoord_last, ← fiberPowerCoord_last, h]
    ext
    apply pullback.hom_ext
    · exact congrArg CommaMorphism.left h₁
    · exact h₂

/-- The `T`-point of `C^d` with coordinates `x₁, …, x_d`. -/
def fiberPowerTuple : ∀ {d : ℕ} {T : Over (Spec (.of k))} (x : Fin d → (T.left ⟶ C)),
    (∀ i, x i ≫ c = T.hom) → (T ⟶ fiberPower c d)
  | 0, T, _, _ => Over.homMk (V := fiberPower c 0) T.hom (Category.comp_id _)
  | d + 1, T, x, hx => Over.homMk (V := fiberPower c (d + 1))
      (pullback.lift (fiberPowerTuple (Fin.init x) (fun i ↦ hx i.castSucc)).left (x (Fin.last d))
        (by rw [Over.w, hx]))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ c = T.hom
        rw [pullback.lift_snd_assoc, hx])

theorem fiberPowerTuple_fst {d : ℕ} {T : Over (Spec (.of k))} (x : Fin (d + 1) → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) :
    fiberPowerTuple c x hx ≫ fiberPowerFst c d =
      fiberPowerTuple c (Fin.init x) (fun i ↦ hx i.castSucc) := by
  ext
  exact pullback.lift_fst _ _ _

theorem fiberPowerTuple_snd {d : ℕ} {T : Over (Spec (.of k))} (x : Fin (d + 1) → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) :
    (fiberPowerTuple c x hx).left ≫ fiberPowerSnd c d = x (Fin.last d) :=
  pullback.lift_snd _ _ _

/-- The coordinates of the tuple `(x₁, …, x_d)` are the `xᵢ`. -/
theorem fiberPowerCoord_tuple : ∀ {d : ℕ} {T : Over (Spec (.of k))}
    (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) (i : Fin d),
    fiberPowerCoord c (fiberPowerTuple c x hx) i = x i
  | 0, _, _, _, i => i.elim0
  | d + 1, T, x, hx, i => by
    induction i using Fin.lastCases with
    | last => rw [fiberPowerCoord_last, fiberPowerTuple_snd]
    | cast j =>
      rw [fiberPowerCoord_castSucc, fiberPowerTuple_fst]
      exact fiberPowerCoord_tuple (Fin.init x) (fun i ↦ hx i.castSucc) j

/-- Tuples are natural in `T`. -/
theorem comp_fiberPowerTuple {d : ℕ} {T T' : Over (Spec (.of k))} (f : T' ⟶ T)
    (x : Fin d → (T.left ⟶ C)) (hx : ∀ i, x i ≫ c = T.hom) :
    f ≫ fiberPowerTuple c x hx =
      fiberPowerTuple c (fun i ↦ f.left ≫ x i)
        (fun i ↦ by rw [Category.assoc, hx i, Over.w f]) :=
  fiberPower_hom_ext c _ _ fun i ↦ by
    rw [fiberPowerCoord_precomp, fiberPowerCoord_tuple, fiberPowerCoord_tuple]

/-- The endomorphism `(p₁, …, p_d) ↦ (p_{σ 1}, …, p_{σ d})` of `C^d`. -/
def fiberPowerPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) : fiberPower c d ⟶ fiberPower c d :=
  fiberPowerTuple c (fun i ↦ fiberPowerCoord c (𝟙 _) (σ i))
    (fun i ↦ fiberPowerCoord_comp c (𝟙 _) (σ i))

theorem fiberPowerCoord_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {T : Over (Spec (.of k))}
    (p : T ⟶ fiberPower c d) (i : Fin d) :
    fiberPowerCoord c (p ≫ fiberPowerPerm c σ) i = fiberPowerCoord c p (σ i) := by
  rw [fiberPowerCoord_precomp, fiberPowerPerm, fiberPowerCoord_tuple, ← fiberPowerCoord_precomp,
    Category.comp_id]

end FiberPower

section Algebra

variable {α M : Type*} [CommGroup M]

/-- If `F a b * F a' b' = F a b' * F a' b` for all `a, a', b, b'`, then `∏ᵢ F (xᵢ, yᵢ)` does not
change when the `yᵢ` are permuted. -/
theorem prod_perm_right (F : α → α → M) (hF : ∀ a a' b b', F a b * F a' b' = F a b' * F a' b) :
    ∀ {d : ℕ} (x y : Fin d → α) (σ : Equiv.Perm (Fin d)),
      ∏ i, F (x i) (y (σ i)) = ∏ i, F (x i) (y i)
  | 0, _, _, _ => by simp
  | d + 1, x, y, σ => by
    have key : ∀ a b, F a b = F a (y 0) * F (x 0) b / F (x 0) (y 0) := fun a b ↦
      eq_div_iff_mul_eq'.mpr (hF a (x 0) b (y 0))
    calc ∏ i, F (x i) (y (σ i))
        = ∏ i, (F (x i) (y 0) * F (x 0) (y (σ i)) / F (x 0) (y 0)) :=
          Finset.prod_congr rfl fun i _ ↦ key _ _
      _ = (∏ i, F (x i) (y 0)) * (∏ i, F (x 0) (y (σ i))) /
            ∏ _i : Fin (d + 1), F (x 0) (y 0) := by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
      _ = (∏ i, F (x i) (y 0)) * (∏ i, F (x 0) (y i)) /
            ∏ _i : Fin (d + 1), F (x 0) (y 0) := by
          rw [Equiv.prod_comp σ (fun i ↦ F (x 0) (y i))]
      _ = ∏ i, (F (x i) (y 0) * F (x 0) (y i) / F (x 0) (y 0)) := by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
      _ = ∏ i, F (x i) (y i) := Finset.prod_congr rfl fun i _ ↦ (key _ _).symm

/-- If `F a b * F a' b' = F a b' * F a' b` for all `a, a', b, b'`, then `∏ᵢ F (xᵢ, yᵢ)` does not
change when the `xᵢ` are permuted. -/
theorem prod_perm_left (F : α → α → M) (hF : ∀ a a' b b', F a b * F a' b' = F a b' * F a' b)
    {d : ℕ} (x y : Fin d → α) (σ : Equiv.Perm (Fin d)) :
    ∏ i, F (x (σ i)) (y i) = ∏ i, F (x i) (y i) :=
  prod_perm_right (fun a b ↦ F b a) (fun a a' b b' ↦ (hF b b' a a').trans (mul_comm _ _)) y x σ

end Algebra

section Points

open CurveJacobianFactorization

variable (B : AbelianScheme (Spec (.of k))) {φ : pullback c c ⟶ B.X.left}
  (hφ : φ ≫ B.X.hom = pullback.fst c c ≫ c)

/-- The points `φ ∘ (a, b)` are natural in `T`. -/
theorem comp_diffPoint {T T' : Over (Spec (.of k))} (f : T' ⟶ T) (a b : T.left ⟶ C)
    (ha : a ≫ c = T.hom) (hb : b ≫ c = T.hom) :
    f ≫ diffPoint c B hφ a b ha hb =
      diffPoint c B hφ (f.left ≫ a) (f.left ≫ b) (by rw [Category.assoc, ha, Over.w f])
        (by rw [Category.assoc, hb, Over.w f]) := by
  ext
  simp only [diffPoint, Over.comp_left, Over.homMk_left]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

theorem diffPoint_congr {T : Over (Spec (.of k))} {a a' b b' : T.left ⟶ C}
    (ha : a ≫ c = T.hom) (hb : b ≫ c = T.hom) (ha' : a' ≫ c = T.hom) (hb' : b' ≫ c = T.hom)
    (h₁ : a = a') (h₂ : b = b') :
    diffPoint c B hφ a b ha hb = diffPoint c B hφ a' b' ha' hb' := by
  subst h₁ h₂
  rfl

/-- Composition with a morphism `T' ⟶ T` commutes with finite products in `B(T)`. -/
theorem comp_prod {T T' : Over (Spec (.of k))} (f : T' ⟶ T) :
    ∀ {n : ℕ} (g : Fin n → (T ⟶ B.X)), f ≫ ∏ i, g i = ∏ i, f ≫ g i
  | 0, _ => by simp [MonObj.comp_one]
  | n + 1, g => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, MonObj.comp_mul, comp_prod f]

end Points

section Rigidity

open CurveJacobianFactorization

variable (B : AbelianScheme (Spec (.of k))) {φ : pullback c c ⟶ B.X.left}
  (hφ : φ ≫ B.X.hom = pullback.fst c c ≫ c)
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]

/-- The identity `φ(a, b) · φ(a', b') = φ(a, b') · φ(a', b)` in `B(T)`, a consequence of the
rigidity lemma applied to `(b, (a, a')) ↦ φ(a, b) / φ(a', b)` on `C ×_k (C ×_k C)`. -/
theorem diffPoint_mul_diffPoint {T : Over (Spec (.of k))} (a a' b b' : T.left ⟶ C)
    (ha : a ≫ c = T.hom) (ha' : a' ≫ c = T.hom) (hb : b ≫ c = T.hom) (hb' : b' ≫ c = T.hom) :
    diffPoint c B hφ a b ha hb * diffPoint c B hφ a' b' ha' hb' =
      diffPoint c B hφ a b' ha hb' * diffPoint c B hφ a' b ha' hb := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton (f := c)
  -- The universal situation: `X = C` carries `b`, `Y = C ×_k C` carries `(a, a')`.
  let fY : pullback c c ⟶ Spec (.of k) := pullback.fst c c ≫ c
  let W : Over (Spec (.of k)) := Over.mk (pullback.fst c fY ≫ c)
  have hbU : pullback.fst c fY ≫ c = W.hom := rfl
  have haU : (pullback.snd c fY ≫ pullback.fst c c) ≫ c = W.hom := by
    rw [Category.assoc]
    exact (pullback.condition (f := c) (g := fY)).symm
  have haU' : (pullback.snd c fY ≫ pullback.snd c c) ≫ c = W.hom := by
    rw [Category.assoc, ← pullback.condition (f := c) (g := c)]
    exact (pullback.condition (f := c) (g := fY)).symm
  let gO : W ⟶ B.X :=
    diffPoint c B hφ _ _ haU hbU / diffPoint c B hφ _ _ haU' hbU
  have hgO : gO.left ≫ B.X.hom = pullback.fst c fY ≫ c := Over.w gO
  obtain ⟨x₀⟩ := (inferInstance : Nonempty C)
  -- Over a point of the diagonal `a = a'`, the fibre is contracted to the unit of `B`.
  have hfib : (Set.range ((pullback.snd c fY).fiberι ((pullback.diagonal c) x₀) ≫
      gO.left).base).Subsingleton := by
    let q := pullback.fst (pullback.snd c fY) (pullback.diagonal c)
    have hq : q ≫ pullback.snd c fY ≫ pullback.fst c c =
        q ≫ pullback.snd c fY ≫ pullback.snd c c := by
      rw [pullback.condition_assoc, pullback.condition_assoc, pullback.diagonal_fst,
        pullback.diagonal_snd]
    let qO : Over.mk (q ≫ W.hom) ⟶ W := Over.homMk q rfl
    have hqO : qO ≫ gO = 1 := by
      rw [GrpObj.comp_div, comp_diffPoint, comp_diffPoint, div_eq_one]
      exact diffPoint_congr c B hφ _ _ _ _ hq rfl
    have hqg : q ≫ gO.left = (q ≫ W.hom) ≫ η[B.X].left := congrArg CommaMorphism.left hqO
    have key : ∀ w, pullback.snd c fY w = pullback.diagonal c x₀ →
        ∃ t : Spec (.of k), gO.left w = η[B.X].left t := by
      intro w hw
      obtain ⟨v, rfl⟩ : w ∈ Set.range q := by
        rw [Scheme.Pullback.range_fst]
        exact ⟨x₀, hw.symm⟩
      exact ⟨(q ≫ W.hom) v, by rw [← Scheme.Hom.comp_apply, hqg, Scheme.Hom.comp_apply]⟩
    have hz : ∀ z, pullback.snd c fY ((pullback.snd c fY).fiberι (pullback.diagonal c x₀) z) =
        pullback.diagonal c x₀ := by
      intro z
      have hmem : (pullback.snd c fY).fiberι (pullback.diagonal c x₀) z ∈
          Set.range ((pullback.snd c fY).fiberι (pullback.diagonal c x₀)) := ⟨z, rfl⟩
      rw [Scheme.Hom.range_fiberι] at hmem
      exact hmem
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    obtain ⟨t₁, e₁⟩ := key _ (hz z₁)
    obtain ⟨t₂, e₂⟩ := key _ (hz z₂)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e₁, e₂, Subsingleton.elim t₁ t₂]
  obtain ⟨h, hh⟩ := exists_eq_snd_comp c fY B.X.hom gO.left hgO _ hfib
  -- Evaluate at the `T`-points `(β, (a, a'))` of `C ×_k (C ×_k C)`.
  have haa' : a ≫ c = a' ≫ c := ha.trans ha'.symm
  have hr : ∀ β : T.left ⟶ C, β ≫ c = T.hom → β ≫ c = pullback.lift a a' haa' ≫ fY :=
    fun β hβ ↦ by
      rw [hβ]
      simp only [fY, pullback.lift_fst_assoc, ha]
  let rO : ∀ β : T.left ⟶ C, β ≫ c = T.hom → (T ⟶ W) := fun β hβ ↦
    Over.homMk (pullback.lift β (pullback.lift a a' haa') (hr β hβ))
      (by simp only [W, Over.mk_hom, pullback.lift_fst_assoc, hβ])
  have hval : ∀ β hβ, rO β hβ ≫ gO =
      diffPoint c B hφ a β ha hβ / diffPoint c B hφ a' β ha' hβ := by
    intro β hβ
    rw [GrpObj.comp_div, comp_diffPoint, comp_diffPoint]
    congr 1 <;> apply diffPoint_congr <;> simp [rO]
  have hconst : ∀ β hβ, (rO β hβ ≫ gO).left = pullback.lift a a' haa' ≫ h := by
    intro β hβ
    rw [Over.comp_left, hh]
    simp [rO]
  have key : diffPoint c B hφ a b ha hb / diffPoint c B hφ a' b ha' hb =
      diffPoint c B hφ a b' ha hb' / diffPoint c B hφ a' b' ha' hb' := by
    rw [← hval b hb, ← hval b' hb']
    ext
    rw [hconst b hb, hconst b' hb']
  exact div_eq_div_iff_mul_eq_mul.mp key

/-- `∏ᵢ φ(xᵢ, yᵢ)` does not change when the `yᵢ` are permuted. -/
theorem prod_diffPoint_perm_right {T : Over (Spec (.of k))} {d : ℕ} (x y : Fin d → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom) (σ : Equiv.Perm (Fin d)) :
    ∏ i, diffPoint c B hφ (x i) (y (σ i)) (hx i) (hy (σ i)) =
      ∏ i, diffPoint c B hφ (x i) (y i) (hx i) (hy i) :=
  prod_perm_right
    (fun (a b : {a : T.left ⟶ C // a ≫ c = T.hom}) ↦ diffPoint c B hφ a.1 b.1 a.2 b.2)
    (fun a a' b b' ↦ diffPoint_mul_diffPoint c B hφ a.1 a'.1 b.1 b'.1 a.2 a'.2 b.2 b'.2)
    (fun i ↦ ⟨x i, hx i⟩) (fun i ↦ ⟨y i, hy i⟩) σ

/-- `∏ᵢ φ(xᵢ, yᵢ)` does not change when the `xᵢ` are permuted. -/
theorem prod_diffPoint_perm_left {T : Over (Spec (.of k))} {d : ℕ} (x y : Fin d → (T.left ⟶ C))
    (hx : ∀ i, x i ≫ c = T.hom) (hy : ∀ i, y i ≫ c = T.hom) (σ : Equiv.Perm (Fin d)) :
    ∏ i, diffPoint c B hφ (x (σ i)) (y i) (hx (σ i)) (hy i) =
      ∏ i, diffPoint c B hφ (x i) (y i) (hx i) (hy i) :=
  prod_perm_left
    (fun (a b : {a : T.left ⟶ C // a ≫ c = T.hom}) ↦ diffPoint c B hφ a.1 b.1 a.2 b.2)
    (fun a a' b b' ↦ diffPoint_mul_diffPoint c B hφ a.1 a'.1 b.1 b'.1 a.2 a'.2 b.2 b'.2)
    (fun i ↦ ⟨x i, hx i⟩) (fun i ↦ ⟨y i, hy i⟩) σ

end Rigidity

end CurveHilbertDifferenceSum

open CurveHilbertDifferenceSum CurveJacobianFactorization in
/-- `CurveHilbertDifferenceSumStatement` follows from `CurveHilbertSymmetricDescentStatement`,
applied twice: first in the second variable with parameter scheme `C^d`, then in the first
variable with parameter scheme `Hilb^d`. -/
theorem curveHilbertDifferenceSum_of_symmetricDescent
    (hdesc : CurveHilbertSymmetricDescentStatement.{u}) :
    CurveHilbertDifferenceSumStatement.{u} := by
  intro k _ C c _ _ _ B φ hφ d H e
  -- Step 1: descend `(y, s) ↦ ∏ᵢ φ(sᵢ, yᵢ)` in `y` to `Ψ₁ : Hilb^d ×_k C^d ⟶ B`.
  obtain ⟨Ψ₁, hΨ₁, hΨ₁u⟩ := hdesc k C c d H e (fiberPower c d) B.X
    (fun T y hy s ↦ ∏ i, diffPoint c B hφ (fiberPowerCoord c s i) (y i)
      (fiberPowerCoord_comp c s i) (hy i))
    (by
      intro T T' f y hy s
      rw [comp_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [comp_diffPoint]
      exact diffPoint_congr c B hφ _ _ _ _ (fiberPowerCoord_precomp c f s i).symm rfl)
    (fun T y hy s σ ↦ prod_diffPoint_perm_right c B hφ _ y _ hy σ)
  -- Permuting the factors of `C^d` does not change `Ψ₁`.
  have hperm : ∀ σ : Equiv.Perm (Fin d), (H ◁ fiberPowerPerm c σ) ≫ Ψ₁ = Ψ₁ := by
    intro σ
    apply hΨ₁u
    intro T y hy s E hE
    rw [← Category.assoc, lift_whiskerLeft, hΨ₁ T y hy _ E hE]
    refine Eq.trans ?_ (prod_diffPoint_perm_left c B hφ _ y (fiberPowerCoord_comp c s) hy σ)
    exact Finset.prod_congr rfl fun i _ ↦
      diffPoint_congr c B hφ _ _ _ _ (fiberPowerCoord_perm c σ s i) rfl
  -- Step 2: descend `(x, t) ↦ Ψ₁(t, (x₁, …, x_d))` in `x` to `Ψ : Hilb^d ×_k Hilb^d ⟶ B`.
  obtain ⟨Ψ, hΨ, -⟩ := hdesc k C c d H e H B.X
    (fun T x hx t ↦ lift t (fiberPowerTuple c x hx) ≫ Ψ₁)
    (by
      intro T T' f x hx t
      rw [← Category.assoc, comp_lift, comp_fiberPowerTuple])
    (by
      intro T x hx t σ
      have h₁ : fiberPowerTuple c (x ∘ σ) (fun i ↦ hx (σ i)) =
          fiberPowerTuple c x hx ≫ fiberPowerPerm c σ :=
        fiberPower_hom_ext c _ _ fun i ↦ by
          rw [fiberPowerCoord_perm, fiberPowerCoord_tuple, fiberPowerCoord_tuple,
            Function.comp_apply]
      show lift t (fiberPowerTuple c (x ∘ σ) _) ≫ Ψ₁ = lift t (fiberPowerTuple c x hx) ≫ Ψ₁
      rw [h₁, ← lift_whiskerLeft, Category.assoc, hperm])
  refine ⟨Ψ, fun T x y hx hy D E hD hE ↦ ?_⟩
  rw [hΨ T x hx _ D hD, hΨ₁ T y hy _ E hE]
  exact Finset.prod_congr rfl fun i _ ↦
    diffPoint_congr c B hφ _ _ (hx i) (hy i) (fiberPowerCoord_tuple c x hx i) rfl

end Langlands.AbelianScheme
