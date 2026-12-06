import Langlands.GroupScheme.SplitExistence.SteinbergPoints
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.Rational.RootFactorPairConsequences

/-! # Conjugation of normalized root points by the simple Weyl words

For a Chevalley group `G` attached to a reduced root datum with a base, this module proves
facts about the normalized root points `X_γ(t) = G.steinbergX γ t` and the Weyl words
`w_γ(s) = X_γ(s) X_{-γ}(-s⁻¹) X_γ(s) = G.steinbergW γ s` over a field `k`:

* `steinbergW_eq_opposite`, `steinbergW_opposite`: Tits's trijection
  `w_γ(a) = X_{-γ}(-a⁻¹) X_γ(a) X_{-γ}(-a⁻¹)` and `w_{-γ}(-a⁻¹) = w_γ(a)`;
* `steinbergW_simple_one`: at a simple root, `w_i(1)` is the simple Weyl point;
* `exists_weylPoint_conj_steinbergX`: conjugation by a simple Weyl point `w_l` sends
  `X_γ(t)` to `X_{s_l γ}(c t)` and `X_{-γ}(t)` to `X_{-s_l γ}(c t)` with one sign `c`
  (Steinberg, *Lectures on Chevalley groups*, Chapter 3, Lemma 20(b) with
  `c(α, β) = c(α, -β)` from Lemma 19(a), printed pp. 22–23);
* `conj_steinbergW_of_conj`: such a conjugation sends `w_γ(s)` to `w_{s_l γ}(c s)`, as in
  the proof of Lemma 22 there (printed p. 24);
* `eq_or_eq_opposite_of_steinbergW_eq`: equal Weyl words belong to equal or opposite roots.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SplitExistence

set_option autoImplicit false

namespace ChevalleyData

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  {D : ChevalleyData P b} {k : Type u} [Field k]

local notation "opp" => negIndex P

omit [Field k] in
/-- Distinct elements of the lattice give distinct characters of the split torus. -/
theorem charOf_injective [Field k] [Module.Finite ℤ X] [Module.Free ℤ X] :
    Function.Injective (charOf k : X → characterLattice (Tk (X := X) k)) := by
  intro ξ ξ' h
  apply (charEquiv k (X := X)).injective
  rw [charEquiv_apply, charEquiv_apply]
  exact h

namespace ChevGroup

variable (G : D.ChevGroup k)

/-- The rational torus point of the trivial character is the identity. -/
theorem torusPt_one : G.torusPt 1 = 1 := by
  rw [torusPt, map_one]
  exact MonObj.one_comp _

variable [Finite J] [P.IsReduced]

/-- **Tits's trijection on Chevalley points**:
`w_j(a) = x_{-j}(-a⁻¹) x_j(a) x_{-j}(-a⁻¹)`. -/
theorem steinbergW_eq_opposite (j : J) (a : kˣ) :
    G.steinbergW j a = G.steinbergX (opp j) (-((a⁻¹ : kˣ) : k)) * G.steinbergX j (a : k) *
      G.steinbergX (opp j) (-((a⁻¹ : kˣ) : k)) := by
  rw [steinbergW_eq_rankOne, ← sl2Lower_mul_sl2Upper_mul_sl2Lower, map_mul, map_mul,
    rootRankOne_lower, rootRankOne_upper]

/-- The Weyl word at the negative root: `w_{-j}(-a⁻¹) = w_j(a)`. -/
theorem steinbergW_opposite (j : J) (a : kˣ) :
    G.steinbergW (opp j) (-a⁻¹) = G.steinbergW j a := by
  rw [steinbergW_eq_opposite G j a, steinbergW, negIndex_negIndex]
  simp only [Units.val_neg, inv_neg, inv_inv, neg_neg]

/-- At a simple root the Weyl word of parameter one is the simple Weyl point. -/
theorem steinbergW_simple_one (i : b.support) : G.steinbergW i 1 = G.weylPoint i := by
  rw [steinbergW_eq_opposite, negIndex_apply, steinbergX_simple]
  have h1 := G.steinbergX_opposite_simple i (-(((1 : kˣ)⁻¹ : kˣ) : k))
  rw [negIndex_apply] at h1
  rw [h1]
  have h := G.rootPt_opp_mul_rootPt_mul_rootPt_opp i 1
  rw [h]
  have hc : corootCharRing (P := P) (i : J)
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toMonoidHom 1) = 1 := by
    ext x
    simp [corootCharRing]
  rw [hc, torusPt_one, one_mul]

/-- If conjugation by `w` carries `X_γ(t)` to `X_δ(c t)` and `X_{-γ}(t)` to `X_{-δ}(c t)` for
a sign `c`, it carries the Weyl word `w_γ(s)` to `w_δ(c s)` (the computation in the proof of
Steinberg, *Lectures on Chevalley groups*, Chapter 3, Lemma 22, printed p. 24). -/
theorem conj_steinbergW_of_conj (w : rationalPoints G.H) {g₀ g₁ : J} (c : kˣ) (hc : c * c = 1)
    (h : ∀ t : k, w * G.steinbergX g₀ t * w⁻¹ = G.steinbergX g₁ ((c : k) * t) ∧
      w * G.steinbergX (opp g₀) t * w⁻¹ = G.steinbergX (opp g₁) ((c : k) * t))
    (s : kˣ) : w * G.steinbergW g₀ s * w⁻¹ = G.steinbergW g₁ (c * s) := by
  have hw : ∀ x y : rationalPoints G.H, w * (x * y * x) * w⁻¹ =
      (w * x * w⁻¹) * (w * y * w⁻¹) * (w * x * w⁻¹) := by
    intro x y
    group
  have hinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  rw [steinbergW, hw, (h _).1, (h _).2, steinbergW, mul_inv, hinv]
  simp only [Units.val_mul, mul_neg]

section Conjugation

variable [Module.Finite ℤ X] [Module.Free ℤ X] [IsAffine G.H.X.left] [LocallyOfFiniteType G.H.X.hom]

/-- The normalized root points are injective in their parameter. -/
theorem steinbergX_injective (j : J) : Function.Injective (G.steinbergX j) := by
  intro s t h
  have h' : G.steinbergRootCoordEquiv j (Multiplicative.ofAdd s) =
      G.steinbergRootCoordEquiv j (Multiplicative.ofAdd t) := Subtype.ext h
  exact Multiplicative.ofAdd.injective ((G.steinbergRootCoordEquiv j).injective h')

/-- The normalized root point `X_j(t)` lies in the root subgroup of the character of `j`. -/
theorem steinbergX_mem (j : J) (t : k) :
    G.steinbergX j t ∈ (RelativeRoot.subgroup G.t (charOf k (P.root j))).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
  G.rootPt_mem j _

/-- A normalized root point of nonzero parameter is not the identity. -/
theorem steinbergX_ne_one (j : J) {t : k} (ht : t ≠ 0) : G.steinbergX j t ≠ 1 := by
  intro h
  rw [← G.steinbergX_zero j] at h
  exact ht (G.steinbergX_injective j h)

omit [Module.Finite ℤ X] [Module.Free ℤ X] [IsAffine G.H.X.left] [LocallyOfFiniteType G.H.X.hom] in
/-- Conjugation of a normalized root point by a simple Weyl point, with an integral sign. -/
theorem exists_weylPoint_conj_steinbergX_sign (l : b.support) (g₀ : J) :
    ∃ ε : ℤˣ, ∀ t : k, G.weylPoint l * G.steinbergX g₀ t * (G.weylPoint l)⁻¹ =
      G.steinbergX (P.reflectionPerm l g₀) (((ε : ℤ) : k) * t) := by
  obtain ⟨ε, h⟩ := G.exists_weylPoint_conj_rootPt l g₀
  refine ⟨D.steinbergSign (P.reflectionPerm l g₀) * ε * D.steinbergSign g₀, fun t => ?_⟩
  rw [steinbergX, h, steinbergX]
  congr 1
  rcases Int.units_eq_one_or (D.steinbergSign (P.reflectionPerm l g₀)) with h1 | h1 <;>
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or (D.steinbergSign g₀) with h2 | h2 <;>
    simp [h1, h2]

/-- **Conjugation by a simple Weyl point** (Steinberg, *Lectures on Chevalley groups*,
Chapter 3, Lemma 20(b), with `c(α, β) = c(α, -β)` from Lemma 19(a), printed pp. 22–23): there
is a sign `c` with `w_l X_γ(t) w_l⁻¹ = X_{s_l γ}(c t)` and `w_l X_{-γ}(t) w_l⁻¹ = X_{-s_l γ}(c t)`
for every `t`. Here the two signs are shown to agree without Lie algebras: the conjugate of the
Weyl word `w_γ(1)` and Tits's trijection for the Weyl word at `-s_l γ` give two normalizing
opposite factor pairs of the same root point, and such pairs are unique. -/
theorem exists_weylPoint_conj_steinbergX [IsAffineHom G.H.X.hom] [Mono G.t.hom.hom.left]
    (l : b.support) (g₀ : J) :
    ∃ c : kˣ, c * c = 1 ∧ ∀ t : k,
      G.weylPoint l * G.steinbergX g₀ t * (G.weylPoint l)⁻¹ =
          G.steinbergX (P.reflectionPerm l g₀) ((c : k) * t) ∧
        G.weylPoint l * G.steinbergX (opp g₀) t * (G.weylPoint l)⁻¹ =
          G.steinbergX (opp (P.reflectionPerm l g₀)) ((c : k) * t) := by
  obtain ⟨ε₁, h₁⟩ := G.exists_weylPoint_conj_steinbergX_sign l g₀
  obtain ⟨ε₂, h₂⟩ := G.exists_weylPoint_conj_steinbergX_sign l (opp g₀)
  rw [negIndex_apply, reflectionPerm_reflectionPerm_neg] at h₂
  set δ := P.reflectionPerm l g₀ with hδ
  replace h₂ : ∀ t : k, G.weylPoint l * G.steinbergX (opp g₀) t * (G.weylPoint l)⁻¹ =
      G.steinbergX (opp δ) (((ε₂ : ℤ) : k) * t) := h₂
  have hs : ∀ ε : ℤˣ, ((ε : ℤ) : k) = ((signUnit (k := k) ε : kˣ) : k) := fun ε => rfl
  have hsq : ∀ ε : ℤˣ, ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  -- the conjugate of the Weyl word `w_γ(1)`
  have hN : G.weylPoint l * G.steinbergW g₀ 1 * (G.weylPoint l)⁻¹ ∈ normalizerPoints G.t :=
    (normalizerPoints G.t).mul_mem
      ((normalizerPoints G.t).mul_mem (G.weylPoint_mem_normalizerPoints l)
        (G.steinbergW_mem_normalizerPoints g₀ 1))
      ((normalizerPoints G.t).inv_mem (G.weylPoint_mem_normalizerPoints l))
  have hexp : G.weylPoint l * G.steinbergW g₀ 1 * (G.weylPoint l)⁻¹ =
      G.steinbergX δ ((ε₁ : ℤ) : k) * G.steinbergX (opp δ) (-((ε₂ : ℤ) : k)) *
        G.steinbergX δ ((ε₁ : ℤ) : k) := by
    have hw : ∀ a c : rationalPoints G.H, G.weylPoint l * (a * c * a) * (G.weylPoint l)⁻¹ =
        (G.weylPoint l * a * (G.weylPoint l)⁻¹) * (G.weylPoint l * c * (G.weylPoint l)⁻¹) *
          (G.weylPoint l * a * (G.weylPoint l)⁻¹) := by
      intro a c
      group
    rw [steinbergW, hw, h₁, h₂]
    simp only [Units.val_one, inv_one, mul_one, mul_neg]
  -- the opposite root and its nonidentity point
  have hneg : -charOf k (P.root (opp δ)) = charOf k (P.root δ) := by
    rw [negIndex_apply, charOf_root_reflectionPerm_self, neg_neg]
  have ha : charOf k (P.root (opp δ)) ≠ 0 := by
    intro h0
    rw [← charOfHom_apply, ← map_zero (charOfHom k (X := X)), charOfHom_apply] at h0
    exact P.ne_zero (opp δ) (charOf_injective h0)
  have hε₂ : -((ε₂ : ℤ) : k) ≠ 0 := by
    rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp
  have hx := G.steinbergX_mem (opp δ) (-((ε₂ : ℤ) : k))
  have hx1 := G.steinbergX_ne_one (opp δ) hε₂
  have hpmem : ∀ t : k, G.steinbergX δ t ∈
      (RelativeRoot.subgroup G.t (-charOf k (P.root (opp δ)))).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
    intro t
    rw [hneg]
    exact G.steinbergX_mem δ t
  have hp : RelativeRoot.IsOppositeFactorPair G.t (charOf k (P.root (opp δ)))
      (G.steinbergX (opp δ) (-((ε₂ : ℤ) : k)))
      (G.steinbergX δ ((ε₁ : ℤ) : k), G.steinbergX δ ((ε₁ : ℤ) : k)) :=
    ⟨hpmem _, hpmem _, by rw [← hexp]; exact hN⟩
  -- the pair from Tits's trijection at `-δ`
  have hq : RelativeRoot.IsOppositeFactorPair G.t (charOf k (P.root (opp δ)))
      (G.steinbergX (opp δ) (-((ε₂ : ℤ) : k)))
      (G.steinbergX δ ((ε₂ : ℤ) : k), G.steinbergX δ ((ε₂ : ℤ) : k)) := by
    refine ⟨hpmem _, hpmem _, ?_⟩
    have hW := G.steinbergW_mem_normalizerPoints (opp δ) (-(signUnit ε₂))
    rw [steinbergW_eq_opposite, negIndex_negIndex] at hW
    have hinv : -(((-(signUnit (k := k) ε₂))⁻¹ : kˣ) : k) = ((ε₂ : ℤ) : k) := by
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> simp [signUnit]
    have hval : (((-(signUnit (k := k) ε₂)) : kˣ) : k) = -((ε₂ : ℤ) : k) := by
      simp [signUnit]
    rw [hinv, hval] at hW
    exact hW
  have heq := RelativeRoot.IsOppositeFactorPair.eq G.t (isSplitTorus_Tk k P) ha hx hx1 hp hq
  have hc : ((ε₁ : ℤ) : k) = ((ε₂ : ℤ) : k) := G.steinbergX_injective δ (congrArg Prod.fst heq)
  refine ⟨signUnit ε₁, signUnit_mul_self ε₁, fun t => ⟨?_, ?_⟩⟩
  · rw [h₁, coe_signUnit]
  · rw [h₂, coe_signUnit, hc]

omit [IsAffine G.H.X.left] [LocallyOfFiniteType G.H.X.hom] in
/-- Two Weyl words that agree are attached to equal or opposite roots: both induce the
reflection of their root on the torus, and in a reduced root datum a root is determined up to
sign by its reflection. -/
theorem eq_or_eq_opposite_of_steinbergW_eq [Mono G.t.hom.hom.left] {g₀ g₁ : J} {x y : kˣ}
    (h : G.steinbergW g₀ x = G.steinbergW g₁ y) : g₀ = g₁ ∨ g₀ = opp g₁ := by
  have hσ := G.isNormalizingPoint_steinbergW g₀ x
  rw [h] at hσ
  have he := IsNormalizingPoint.unique G.t hσ (G.isNormalizingPoint_steinbergW g₁ y)
  have hrefl : ∀ ξ : X, P.reflection g₀ ξ = P.reflection g₁ ξ := by
    intro ξ
    have h1 := torusAut_inv_comp_charOf k (P.reflection g₁).toAddEquiv ξ
    rw [← he, torusAut_inv_comp_charOf] at h1
    exact charOf_injective h1
  have h2 := hrefl (P.root g₀)
  rw [RootPairing.reflection_apply_self, RootPairing.reflection_apply_root] at h2
  have hdep : ¬ LinearIndependent ℤ ![P.root g₀, P.root g₁] := by
    intro hli
    have h0 : (2 : ℤ) • P.root g₀ + (-P.pairing g₀ g₁) • P.root g₁ = 0 := by
      rw [eq_sub_iff_add_eq] at h2
      calc (2 : ℤ) • P.root g₀ + (-P.pairing g₀ g₁) • P.root g₁
          = P.root g₀ - (-P.root g₀ + P.pairing g₀ g₁ • P.root g₁) := by
            rw [two_smul, neg_smul]
            abel
        _ = 0 := by rw [h2, sub_self]
    have := (LinearIndependent.pair_iff.mp hli _ _ h0).1
    norm_num at this
  rcases RootPairing.IsReduced.eq_or_eq_neg g₀ g₁ hdep with h3 | h3
  · exact Or.inl (P.root.injective h3)
  · refine Or.inr (P.root.injective ?_)
    rw [h3, negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

end Conjugation

end ChevGroup

end ChevalleyData

end Langlands.GroupScheme.SplitExistence
