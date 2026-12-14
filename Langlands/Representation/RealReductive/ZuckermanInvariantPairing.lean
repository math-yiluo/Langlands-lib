import Langlands.Representation.RealReductive.ZuckermanPairingDescent
import Langlands.Representation.RealReductive.ZuckermanHaarForm

/-! # Invariance of the integrated exterior pairing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean RealReductiveGroup
open scoped TensorProduct ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

section Abstract

variable {L V W : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {s : LieSubalgebra ℂ L} {q r : ℕ}

namespace CochainFamily

/-- Apply a coefficient map in every degree. -/
def post (T : V →ₗ[ℂ] W) (f : CochainFamily L V) : CochainFamily L W :=
  fun n => T.compAlternatingMap (f n)

theorem ins_post (T : V →ₗ[ℂ] W) (X : L) (f : CochainFamily L V) :
    ins X (post T f) = post T (ins X f) := rfl

theorem parity_post (T : V →ₗ[ℂ] W) (f : CochainFamily L V) :
    parity (post T f) = post T (parity f) := by
  funext n
  apply AlternatingMap.ext
  intro x
  exact (map_smul T ((-1 : ℂ)^n) (f n x)).symm

theorem post_homogeneous (T : V →ₗ[ℂ] W) (f : L [⋀^Fin q]→ₗ[ℂ] V) :
    post T (homogeneous q f) = homogeneous q (T.compAlternatingMap f) := by
  funext n
  by_cases hn : n = q
  · subst n
    simp [post]
  · apply AlternatingMap.ext
    intro x
    simp [post, homogeneous_ne _ hn]

variable (σ : L →ₗ⋆[ℂ] L) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)

theorem exteriorPair_post (D : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (T U : V →ₗ[ℂ] W)
    (h : ∀ x y, D (T x) (U y) = B x y) (l : List L) (f g : CochainFamily L V) :
    exteriorPair σ D l (post T f) (post U g) = exteriorPair σ B l f g := by
  induction l generalizing f g with
  | nil => exact h _ _
  | cons X l ih => simp only [exteriorPair_cons, ins_post, parity_post, ih]

theorem exteriorPair_skew (T U : Module.End ℂ V)
    (h : ∀ x y, B (T x) y = -B x (U y)) (l : List L) (f g : CochainFamily L V) :
    exteriorPair σ B l (post T f) g = -exteriorPair σ B l f (post U g) := by
  induction l generalizing f g with
  | nil => exact h _ _
  | cons X l ih => simp only [exteriorPair_cons, ins_post, parity_post, ih, neg_add]

end CochainFamily

open CochainFamily

namespace ExteriorPairing

variable (P : ExteriorPairing π s) (T U : Module.End ℂ V)
  (hT : ∀ X v, π X (T v) = T (π X v)) (hU : ∀ X v, π X (U v) = U (π X v))

theorem pairing_invariant (h : ∀ x y, P.B (T x) (U y) = P.B x y)
    (x : relativeLieAlgebraCohomology π s q) (y : relativeLieAlgebraCohomology π s r) :
    P.pairing q r (onCohomology s q T hT x) (onCohomology s r U hU y) = P.pairing q r x y := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  obtain ⟨w, rfl⟩ := (relativeCoboundaries π s r).mkQ_surjective y
  have e := exteriorPair_post P.σ P.B P.B T U h P.args (homogeneous q z.val) (homogeneous r w.val)
  rw [post_homogeneous, post_homogeneous] at e
  exact e

theorem pairing_skew (h : ∀ x y, P.B (T x) y = -P.B x (U y))
    (x : relativeLieAlgebraCohomology π s q) (y : relativeLieAlgebraCohomology π s r) :
    P.pairing q r (onCohomology s q T hT x) y = -P.pairing q r x (onCohomology s r U hU y) := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  obtain ⟨w, rfl⟩ := (relativeCoboundaries π s r).mkQ_surjective y
  have e := exteriorPair_skew P.σ P.B T U h P.args (homogeneous q z.val) (homogeneous r w.val)
  rw [post_homogeneous, post_homogeneous] at e
  exact e

end ExteriorPairing
end Abstract

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hB : R.IsInvariantHermitian d B)
  {s : LieSubalgebra ℂ R.kAlgebra} (hs : ∀ X ∈ s, compactConj R X ∈ s)
  {l : List R.kAlgebra} (hl : CochainFamily.IsBracketList s l) {q r : ℕ}

/-- Exterior pairing with the integrated form on representative functions. -/
def haarExteriorPairing : ExteriorPairing (diagonal d) s where
  σ := compactConj R
  bracket := compactConj_bracket
  stable := hs
  B := haarForm R B
  skew := haarForm_diagonal B hB
  args := l
  good := hl

theorem haarExteriorPairing_group (k : R.maximalCompact) (x : space d s q) (y : space d s r) :
    (haarExteriorPairing B hB hs hl).pairing q r (groupAction d s q k x) (groupAction d s r k y) =
      (haarExteriorPairing B hB hs hl).pairing q r x y :=
  (haarExteriorPairing B hB hs hl).pairing_invariant (rightAction R V k) (rightAction R V k)
    (fun Y => diagonal_rightAction d Y k) (fun Y => diagonal_rightAction d Y k)
    (haarForm_rightAction B k) x y

theorem haarExteriorPairing_lie (X : R.complexLieAlgebra) (x : space d s q) (y : space d s r) :
    (haarExteriorPairing B hB hs hl).pairing q r (lieAction d s q X x) y =
      -(haarExteriorPairing B hB hs hl).pairing q r x (lieAction d s r (R.complexLieConj X) y) :=
  (haarExteriorPairing B hB hs hl).pairing_skew (twisted d X) (twisted d (R.complexLieConj X))
    (fun Y => diagonal_twisted d Y X) (fun Y => diagonal_twisted d Y (R.complexLieConj X))
    ((haarForm_twisted B hB).2 X) x y

/-- The real part of an invariant sesquilinear form suffices for unitarity. -/
theorem unitarizable_of_positive_real_part (ρ : Representation ℂ R.maximalCompact V)
    (hK : ∀ k x y, B (ρ k x) (ρ k y) = B x y)
    (hL : ∀ X x y, B (d X x) y = -B x (d (R.complexLieConj X) y))
    (hp : ∀ x, x ≠ 0 → 0 < (B x x).re) : R.harishChandraPair.IsUnitarizable ρ d := by
  have h := R.isInvariantHermitian_hermitianAverage d B (fun X x => LinearMap.ext (hL X x))
  have he (x : V) : (hermitianAverage B x x).re = (B x x).re := by
    rw [hermitianAverage_apply, Complex.div_ofNat_re, Complex.add_re, Complex.conj_re]
    ring
  let b : Langlands.InvariantPositiveForm ρ := {
    inner x y := hermitianAverage B y x
    conj_inner_symm x y := h.1 _ _
    re_inner_nonneg x := by
      change 0 ≤ (hermitianAverage B x x).re
      rw [he]
      by_cases hx : x = 0
      · simp [hx]
      exact (hp x hx).le
    add_left x y z := map_add _ _ _
    smul_left x y c := map_smulₛₗ (hermitianAverage B y) c x
    definite x hx := by
      by_contra hn
      have hx' : hermitianAverage B x x = 0 := hx
      exact (hp x hn).ne' (by rw [← he, hx', Complex.zero_re])
    invariant k x y := by simp only [hermitianAverage_apply, hK] }
  refine ⟨b, ?_⟩
  rintro _ ⟨Y, rfl⟩ x y
  change hermitianAverage B y (d ((1 : ℂ) ⊗ₜ[ℝ] Y) x) +
    hermitianAverage B (d ((1 : ℂ) ⊗ₜ[ℝ] Y) y) x = 0
  rw [h.2, complexLieConj_tmul, map_one, add_neg_cancel]

/-- Criterion for unitarity allowing a choice of normalization of the exterior pairing. -/
theorem haarExteriorPairing_unitarizable (c : ℂ)
    (hp : ∀ x : space d s q, x ≠ 0 → 0 < (c * (haarExteriorPairing B hB hs hl).pairing q q x x).re) :
    R.harishChandraPair.IsUnitarizable (groupAction d s q) (lieAction d s q) := by
  apply unitarizable_of_positive_real_part (c • (haarExteriorPairing B hB hs hl).pairing q q) _ _ _ hp
  · intro k x y
    simp only [LinearMap.smul_apply, haarExteriorPairing_group]
  · intro X x y
    simp only [LinearMap.smul_apply, haarExteriorPairing_lie, smul_neg]

end Langlands.RealReductive.Zuckerman
