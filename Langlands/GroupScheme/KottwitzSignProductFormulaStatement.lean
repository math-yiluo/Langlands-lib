import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Rational.QuasiSplitInnerForm
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Reductive.Basic
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! # Kottwitz's sign of a connected reductive group and its product formula: statement

Kottwitz (1983) attaches to a connected reductive group `G` over a local field a sign
`e(G) = ±1`, and proves that over a global field `∏_v e(G_v) = 1`. This module defines the sign
through Kottwitz's explicit formulas, at nonarchimedean places through split ranks and at real
places through the Killing form, and states the product formula over a number field:

* `kottwitzRankSign`, `kottwitzRealSign`;
* `KottwitzSignProductFormulaStatement`.

See `KottwitzSignProductFormulaStatement.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

namespace Langlands.GroupScheme

open scoped Lie.FieldLie

section Field

variable {k : Type u} [Field k]

/-- The base change `G_K` of a group scheme `G` over `k` to a field extension `K` of `k`. -/
abbrev baseChangeField (G : GroupScheme (Spec (CommRingCat.of k))) (K : Type u) [Field K]
    [Algebra k K] : GroupScheme (Spec (CommRingCat.of K)) :=
  (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G

/-- **Kottwitz's sign through split ranks.** For a group `G` over `k` with a quasi-split
inner-form presentation `q`, the sign `(-1)^{r(G*) - r(G)}`, where `G* = q.model` and `r` is the
split rank. Over a nonarchimedean local field this is Kottwitz's `e(G)`. -/
def kottwitzRankSign {G : GroupScheme (Spec (CommRingCat.of k))} (q : QuasiSplitInnerForm G) :
    ℤˣ :=
  (-1) ^ (((splitRank q.model).toNat : ℤ) - ((splitRank G).toNat : ℤ))

end Field

/-- The positive index of inertia of a bilinear form `B` on a vector space over a field `K`
with a ring homomorphism `φ : K →+* ℝ`: the largest dimension of a subspace on which
`v ↦ φ (B v v)` is positive definite. -/
def positiveInertiaIndex {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (φ : K →+* ℝ) (B : LinearMap.BilinForm K V) : ℕ :=
  sSup {n : ℕ | ∃ W : Submodule K V, Module.finrank K W = n ∧
    ∀ w ∈ W, w ≠ 0 → 0 < φ (B w w)}

section Killing

variable {k : Type u} [Field k]

/-- The positive index of inertia of the Killing form `(X, Y) ↦ tr(ad X ∘ ad Y)` of the Lie
algebra `Lie(G) ⊗_k K` of an affine group `G` over `k`, read through `φ : K →+* ℝ`. -/
def killingPositiveIndex (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (K : Type u) [Field K] [Algebra k K] (φ : K →+* ℝ) : ℕ :=
  positiveInertiaIndex φ
    (LieModule.traceForm K (Additive (lieKernel G K)) (Additive (lieKernel G K)))

end Killing

section RealPlace

variable {F : Type u} [Field F]

/-- **Kottwitz's sign at a real place.** For a group `G` over `F`, a field `K` over `F` with
`φ : K ≃+* ℝ` (a real completion of `F`), and a quasi-split inner-form presentation `q` of `G_K`,
the sign `(-1)^{q(G*) - q(G)}`, where `2 q(G)` is the positive index of inertia of the Killing
form of `Lie(G) ⊗_F K`, the dimension of the symmetric space of the derived group. -/
def kottwitzRealSign (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (K : Type u) [Field K] [Algebra F K] (φ : K ≃+* ℝ) (q : QuasiSplitInnerForm (baseChangeField G K))
    [IsAffineHom q.model.X.hom] : ℤˣ :=
  (-1) ^ (((killingPositiveIndex q.model K φ.toRingHom : ℤ) -
    (killingPositiveIndex G K φ.toRingHom : ℤ)) / 2)

end RealPlace

open Classical in
/-- **Kottwitz (1983), Proposition, printed p. 297: product formula for the sign.** Let `F` be a
number field and `G` a connected reductive group over `F`. Choose a quasi-split inner-form
presentation `qf v` of `G_{F_v}` at every finite place `v` and `qr w` of `G_{F_w}` at every real
place `w`, the models at the real places being affine. Then Kottwitz's sign `e(G_v)` is `1` at
all but finitely many finite places, and `∏_v e(G_v) = 1`, the product running over the finite
and the real places (at complex places `e = 1`). -/
def KottwitzSignProductFormulaStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G)
    (qf : ∀ v : HeightOneSpectrum (𝓞 F), QuasiSplitInnerForm (baseChangeField G (v.adicCompletion F)))
    (qr : ∀ w : {w : InfinitePlace F // w.IsReal},
      QuasiSplitInnerForm (baseChangeField G w.1.Completion))
    (hqr : ∀ w, IsAffineHom (qr w).model.X.hom),
    {v | kottwitzRankSign (qf v) ≠ 1}.Finite ∧
      (∏ᶠ v, kottwitzRankSign (qf v)) *
        ∏ w, (haveI := hG.isAffineHom; haveI := hqr w
          kottwitzRealSign G w.1.Completion (InfinitePlace.Completion.ringEquivRealOfIsReal w.2)
            (qr w)) = 1

end Langlands.GroupScheme
