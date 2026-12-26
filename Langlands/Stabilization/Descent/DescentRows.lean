import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Transport and reindexing of the matching sums in global descent -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer

universe u v

/-- Matching at y and at the base point. On each regular row at the base,
`back` indexes the matching terms before transport by y and `ad` is the
permutation induced by the inner automorphism at V. -/
structure DescentRows {A C B : Tests.{u,v}} (M : Matching A B) (N : Matching C B) where
  same : ∀ x : N.regular, x.val ∈ M.regular
  back : ∀ x : N.regular, ↥(N.coeff x).support ≃ ↥(M.coeff ⟨x.val, same x⟩).support
  ad : ∀ x : N.regular, Equiv.Perm ↥(N.coeff x).support

namespace DescentRows

variable {A C B : Tests.{u,v}} {M : Matching A B} {N : Matching C B}

/-- The matching classes X(x) indexing the nonzero terms. -/
abbrev Classes (N : Matching C B) (x : N.regular) := ↥(N.coeff x).support

variable (R : DescentRows M N)

/-- The factor Δ′ on the base matching classes. -/
def factor (x : N.regular) (t : Classes N x) : ℂ :=
  M.coeff ⟨x.val, R.same x⟩ (R.back x t).val

/-- The orbital term after transporting the matching classes by y. -/
def integral (f : A.Test) (x : N.regular) (t : Classes N x) : ℂ :=
  A.orbital (R.back x t).val f

/-- Change of normalization, factor covariance and orbital transport at V.
`c` accounts for the outside places, `i` and `g` are character values at V. -/
def Laws (f : A.Test) (f₀ : C.Test) (c : ℂ) (i g : ℂˣ) : Prop :=
  (∀ x t, R.factor x t = c * N.coeff x t.val) ∧
  (∀ x t, N.coeff x (R.ad x t).val = (↑i⁻¹ : ℂ) * N.coeff x t.val) ∧
  (∀ x t, R.integral f x t = (↑g⁻¹ : ℂ) * C.orbital ((R.ad x).symm t).val f₀)

end DescentRows

open DescentRows

/-- Equations (6), (8) and the inner change of variables on p. 899 of VII.7.8. -/
def DescentRowsStatement : Prop :=
  ∀ (A C B : Tests.{u,v}) (M : Matching A B) (N : Matching C B) (R : DescentRows M N)
    (T : A.Q →ₗ[ℂ] B.Q) (T₀ : C.Q →ₗ[ℂ] B.Q),
    M.IsTransfer T → N.IsTransfer T₀ → N.Determines →
    ∀ (f : A.Test) (f₀ : C.Test) (c : ℂ) (i g : ℂˣ), R.Laws f f₀ c i g →
    (∀ x : N.regular,
      B.eval x.val (T (A.classOf f)) = ∑ t : Classes N x, R.factor x t * R.integral f x t) ∧
    (∀ x : N.regular,
      B.eval x.val (T (A.classOf f)) = c * ∑ t : Classes N x, N.coeff x t.val * R.integral f x t) ∧
    T (A.classOf f) = (c * (↑i⁻¹ : ℂ) * (↑g⁻¹ : ℂ)) • T₀ (C.classOf f₀)

end Langlands.Stabilization.Descent
