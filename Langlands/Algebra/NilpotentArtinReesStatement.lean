import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # The Artin–Rees property of the augmentation ideal of `U(𝔫)`, `𝔫` nilpotent -/

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

universe u v w

/-- **Artin–Rees for a nilpotent Lie algebra** (Wallach 1988, 0.6.3–0.6.4, printed
pp. 14–15, for the ideal `I = 𝔫 U(𝔫)`). Let `𝔫` be a finite-dimensional nilpotent Lie
algebra over a field `k` and `M` an `𝔫`-module that is finitely generated over `U(𝔫)`, that
is, `M` is the `𝔫`-submodule `LieSubmodule.lieSpan` of a finite set. For
every `𝔫`-submodule `N` of `M` there is `p` such that `𝔫^{p+j} M ∩ N = 𝔫^j (𝔫^p M ∩ N)`
for all `j`, where `𝔫^j V` is the `j`-th term `V.lcs j` of the lower central series
(`𝔫^0 V = V`, `𝔫^{j+1} V = ⁅𝔫, 𝔫^j V⁆`). -/
def NilpotentArtinReesStatement (k : Type u) [Field k] (L : Type v) [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] [LieRing.IsNilpotent L] : Prop :=
  ∀ (M : Type w) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M],
    (∃ S : Finset M, LieSubmodule.lieSpan k L (S : Set M) = ⊤) →
    ∀ N : LieSubmodule k L M, ∃ p : ℕ, ∀ j : ℕ,
      (⊤ : LieSubmodule k L M).lcs (p + j) ⊓ N = ((⊤ : LieSubmodule k L M).lcs p ⊓ N).lcs j

end Langlands.Algebra.UniversalEnveloping
