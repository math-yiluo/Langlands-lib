import Langlands.BaseChange.UnramifiedHecke
import Mathlib.Algebra.Polynomial.Expand

/-!
# The spherical Hecke homomorphism of unramified automorphic induction

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental* (1991), II 3 (printed p. 857), and Henniart–Herb, *Automorphic induction for
`GL(n)`* (1995), 7.8 (printed p. 170). For `G = GL_{rG+1}(F)` and `H = GL_{rH+1}(E)`, the
homomorphism `b : H_G → H_H` of spherical Hecke algebras is defined on Satake transforms by
`X_{ir+j} ↦ ζ^j Y_{i+1}^{1/r}`, `ζ` a primitive `d`-th root of unity: the Satake transform
of `b φ` at `t` is the Satake transform of `φ` at the multiset of all `d`-th roots of the
entries of `t`. `IsUnramifiedInductionHeckeHom` expresses this pullback using
`IsSatakeCharacter` and the Euler-polynomial identity `∏_i (1 - s_i X) = ∏_j (1 - t_j X^d)`.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime]

/-- `b : H_G → H_H` is the spherical Hecke homomorphism of unramified automorphic induction
of degree `d` from `GL_{rH+1}(E)` to `GL_{rG+1}(F)` (Waldspurger 1991, II 3): whenever the
Satake parameters `s` of `GL_{rG+1}(F)` and `t` of `GL_{rH+1}(E)` satisfy
`∏_i (1 - s_i X) = ∏_j (1 - t_j X^d)`, that is, `s` is the multiset of the `d`-th roots of the
entries of `t`, the Satake character of `E` at `t` composed with `b` is the Satake character
of `F` at `s`: `S_H(b φ)(t) = S_G(φ)(s)`. -/
def IsUnramifiedInductionHeckeHom (F : PadicField.{u} p) (E : PadicField.{v} p) (d rG rH : ℕ)
    (b : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH) : Prop :=
  ∀ (s : Eigenvalues (rG + 1)) (t : Eigenvalues (rH + 1))
    (ωF : SphericalHeckeAlgebra F rG →ₐ[ℂ] ℂ) (ωE : SphericalHeckeAlgebra E rH →ₐ[ℂ] ℂ),
    Eigenvalues.eulerPolynomial s = Polynomial.expand ℂ d (Eigenvalues.eulerPolynomial t) →
    IsSatakeCharacter F rG s ωF → IsSatakeCharacter E rH t ωE →
      ωE.comp b = ωF

end Langlands.BaseChange
