# The equivariant defect of a normalization

Let \(K\) be a field, \(y:Y\to\operatorname{Spec}K\) a scheme over \(K\) and
\(\xi:Z\to Y\) a morphism of schemes. With
\(Q=\xi_*\mathcal O_Z/\mathcal O_Y\) the module `normalizationQuotient ξ` of
`Langlands.AlgebraicGeometry.SimultaneousNormalizationInvariants`, this file
defines, for a group \(\Gamma\) acting on \(Y\) over \(K\) and on \(Z\)
compatibly with \(\xi\), and a \(K\)-linear representation \(V\) of
\(\Gamma\), the number
\[
\dim_K\bigl(V\otimes_K H^0(Y,\xi_*\mathcal O_Z/\mathcal O_Y)\bigr)^{\Gamma}.
\]

It is the expression of B. C. Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), Corollaire 4.9.4 (printed p. 70; source
`ngo-2010-fundamental-lemma-published`), for the
invariant \(\delta_a\):
\[
\delta_a=\dim H^0\bigl(\bar X,\ \mathfrak t\otimes_{\mathcal O_{\bar X}}
(\pi^\flat_{a*}\mathcal O_{\tilde X^\flat_a}/\pi_{a*}\mathcal O_{\tilde X_a})\bigr)^W ,
\]
with \(Y=\tilde X_a\) the cameral curve, \(Z=\tilde X^\flat_a\) its
normalization, \(V=\mathfrak t\) and \(\Gamma=W\) (or \(W\rtimes\Theta\) for
the cameral cover trivialising a quasi-split form, as in Ngô 4.8). Ngô's
expression is the one of this file after two standard identifications, which
this file does not formalise: since \(\pi_a:\tilde X_a\to\bar X\) is finite,
hence affine, \(\pi_{a*}\) is exact and
\(H^0(\bar X,\pi_{a*}Q)=H^0(\tilde X_a,Q)\); and since \(\mathfrak t\) is a
finite-dimensional vector space,
\(H^0(\bar X,\mathfrak t\otimes\mathcal F)=\mathfrak t\otimes H^0(\bar X,\mathcal F)\).
The file defines the expression only; it proves nothing about \(\delta_a\).

## Transport along a commutative square

For morphisms \(\xi:Z\to Y\), \(\xi':Z'\to Y'\), \(f:Y\to Y'\), \(f':Z\to Z'\)
with \(\xi'\circ f'=f\circ\xi\) (in Lean `h : f' ≫ ξ' = ξ ≫ f`):

- `pushforwardStructureTransport ξ ξ' f f' h`: the morphism of
  \(\mathcal O_{Y'}\)-modules
  \(\xi'_*\mathcal O_{Z'}\to f_*\xi_*\mathcal O_Z\), the image under
  \(\xi'_*\) of \(\mathcal O_{Z'}\to f'_*\mathcal O_Z\) followed by the
  identifications
  \(\xi'_*f'_*\mathcal O_Z=(\xi'\circ f')_*\mathcal O_Z=(f\circ\xi)_*\mathcal O_Z=f_*\xi_*\mathcal O_Z\)
  given by `Scheme.Modules.pushforwardComp` and
  `Scheme.Modules.pushforwardCongr` (on sections it pulls functions back
  along \(f'\)).
- `structureToPushforward_comp_pushforwardStructureTransport` (proved): it is
  compatible with the structure morphisms, i.e. the two composites
  \(\mathcal O_{Y'}\to\xi'_*\mathcal O_{Z'}\to f_*\xi_*\mathcal O_Z\) and
  \(\mathcal O_{Y'}\to f_*\mathcal O_Y\to f_*\xi_*\mathcal O_Z\) agree.
- `normalizationQuotientTransport ξ ξ' f f' h`: the induced morphism of
  cokernels
  \(\xi'_*\mathcal O_{Z'}/\mathcal O_{Y'}\to f_*(\xi_*\mathcal O_Z/\mathcal O_Y)\).

## The vector space of global sections

- `structureRingHom y`: the ring homomorphism
  \(K\to\Gamma(Y,\mathcal O_Y)\) given by \(y\).
- `NormalizationDefectSections y ξ`: the global sections
  \(H^0(Y,\xi_*\mathcal O_Z/\mathcal O_Y)\) (sections over \(\top\) of
  `normalizationQuotient ξ`), as a \(K\)-vector space through
  `structureRingHom y`. The morphism \(y\) is an argument only to fix this
  \(K\)-structure.
- `normalizationDefectMap e e' h hy`: for an endomorphism \(e\) of \(Y\) over
  \(K\) (`hy : e ≫ y = y`) with a lift \(e'\) to \(Z\)
  (`h : e' ≫ ξ = ξ ≫ e`), the \(K\)-linear map \(e^*\) of
  \(H^0(Y,\xi_*\mathcal O_Z/\mathcal O_Y)\) given on global sections by
  `normalizationQuotientTransport ξ ξ e e' h`; on the image of a function
  \(s\) on \(Z\) it is the image of \(s\circ e'\).

## The defect

The data are a group \(\Gamma\), homomorphisms `ρ : Γ →* Aut Y` and
`σ : Γ →* Aut Z` with \(\xi\circ\sigma(g)=\rho(g)\circ\xi\) and
\(y\circ\rho(g)=y\) for all \(g\) (`hσ`, `hρ`), and a homomorphism
`τ : Γ →* (V ≃ₗ[K] V)`. In Mathlib's `Aut`, the product \(gh\) acts as
\(\rho(g)\circ\rho(h)\), so \(\Gamma\) acts on \(Y\) on the left, and on
sections by \(g\cdot s=\rho(g^{-1})^*s\).

- `normalizationDefectInvariants K y ξ ρ σ hσ hρ τ`: the subspace of
  \(V\otimes_K H^0(Y,\xi_*\mathcal O_Z/\mathcal O_Y)\) of vectors fixed by
  \(\tau(g)\otimes\rho(g^{-1})^*\) for every \(g\in\Gamma\), the pullback
  being `normalizationDefectMap` for \(\rho(g^{-1})\) and its lift
  \(\sigma(g^{-1})\).
- `equivariantNormalizationDefect K y ξ ρ σ hσ hρ τ`: its dimension
  (`Module.finrank`; by Mathlib's convention this is \(0\) if the space is
  infinite-dimensional; when \(Y\) is proper over \(K\) and \(\xi\) is
  finite, \(Q\) is coherent and the space is finite-dimensional).
