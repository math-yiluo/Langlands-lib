# Away frame families from `ℓ`-adic frames with arbitrary similitude factors

The structure `AwayFrameFamily` of
`Langlands/Shimura/PEL/HarrisAwayFrameAssembly.lean` asks for \(\ell\)-adic
Weil frames whose form identities all use integral trivializations of the
\(\ell\)-adic Tate twists, scaled by a single prime-to-\(p\) finite-adelic
unit. An \(\ell\)-adic Weil frame in the Library (`PrimeWeilHom0Frame`)
only asserts that some \(\mathbb Q_\ell\)-linear isomorphism
\(t:\mathbb Q_\ell\cong\mathbb Q_\ell(1)\) carries the reference form to
the Weil form. This module shows how to remove that gap. Compared with a
chosen integral trivialization \(\tau\), such a \(t\) is multiplication by
a scalar \(c\in\mathbb Q_\ell^\times\). The scalar \(c\) is an
\(\ell\)-adic unit whenever the frame is integral, both sides are
self-dual, and the reference form takes a nonzero value on the lattice.
Without the last condition the claim fails: in rank zero every
\(c\neq 0\) occurs. The module
then builds an `AwayFrameFamily` from \(\ell\)-adic frames at all retained
places.

## A unit criterion

In `Langlands.Algebra.PadicLattice`, for a prime \(\ell\):

- `mem_range_algebraMap_iff_norm_le_one`: an element of \(\mathbb Q_\ell\)
  lies in \(\mathbb Z_\ell\) exactly when its norm is at most one.
- `eq_zero_of_inv_smul_mem`: let \(\psi\) be a \(\mathbb Q_\ell\)-bilinear
  form on a \(\mathbb Q_\ell\)-vector space \(M\) and \(L\subseteq M\) a
  set with \(\ell^{-1}L\subseteq L\) on which \(\psi\) takes values in
  \(\mathbb Z_\ell\). Then \(\psi\) vanishes on \(L\times L\). Indeed
  \(\ell^{-n}x\in L\) for all \(n\), so
  \(\ell^n\lVert\psi(x,y)\rVert\le 1\) for all \(n\).
- `norm_eq_one_of_selfDual`: suppose \(L\) is self-dual both for \(\psi\)
  and for \(c\,\psi\) (\(x\in L\) if and only if \(\psi(x,L)\), resp.
  \(c\,\psi(x,L)\), lies in \(\mathbb Z_\ell\)) and \(\psi(x_0,y_0)\neq 0\)
  for some \(x_0,y_0\in L\). Then \(\lVert c\rVert=1\). If
  \(\lVert c\rVert<1\), then \(\lVert c\rVert\le\ell^{-1}\), and the
  second self-duality gives \(\ell^{-1}L\subseteq L\). If
  \(\lVert c\rVert>1\), the same argument with \(c^{-1}\) and the first
  self-duality applies. Both cases contradict `eq_zero_of_inv_smul_mem`.

## Adelic scalars from `ℓ`-adic components

In `Langlands.Global.PrimeToFiniteAdeleCoordinates`:

- `ofPadicScalar p c h` is the prime-to-\(p\) finite adele whose component
  at each retained place \(v\) is \(c_v\in\mathbb Q_\ell\),
  \(\ell=\) `placePrime p v`, provided \(\lVert c_v\rVert\le 1\) for
  almost all \(v\) (`padicEval_ofPadicScalar`).
- `unitOfPadic p c hc h` is the corresponding unit when all \(c_v\) are
  nonzero and \(\lVert c_v\rVert=1\) for almost all \(v\)
  (`padicEval_unitOfPadic`). Its inverse has components \(c_v^{-1}\).

## Similitude factors of frames

In the setting of the Library's Weil frames (an abelian scheme \(A\) over
\(S\) with dual-scheme data, an \(S\)-scheme \(T\), a rational homomorphism
\(\lambda\) to the dual, an action \(i\) of a \(\mathbb Q\)-algebra \(B\),
and a \(B\)-module \(V\) with a form \(\psi\)), let \(f\) be an
\(\ell\)-adic Weil frame and \(\tau\) a \(\mathbb Z_\ell\)-linear
isomorphism \(\mathbb Z_\ell\cong\) `TateTwist.Integral Γ(T, ⊤) ℓ`, with
rational extension \(\tau_{\mathbb Q}=\) `primeTwistTrivialization ℓ τ`.

- `frameScale … ℓ f τ` is \(c=\tau_{\mathbb Q}^{-1}(t(1))\), where \(t\)
  is the trivialization chosen from the frame's form compatibility.
- `form_frameScale`:
  \(e_{\ell,\lambda}(f x,f y)=\tau_{\mathbb Q}\bigl(c\,\psi_{\mathbb Q_\ell}(x,y)\bigr)\).
- `frameScale_ne_zero`: \(c\neq 0\).
- `norm_frameScale`: suppose \(f\) carries a set
  \(L\subseteq\mathbb Q_\ell\otimes V\) exactly onto the integral
  \(\ell\)-adic Tate image \(\Lambda\), \(L\) is self-dual for
  \(\psi_{\mathbb Q_\ell}\), \(\Lambda\) is self-dual for
  \(\tau_{\mathbb Q}^{-1}\circ e_{\ell,\lambda}\), and
  \(\psi_{\mathbb Q_\ell}\) does not vanish on \(L\). Then
  \(\lVert c\rVert=1\). Through \(f\), the self-duality of \(\Lambda\)
  becomes the self-duality of \(L\) for \(c\,\psi_{\mathbb Q_\ell}\), and
  `norm_eq_one_of_selfDual` applies.

## Families

For a finite \(\mathbb Q\)-basis \(b\) of \(V\), let \(L_\ell\) be the
\(\mathbb Z_\ell\)-span of the lattice spanned by \(b\).

- `AwayFrameFamily.exists_basis_ne_zero`: a nonzero form takes a nonzero
  value on a pair of basis vectors.
- `AwayFrameFamily.ofFrames p b frame integral twist hψ hLat hΛ` is an
  `AwayFrameFamily` with the given frames and twist trivializations. The
  hypotheses are:
  - \(\ell\)-adic frames at all retained places, carrying \(L_\ell\)
    exactly onto the integral Tate image at almost every place;
  - integral twist trivializations at all places;
  - \(\psi\neq 0\);
  - \(L_\ell\) is self-dual for \(\psi_{\mathbb Q_\ell}\) at almost every
    place;
  - the integral Tate image is self-dual for the Weil form read through
    the twist trivialization at almost every place.

  Its scale is `unitOfPadic` of the similitude factors `frameScale`. These
  are units at almost every place by `norm_frameScale`, applied to the
  basis vectors of `exists_basis_ne_zero`. The form identity of the family
  is `form_frameScale`.

## Origin

A similitude between self-dual lattices, for a form that does not vanish
on the lattice, has a unit multiplier. This is standard. In R. Kottwitz,
Points on some Shimura varieties over finite fields, J. Amer. Math. Soc. 5
(1992), §5, pp. 389–391, the module \(V\) is nonzero with a nondegenerate
alternating form. There, the isomorphisms whose \(K^p\)-orbits form
prime-to-\(p\) level structures carry one form to a multiple of the
other by a similitude factor in \((\mathbb A^p_f)^\times\). Here the
multiplier lemma is used to write that factor through integral twist
trivializations. The formulation and the proofs are those of this module.
