# Optimal-point domination of Lie lattices in one apartment

`Langlands.Geometry.Building.apartmentOptimalPointDomination` proves
`ApartmentOptimalPointDominationStatement`. For every point \(z\) in the closed
chamber and every real depth \(s\), the theorem finds an index \(S\) of the
supplied choice family whose point \(x_S\) satisfies
\(\mathfrak g_{z,s} \subseteq \mathfrak g_{x_S,s}\).

Let \(\ell\) be the least positive rational period of the actual affine roots
and \(\Sigma\) the finite nonempty chamber strip. For each affine root
\(\psi\), Lean sets \(n=\lfloor\psi(c)/\ell\rfloor\) at the regular
representative \(c\). The root \(\theta=\psi-n\ell\) has value strictly between
\(0\) and \(\ell\) at \(c\). Integer-shift stability makes both \(\theta\) and
\(\theta-\ell\) roots. Their signs on the chamber place \(\theta\) in
\(\Sigma\), and their weak signs on the closure give \(0\le\theta\le\ell\).

At the cutoff \(t=\operatorname{shiftedIndex}(s)\), use
\(k=\lceil t/\ell\rceil-1\), so \(k\ell<t\le(k+1)\ell\). If
\(\psi(z)=\theta(z)+n\ell\ge t\), the upper strip bound forces \(n\ge k\).
For \(n>k\) the lower strip bound gives \(\psi(x)\ge t\) on the whole closed
chamber. For \(n=k\) use the subset of \(\Sigma\) with
\(\theta(z)+k\ell\ge t\). At its chosen optimizer the minimum of the root
values is at least the minimum at \(z\), so all these inequalities survive.
When the subset is empty any singleton in \(\Sigma\) gives a suitable choice.

The centralizer submodule depends only on the cutoff. Each affine-root
submodule contributing at \(z\) contributes at \(x_S\), giving inclusion
of the suprema that define `lieFiltration`. At real depth \(s\),
`mem_lieFiltrationReal` applies this inclusion to each scalar multiple
tested at `shiftedIndex s`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 13.4.4,
printed pp. 473–474 and PDF pp. 504–505. The Lean proof implements the
fixed-chamber argument with a cutoff determined directly by the ceiling.
The registered source `kaletha-prasad-2023-bruhat-tits-new-approach` has
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The authors' corrections of 1 November 2024 list the Chapter 13 changes on
PDF p. 49. The source `kaletha-prasad-2024-corrections` has SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
