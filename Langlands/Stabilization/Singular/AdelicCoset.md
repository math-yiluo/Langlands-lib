# Fixed cosets and the Hasse principle

Let $D$ be a simply connected semisimple group over a number field $F$,
$B=\bar F\otimes_F\mathbb A_F$, and $\delta:D(\bar F)\to D(B)$ the
diagonal map. For $g\in D(B)$, `AdelicCosetStatement` asserts that
$$
g\sigma(g)^{-1}\in\delta D(\bar F)\quad\text{for every }\sigma
\quad\Longleftrightarrow\quad
g\in \delta D(\bar F)\,D(\mathbb A_F),
$$
where the two factors on the right use the two inclusions into $B$.
Thus a Galois fixed coset in $D(\bar F)\backslash D(B)$ has an adelic
representative.

This is the Hasse principle step of Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), §6.2, p. 382, applied there with
$D=G_{\mathrm{sc}}$ and no $E_8$ factors. The statement uses the
simply connected Hasse principle over number fields in its general
form, which also covers $E_8$. There is no regularity hypothesis on a
centralizer in this descent step.
