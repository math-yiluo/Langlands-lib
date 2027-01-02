# Adjointness for global connecting maps of tori

`TransferTorusAdjunctionStatement` is the arithmetic input suggested by the diagram in Arthur, *A stable trace formula II. Global descent formulas*, §5, pp. 67–71, especially (5.8)–(5.10). For background on the dualities see Kottwitz, *Stable trace formula. Cuspidal tempered terms*, §§3.4–4.4. This formulation fixes conventions for the connecting maps in the Library. It states the required compatibility separately from the existence of the individual dualities.

For each number field $F$ there should exist a natural family $B$ of pointed perfect pairings of Hasse kernels of tori with the locally trivial part of the first cohomology of their dual tori, in the sense of `TorusFamily`. For every exact sequence $1\to R\to T\to D\to 1$ as in `TorusSequence` with $D$ affine, require the following identity. Take any fixed class $b$ in the geometric adelic quotient of $D$ whose connecting class is represented by a Hasse class $k$ of $D$. Write $\nu$ for the boundary in the first cohomology of the geometric adelic quotient of $R$, obtained from a lift $u$ of $b$ by $u\sigma(u)^{-1}$. Take any fixed point $\kappa$ of the dual of $R$ whose dual boundary is a locally trivial class $a$ for the dual of $D$, with sign $s-\sigma s$ for a lift $s$. Then

$$
 \operatorname{tate}_R(\nu)([\kappa]) = B_D(k)(a).
$$

Here `tate` uses the arithmetic fundamental class. Both boundary conditions are relations quantifying over lifts. The statement applies to all such arguments simultaneously. The inverse in the later evaluation of a corrected cocycle arises in `TorusSequence.inverse_pairing` from the inverse boundary. This module neither assumes that later evaluation nor proves the arithmetic input.
