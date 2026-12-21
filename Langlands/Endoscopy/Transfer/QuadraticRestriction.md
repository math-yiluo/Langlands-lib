# The quadratic self-twist on the determinant-one fibre

`Langlands.Endoscopy.Transfer.QuadraticGL2.QuadraticRestrictionStatement` compares matching for the regular elliptic elements of SL₂ with a character-weighted integral on GL₂. It uses the nonsplit calculation of Labesse and Langlands, *L-indistinguishability for SL(2)* (1979), §2, pp. 729–731, especially the full quotient integral in the proof of Lemma 2.1. The explicit disjoint union and measure condition below spell out the comparison in the Library's left-quotient convention. The twisting automorphism is the identity. The character is the quadratic norm character on determinants, the GL₂ situation in Kottwitz and Shelstad, *Foundations of Twisted Endoscopy* (1999), Introduction, p. 1.

## The elliptic datum

Take a characteristic-zero field $F$, a nonsquare $d$, and $E=F[η]$ with $η^2=d$. Assume $[F^×:N E^×]=2$, the local hypothesis in `QuadraticGL2Statement`, and fix a non-norm $u$. The target `EllipticSL2.Torus d` is the kernel of the norm on units. This is the norm-one torus of the elliptic datum `Langlands.Endoscopy.Data.SL2EllipticTorus.datum`. For the identification of the dual side see `Data.SL2NormOneDual`, in particular `dualEmbedding_range_datum` and `normOneLEquiv` for the Weil subgroup stabilizing an embedding of $E$. The model over the field is described in `EllipticSL2.Scheme`. The comparison uses the rational points and the regular matching equation `EllipticSL2.Transfers` directly.

## Quotients and normalization

Write $w=a+bη$ with $Nw=1$ and $b\ne0$. Let $y$ be `toGL (llEmbed w)`, i.e. multiplication by $w$ in the basis $(1,η)$. The two SL₂ representatives $δ_i$ are `orbitRep w u i`, in the order `false` (the basis $(η,1)$) then `true` (its conjugate by $\mathrm{diag}(u,1)$). `Charts` consists of matrices $g_i$ such that $g_i^{-1}yg_i=δ_i$. The first assertion gives existence and, for every such choice, a bijection

$$\coprod_i C_{\mathrm{SL}_2}(δ_i)\backslash\mathrm{SL}_2(F) \longrightarrow C_{\mathrm{GL}_2}(y)\backslash\mathrm{GL}_2(F),\qquad [s]\longmapsto[g_i s].$$

Each map `Charts.piece` is continuous in the indicated topological ring setting. Well-definedness follows from `cosets_eq` and `Charts.conj_mul`.

`Split` fixes the measure convention explicitly. The Haar-compatible GL₂ quotient measure is the sum of the pushforwards of the two specified SL₂ quotient measures, with coefficient one per class. This is the relative normalization used here. No existence or automatic compatibility of independently chosen measures is asserted. `TwistIntegrable` requires integrability on the full quotient for every regular $w$.

## Matching

For an absolute value $v$, scalar $L$, reference $r\in E^×$ and $t\in F^×$ with $t=-\operatorname{im}(r)$, let $V(w)$ be `llFactor v L r w` times the full twisted orbital integral of $f$. With $f_1=f|_{\mathrm{SL}_2}$ the second assertion gives

$$V(w)=κ(t)\,\mathrm{baseFactor}(v,L,w)\bigl(O_{δ_{\rm false}}(f_1)-O_{δ_{\rm true}}(f_1)\bigr).$$

The sign of $t$ includes the basis permutation. In particular `Transfers` for $f_1$ and a torus function $g$ holds exactly when $g(w)=V(w)$ for all regular $w$. The statement concerns values and matching on this locus. It imposes no regularity on $g$ at the two excluded points.
