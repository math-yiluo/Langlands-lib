# Image of transfer to the real elliptic torus in SL₂

For a nonsquare real $d$, `realEvenTests d` is the complex subspace of smooth tests on the norm-one ellipse fixed by $z\mapsto z^{-1}$. Theorems `mem_range_realTransfer` and `range_realTransfer` identify this space with the image of `realTransfer a μ dt t` for arbitrary nonzero character and pinning parameters $a,t$ and Haar measures on the group and the torus. This concerns a single elliptic torus. The calculation uses the normalization of `RealNormalizedTransfer`, based on the elliptic orbital difference in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1), p. 59. The image calculation below is derived here.

Inversion invariance follows from `realTransfer_inv`. Conversely let $g$ be invariant, put $B=\sqrt{-d}>0$, and write $z=u+b\eta$ with $\eta^2=d$. The lemma `exists_scaled_extension` takes a smooth extension in the original coordinates, composes with $(u,w)\mapsto (u,w/B)$ and applies the compact extension lemma. This gives a compactly supported smooth $H$ with $H(u,Bb)=g(z)$.

Apply `RealSheets.exists_transverse` to $H$ and restrict the resulting compact smooth test to the group. For $b\ne 0$, `RealSheets.Transverse.integral_eq` evaluates its sheet integral as
$$-2\pi\big(H(u,Bb)+H(u,-Bb)\big)=-4\pi g(z).$$
Thus its transfer equals $C g$ on the regular locus and by continuity on the whole ellipse, including both central elements. The scalar $C$ is $-4\pi$ times the coefficient in `RealSheets.transferPlane`. Its factors are nonzero by the squares of the norm weight and real Tate constant, positivity of $B$ and the plane Haar scale, and positive finite torus mass. Multiplication of the group test by $C^{-1}$ realizes $g$.
