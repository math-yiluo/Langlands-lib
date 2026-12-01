# The projected compact and the Iwasawa height on a standard Levi

Module `Langlands.Global.AdelicProjectedLeviIwasawaHeight` works with a standard
parabolic \(P\) in a connected reductive group \(G\) over a number field, its
Levi \(M\), and the Levi projection \(\pi\). It uses the minimal standard
parabolic \(P_0\) of \(G\) and the minimal standard parabolic of \(M\) defined
by the common maximal split torus and generic cocharacter.

`StandardParabolicFamily.projectedLeviCompact` is the subgroup
\(\pi(P(\mathbb A)\cap K)\) of \(M(\mathbb A)\). The proof of compactness
takes the preimage of \(K\) along the closed embedding on adelic points and
then takes its continuous image under \(\pi\).

`StandardParabolicFamily.projectedLevi_isIwasawaCompact` starts from the
ambient Iwasawa factorization of a Levi point \(m=p_0 k\). The proof factors
\(p_0\) through \(P\) and uses the radical-first coordinates there. The outer
radical lies in \(P_0\), so the image of the Levi coordinate lies in \(P_0\)
as well. The intrinsic minimal parabolic is the pullback of \(P_0\) to \(M\).
Also \(k=p_0^{-1}m\) lies in \(P(\mathbb A)\cap K\). Projecting the
factorization gives \(m=\pi(p_0)\pi(k)\) in \(M(\mathbb A)\).

`StandardParabolicFamily.height_map_levi_eq_projected` compares the two
minimal Iwasawa heights in the real cocharacter space of the common torus.
Left multiplication by the outer radical preserves the ambient height.
After removing that factor, the two heights are computed using the same
intrinsic minimal parabolic point, mapped to \(P_0\) on the ambient side.
The map between the minimal parabolics intertwines their torus inclusions.
Pulling a rational character back along it preserves its restriction to the
torus and intertwines the character logarithms. Bijectivity of character
restriction and the perfect pairing on the torus then give equality of
heights.

## Source

J. Arthur, *An introduction to the trace formula* (2005), printed pp. 23–24
(volume PDF pp. 35–36), gives the ambient Iwasawa decomposition and the
height formula \(H_P(nmk)=H_{M_P}(m)\). The projected compact and the
comparison for the minimal heights are deductions from these
factorizations and character functoriality. The registered volume is
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
