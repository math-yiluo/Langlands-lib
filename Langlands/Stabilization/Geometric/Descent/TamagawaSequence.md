# Character indices in the stable weight

Arthur, *A stable trace formula II*, §2, p. 27, compares the ratios in (1.7) by applying Kottwitz, *Stable trace formula, cuspidal tempered terms*, §5, (5.2.3), to the ambient group and the descendant. Kottwitz gives the component sequence on p. 626 and uses Lemma 4.3.2(a) for the localization kernels. The present argument starts from those arithmetic inputs for each of the two extensions. It uses the dual-centre expression `tamagawaFactor` throughout.

For an extension $Z\to H\to G$, `TamagawaSequence` records the central quotient, an exact sequence

$$X^*(H)_F\longrightarrow X^*(Z)_F\longrightarrow
\pi_0(Z(\widehat G)^\Gamma)\longrightarrow\pi_0(Z(\widehat H)^\Gamma)\longrightarrow 0,$$

and an equivalence on the degree-one localization kernels of the dual centres. The first map is restriction of rational characters. The other two maps and the equivalence are data with the indicated properties. The sufficiency argument uses only exactness and the equivalence, so it does not need a functorial choice of these maps.

The cokernel of restriction is isomorphic to the image of the boundary. This proves its order is positive by finiteness of the lower component group. Counting the kernel of the surjection on components and dividing by the common order of the localization kernels proves `factor`, the index formula (5.2.3) for these data.

For an upper descendant $E\to H$ containing the same kernel, `index_eq` proves that surjectivity of $X^*(H)_F\to X^*(E)_F$ gives equal images in $X^*(Z)_F$. Thus `ratio` cancels a common nonzero index from the two factors, with the inverse on the descendant. Restriction surjectivity and existence of the two sets of arithmetic data are hypotheses. In particular this argument does not deduce surjectivity from ellipticity.
