# The exact Levi model of the minimal shell

## Setting

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\) with maximal split torus \(T\), and a subgroup \(K\) of \(G(\mathbb A)\) that is an Iwasawa compact for the minimal standard parabolic (`IsIwasawaCompact`: \(K\) is compact and \(G(\mathbb A)=P_0(\mathbb A)K\)). Throughout, the standard index is the minimal one, \(J=\emptyset\), with parabolic \(P_0\), unipotent radical \(U_0\) and Levi \(M_0\). Write

- \(Y=P_0(F)\backslash G(\mathbb A)^1\) for the quotient of the norm-one group of \(G\) by the image of the norm-one rational points of \(P_0\) (`parabolicRationalNormOneSubgroup`);
- \(Q=M_0(F)\backslash M_0(\mathbb A)^1\) for the norm-one rational quotient of \(M_0\), with the quotient Haar measure `normOneRationalQuotientHaarMeasure` \(dm\);
- \(dk\) for the normalized Haar probability measure on \(K\) (`compactHaarProbability`);
- \(X=\mathbb R^{\Delta_0}\) for the projected coroot coordinates of the positive relative split points \(b\) of \(P_0\), through the homeomorphism \(e\) (`relativeSplitCoordinatesEquiv`), with Lebesgue measure.

For \(f:Y\to\mathbb C\), the normalized shell slice `normalizedCharacteristicShellLeviFunction` is
\[
 f^{\mathrm{nor}}(b,k,m)=\delta_{P_0}^{1/2}(b)^{-2}\,f\bigl(P_0(F)\,b\,m\,k\bigr),
\]
where \(\delta_{P_0}^{1/2}(b)\) is the half-modulus of \(P_0\) at the relative split point of \(b\) and \(b\,m\,k\) is the shell representative `characteristicShellRepresentative` with trivial unipotent coordinate, the product of the images of \(b\) and of a norm-one representative of \(m\) in \(G(\mathbb A)\), times \(k\).

For a cutoff \(T'\) and an increment \(S\) in the real cocharacter space of \(T\), the split shell `characteristicCorootSplitShell` \(\mathcal S(T',S)\subset X\) consists of the coordinates \(y\) whose split vector \(Y=\sum_\alpha y_\alpha\check\alpha_{0}\) (`relativeSplitVector`, with the projected simple coroots \(\check\alpha_0\)) lies in the real coroot span and in \(\mathfrak a_{0}\), satisfies \(\alpha(Y-\pi T')>0\) for every simple root \(\alpha\), and satisfies \(\varpi_\alpha(Y-\pi(T'+S))\le 0\) for every fundamental weight \(\varpi_\alpha\); here \(\pi\) is the projection onto the split part (`levelProjection`). These are the conditions of `characteristicSplitShell` for the index \(J=\emptyset\), whose complement in the simple roots is all of \(\Delta_0\).

## Statements

`characteristicLeviHeightRegion_bot_eq_univ`: for all cutoffs \(T_0,T'\), the characteristic Levi height region of the minimal index is all of \(Q\).

`MinimalShellLeviModelIntegralsStatement`: let \(f:Y\to\mathbb C\) be continuous, \(d\) a unitary pairing expansion on \(J=\emptyset\) (`UnitaryPairingExpansion`: a finite set of exponents \(\lambda\) with \(\operatorname{Re}\lambda=0\) and polynomial coefficients \(P_\lambda\) in the coroot coordinates, with value \(d(y)=\sum_\lambda e^{\sum_\alpha y_\alpha\langle\lambda,\check\alpha\rangle}P_\lambda(y)\) given by `UnitaryPairingExpansion.eval`), \(T'\) in the real coroot span and \(S\) arbitrary. Assume that for every \(y\in X\)
\[
 \int_{K\times Q} f^{\mathrm{nor}}(e^{-1}y,k,m)\,d(dk\otimes dm)=d(y).
\]
Then

1. for \(dk\)-almost every \(k\), \(y\mapsto\int_Q f^{\mathrm{nor}}(e^{-1}y,k,m)\,dm\) is Lebesgue integrable on \(\mathcal S(T',S)\);
2. \(k\mapsto\int_{\mathcal S(T',S)}\int_Q f^{\mathrm{nor}}(e^{-1}y,k,m)\,dm\,dy\) is \(dk\)-integrable;
3. \(\displaystyle\int_K\int_{\mathcal S(T',S)}\int_Q f^{\mathrm{nor}}(e^{-1}y,k,m)\,dm\,dy\,dk\) equals the diagonal relative face integral `UnitaryPairingExpansion.relativeFaceIntegral` of \(d\) from \(J\) to itself at \(T',S\).

## Proof

For the height region, every class \(q\in Q\) is the class of its chosen norm-one representative. `minimalHeight_normOneLevi_mem` puts the minimal height of that representative in the coroot subspace of \(J\), which is the membership condition of the characteristic Levi chamber (`characteristicLeviChamber`). Its remaining inequalities range over the roots of \(J\), and there are none.

For the integrals, `continuous_minimalShellSlice` shows that \((y,k,q)\mapsto f^{\mathrm{nor}}(e^{-1}y,k,q)\) is jointly continuous on \((X\times K)\times Q\). Since \(\mathrm{id}\times(M_0(\mathbb A)^1\to Q)\) is an open quotient map, it suffices to check continuity on \((X\times K)\times M_0(\mathbb A)^1\). There the slice is the product of the inverse square of the continuous half-modulus character with \(f\) composed with the continuous representative \(b\,m\,k\) and the quotient map.

\(K\) is compact and second countable, \(Q\) is compact (`compactSpace_normOneRationalQuotient_bot`), \(dk\) is a probability measure and \(dm\) is finite. `relativeSplitBaseChart` shows that the split shell agrees Lebesgue-almost everywhere with a compact set, since \(T'\) lies in the coroot span. The general lemma `continuous_splitShell_fubini` then applies to a continuous function on \((X_1\times X_2)\times X_3\) with \(X_2,X_3\) compact and a set \(S\subset X_1\) almost equal to a compact set. The function is integrable on the compact product, so Tonelli–Fubini gives conclusions 1 and 2 and the identity
\[
 \int_K\int_{\mathcal S}\int_Q f^{\mathrm{nor}}\,dm\,dy\,dk=\int_{\mathcal S}\int_{K\times Q} f^{\mathrm{nor}}\,d(dk\otimes dm)\,dy .
\]
The hypothesis replaces the inner integral by \(d(y)\). The diagonal face identity `relativeFaceIntegral_self_eq_integral` gives \(\int_{\mathcal S}d(y)\,dy=\) the diagonal relative face integral of \(d\).

## Source

This is the minimal-index case of the Levi-level integral in the proof of Delorme's Lemma 7.2, journal pp. 25–29, (7.13)–(7.16). At the minimal index the Levi cutoff imposes no condition, and the shell integral of the pairing data is the face term with the same index. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
