# Local representation at a measured equisingular orbit

`MeasuredLocalityLaws` gives the measured induction step for Mœglin–Waldspurger, volume 1, II.1.7(4), p. 199, with the point formula of II.1.2, pp. 185–186, and the extension and recursion of II.1.5–6, pp. 194–198.

Fix a point family, its compatible point measures and a presentation of the geometric space by the resulting normalized orbital distributions $d_y$. Use the quotient measure on $M(F)\backslash G(F)$ compatible with the given Haar measures. It is assumed s-finite. The ambient group is the member indexed by $g$. The measured form is `P.weighted g`, obtained from the modified limits. For the proper rows `R` there is a realization of their spectral maps with the following property whenever the resulting difference descends to the invariant quotient.

* Near $p$ require equisingularity, identification of the neutral centralizer with the image of the Levi centralizer, and empty correction roots. The absolute discriminants of the semisimple parts satisfy $D_G^{1/2}=rD_M^{1/2}$ with one scalar $r$. The bottom convex hull weight in these charts agrees with the one at $p$ for all conjugating elements.
* The proper terms extend the indicated lower compact rows with finite height dependence. Assume the compact height identity at nearby points and the local representation conclusion on each proper row for each compact class. These are the lower row inputs to this step.

Then there is a complex linear map $T:I(G,\omega)\to I(M,\omega)$ on the twisted invariant test quotients. For each class $x$ there is a compact representative $f'$ of $T x$ and an open neighborhood $V$ of $p$ with

$$I_M^G(d_y,x)=O_y^M(f')\qquad(y\in V).$$

The orbital integral on the right uses the same centralizer Haar measure transported into $G$ and the Levi discriminant. Moreover $I_M^G(\delta,x)=\delta(T x)$ for a geometric input carried by $O$ whenever every orbit meeting $\overline O$ meets $V$. The closure matters because the presentation uses generators at points of $\overline O$. No common neighborhood for all classes is asserted.

`WeightedPadic` supplies the premises `PaleyWienerRealizationStatement`, `WeightedCharacterPhiStatement` and `HeightCoordinatesStatement`. The other premises belong to `TraceFormula.Local`, namely `EquisingularCriterionStatement`, `EquisingularSupportStatement`, `ArthurRegularityStatement` and `ArthurRecoveryStatement`.
