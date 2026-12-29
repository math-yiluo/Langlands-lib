# Relative factor laws for a fixed simultaneous z-extension

`Weil.ZRelativeFactorStatement` states the single-valuedness and cocycle
identity of the relation defined in `WeilZExtension`. It combines the
relative transfer factor of Langlands and Shelstad, *On the definition of
transfer factors* (1987), Theorem 3.7.A and Lemma 4.1.A, with the
prescription of §4.4, p. 33. There the factor is evaluated on the unique
matching lift or assigned zero off matching.

Fix a nonarchimedean local field of characteristic zero, both ordinary
matrix data and the compatible auxiliary lift `z`. Write $P=(h,g)$ for a
pair in $H_1(F)\times G'(F)$, where $G'$ denotes the inner form. The
relation includes strong regularity of $g$ and strong $G$-regularity of
the projection of $h$. The reference pair is required to match.

* Two witnessed values for $(P,P')$ are equal, including when the lifts,
  cochains and other auxiliary choices are made independently.
* Given values for all three ordered pairs, they satisfy
  $\Delta(P_1,P_2)\Delta(P_2,P_3)=\Delta(P_1,P_3)$.
  In particular $P_2$ and $P_3$ match since they occur as reference
  pairs. If $P_1$ has no matching lift then each side is zero.

The absolute value is an arbitrary common input. These assertions concern
existing values and leave the construction of the lift and comparison
between different auxiliary endoscopic data separate.
