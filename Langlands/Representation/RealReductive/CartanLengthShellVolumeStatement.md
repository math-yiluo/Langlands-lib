# Haar mass of Cartan shells cut out by length and \(\rho\)

For Iwasawa coordinates \(d\), take a basis \(b_i\) of the positive
nilpotent Lie algebra consisting of joint root vectors for the split
Lie algebra, with positive restricted roots \(\alpha_i\). The statement
assumes positivity on the Iwasawa direction and
\(2\rho(H)=\sum_i\alpha_i(H)\) for every split vector \(H\).
The set `IwasawaCoordinates.cartanLengthShell α j l` in
\({}^0G\) consists of the double translates by \(K\) of the split exponentials
\(\exp H\) for which \(H\) is in the closed positive chamber and
\(\rho(H)\in[l,l+1]\), restricted to Cartan length in \([j,j+1]\).

`IwasawaCoordinates.CartanLengthShellVolumeStatement` asserts that these
shells are compact and cover \({}^0G\). For any Haar measure \(\mu\), there
are constants \(C,D\geq 0\) such that

\[
  \mu(\operatorname{cartanLengthShell}_{j,l}) \leq C(1+j)^m e^{2l},
\]

where \(m\) is the dimension of the intersection of the chosen split
subspace with the Lie algebra of \({}^0G\). A shell can be nonempty only if
\(l\leq D(1+j)\). The Cartan length bounds the split coordinate even in
central directions on which \(\rho\) vanishes.

The rate \(2\rho(H)\) is the upper growth rate of the positive-chamber
Cartan density used by Harish-Chandra in *Discrete series for semisimple
Lie groups II* (1966), printed p. 17, in the proof of Lemma 11. The shell
form uses the local bound `IwasawaCoordinates.CartanTubeVolumeStatement`
at that rate. A radius-\(O(1+j)\) box in the split subspace takes
\(O((1+j)^m)\) unit boxes to cover, and \(\rho(H)\leq l+1\) bounds the
tube mass at a centre in the shell. The finite range for \(l\) follows
from the continuity of the linear functional \(\rho\) in the Cartan norm.

- `harish-chandra-1966-discrete-series-ii`, SHA-256
  `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`,
  §7, Lemma 11, printed pp. 16–17.
