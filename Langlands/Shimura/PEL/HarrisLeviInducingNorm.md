# Norms under the Harris norm-one inducing action

Let \(P_1\) be the norm-one line stabilizer `harrisNormOneLineStabilizer` of a Harris datum of size \(r+2\), with the rank-one logarithmic weight \(\ell\) (`harrisRealRankOneLogWeight`). Take a representation \(\eta\) of the normalized compact Levi subgroup on a normed complex space \(V\), a character \(\chi\) of the real centre, and \(w\in\mathbb C\). The inducing action `harrisNormOneInducingRep` sends \(p\in P_1\) and \(x\in V\) to \(\chi(z(p))\,e^{w\ell(p)}\,\eta(c(p))x\). Here \(z(p)\) is the central scalar given by the similitude scale of \(p\), and \(c(p)\) is the compact Levi retraction.

`harrisNormOneLineStabilizer_centralCharacter` shows that the factor \(\chi(z(p))\) equals \(1\). Every element of \(P_1\) lies in the norm-one group, so its scale is \(1\) (`scale_normOne`), and the central scalar is then the identity.

`norm_harrisNormOneInducingRep` assumes that \(\eta\) is isometric, \(\|\eta(k)x\|=\|x\|\). Under that hypothesis it proves
\[
\|p\cdot_w x\| = e^{\operatorname{Re}(w)\,\ell(p)}\,\|x\|.
\]
The proof takes the norm of the scalar factor: \(|e^{w\ell(p)}| = e^{\operatorname{Re}(w\ell(p))}\), and \(\operatorname{Re}(w\ell(p)) = \operatorname{Re}(w)\,\ell(p)\) because \(\ell(p)\) is real. `HarrisNormOneInducingNormStatement` states this identity for every isometric \(\eta\), every \(\chi\), every \(w\) and every \(p\), and `harrisNormOneInducingNormStatement` proves it.

`norm_harrisNormOneInducingRep_of_re` specializes to \(\operatorname{Re}(w)=r+1\), where the factor is \(e^{(r+1)\ell(p)}\). The value \(r+1\) comes from the usual normalization of parabolic induction. At the distinguished place the form has size \(r+2\) and real rank one. The unipotent radical of the line stabilizer then has real dimension \(2r\) in weight \(\ell\) and \(1\) in weight \(2\ell\). So the half-sum of its roots is \(\rho_P=\tfrac12(2r+2)\ell=(r+1)\ell\). At \(\operatorname{Re}(w)=r+1\) the action therefore scales norms by \(e^{\rho_P}\), which is the square root of the modular character. Unitary Hilbert completions of induced representations take this kind of norm scaling as input. The module itself does not compute a modular character.
