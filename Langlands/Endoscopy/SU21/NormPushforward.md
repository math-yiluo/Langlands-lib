# Haar measure and zeta integrals along the norm of a quadratic extension

The module `Langlands.Endoscopy.SU21.NormPushforward` (namespace
`Langlands.Endoscopy.SU21.NormInduction`) is the first part of the proof of
`Langlands.Endoscopy.SU21.GammaInductionStatement`; see
`GammaInductionProof.md` for the whole argument. Throughout, $E/F$ is a
quadratic extension of finite extensions of $\mathbf Q_p$. $E$ carries the
module topology over $F$, and $N=N_{E/F}$ and $\operatorname{Tr}$ are the field
norm and trace. The sign $\eta$ satisfies `IsNormSign E η`: it is a nontrivial
character of $F^\times$ with $\eta^2=1$ and kernel $N(E^\times)$. Write
$\tilde\eta$ for its extension by $0$ at the origin
(`LocalFactor.PadicAbelian.characterExtension`).

## Results

- `continuous_algebraNorm`: the norm of a finite extension with its module
  topology is continuous. It is the determinant of the left multiplication
  matrix in a basis, and this matrix depends continuously and linearly on the
  element.
- `measurable_characterExtension`: an extended quasicharacter is Borel
  measurable. It is continuous on the open set $F^\times$ and constant on
  $\{0\}$.
- `characterExtension_eq_one_iff`: $\tilde\eta(y)=1$ exactly when $y\neq0$ and
  $y$ is a norm.
- `normSign_eq_neg_one`: a value of a character with square $1$ that is not
  $1$ is $-1$.
- `norm_characterExtension_sign_le`: $|\tilde\eta(y)|\le1$.
- `map_norm_eq` (**pushforward of Haar measure**): for additive Haar measures
  $dz$ on $E$ and $dx$ on $F$ there is $r>0$ with
  $N_*(dz)=r\cdot dx|_{N(E^\times)}$.
- `integral_comp_norm`: for every $G\in L^1(F)$,
  $$\int_E G(Nz)\,dz=\frac r2\Big(\int_F G\,dx+\int_F\tilde\eta(y)G(y)\,dy\Big),$$
  with $r>0$ independent of $G$.
- `zeta_comp_norm`: if $r$ satisfies that formula and the zeta integrand of
  $g$ for $\xi$ at $s$ is integrable on $F$, then
  $$Z_E(g\circ N,\xi\circ N,s)=\frac r2\big(Z_F(g,\xi,s)+Z_F(g,\xi\eta,s)\big).$$
  Here $Z$ is `LocalFactor.PadicAbelian.zeta`, the Bochner integral of
  $f(x)\tilde\chi(x)|x|^{s-1}$ against additive Haar measure.

## Proofs

*Pushforward.* Put $\nu=N_*(dz)$. Since $|Nz|_F=|z|_E$, the norm is proper
and $\nu$ is finite on compact sets. It does not charge $\{0\}$. For
$w=N(z_0)$ the substitution $z\mapsto z_0z$ shows that multiplication by $w$
transports $\nu$ to $d(w)^{-1}\nu$. Here $d$ is the modulus character
`distribHaarChar` of $F$. Fix $t_0\in F^\times$ with $\eta(t_0)=-1$. The norm
subgroup has index two and contains $t_0^2$. The measure
$n=\nu+d(t_0)\,(t_0\cdot)_*\nu$ is therefore transported to $d(u)^{-1}n$ by
every $u\in F^\times$. Both cosets $u\in N(E^\times)$ and $ut_0^{-1}\in N(E^\times)$
are treated. The lemma `eq_smul_addHaar_of_map_mul_left` of the module
`Langlands.HarmonicAnalysis.LinearHaarScaling` then makes
$n$ a multiple $r\cdot dx$ of Haar measure. Finally, $\nu$ is carried by the
norms and $(t_0\cdot)_*\nu$ by the non-norms. Restricting $n$ to the norms
gives $\nu=r\cdot dx|_{N(E^\times)}$.

*Integration.* The indicator of the norms is $(1+\tilde\eta)/2$ almost
everywhere: the two functions differ only at $0$. Integrating against
$N_*(dz)$ gives `integral_comp_norm`.

*Zeta integrals.* For $z\neq0$, $|z|_E=|Nz|_F$, and the extension of
$\xi\circ N$ is $\tilde\xi\circ N$. The zeta integrand of $g\circ N$ on $E$
is therefore $G\circ N$, where $G$ is the zeta integrand of $g$ on $F$.
Apply `integral_comp_norm` to $G$, and use
$\tilde\eta\,\tilde\xi=\widetilde{\xi\eta}$.
