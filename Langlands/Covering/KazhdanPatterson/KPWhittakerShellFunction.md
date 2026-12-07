# The shell function of a simple intertwiner

Let \(\widetilde G\) be an \(n\)-fold cover of \(\mathrm{GL}_{r+1}(F)\) over a
nonarchimedean local field \(F\), \(\widetilde T\) the covered diagonal torus
(`leviPreimage (BlockShape.singletons (r + 1)) σ`), and \(P\) a genuine principal
series datum (`KPPrincipalSeriesCharacter`): a maximal abelian subgroup
\(\Omega\subset\widetilde T\) with a character \(\omega\). Its torus
representation \(\tau_P\) (`P.torusRepresentation`) is the smooth induction of
\(\omega\) from \(\Omega\) to \(\widetilde T\): functions \(v\) on
\(\widetilde T\) with \(v(a l)=\omega(a)v(l)\) for \(a\in\Omega\), on which
\(\widetilde T\) acts by right translation; `P.torusEvaluation b` is the
evaluation \(v\mapsto v(b)\).

For a simple transposition \(s_i\) with a lift \(g\) of its permutation matrix,
the simple Gauss decomposition of \(g^{-1}u_i(t)\) has the diagonal factor
\[
  \gamma_t = g^{-1}\,x_{i,i+1}(t)\,x_{i+1,i}(-t^{-1})\,x_{i,i+1}(t)
\]
(`kpSimpleResidueChangeLift`, as an element of the lifted Borel subgroup
`kpSimpleWhittakerGaussFactor`), which projects to the diagonal matrix with
entries \(-t^{-1}\) and \(t\) in positions \(i\) and \(i+1\) and \(1\) elsewhere.
In the computation of the rank-one intertwining operator on Whittaker
functionals by Kazhdan and Patterson (*Metaplectic forms*, Section I.3,
Lemma I.3.3 on printed pp. 77–78 and its proof on pp. 81–83), the integrand is
\(\psi(t^{-1})\) times the value of the inducing representation of the Borel
subgroup at \(\gamma_t\). This file computes that value on the covered torus and
the transformation laws of \(\gamma_t\) under units and \(n\)-th powers.

## Absolute values

The private lemmas `nnrealUnits_hom_neg` (a homomorphism
\(F^\times\to\mathbb R_{>0}\) is invariant under \(x\mapsto -x\), because
\(f(-1)^2=1\)) and `upperRootProduct_congr` (the root product
`GeneralLinear.upperRootProduct` depends only on the absolute values of the
entries) are used for the modulus of \(\gamma_t\).

## The diagonal factor in the covered torus

- `kpSimpleGaussTorus hn i hg t` is \(\gamma_t\) as an element of
  \(\widetilde T\); `kpSimpleGaussTorus_coe` identifies its underlying element.
- `torusUnits_kpSimpleGaussTorus`: its diagonal coordinates are \(-t^{-1}\) at
  \(i\) and \(t\) at \(i+1\), and \(1\) elsewhere;
  `diagonalDeterminant_torusUnits_kpSimpleGaussTorus`: their product is \(-1\).
- `kpTorusHalfModulus_kpSimpleGaussTorus`: the half modulus
  \(\delta^{1/2}(\gamma_t)\) of the lifted upper unipotent group is
  \(|t^{-1}|\). The modulus is the root product of the diagonal coordinates,
  which agrees with that of the coroot \(\operatorname{diag}(t^{-1},t)\) at
  \((i,i+1)\), namely \(|t^{-1}|^2\) (`upperRootProduct_one_kpRootDiagonal`).
- `kpSimpleResidueChangeLift_mul_left`: if \(x\) lies over the diagonal matrix
  with entry \(u\) at position \(i\) and \(1\) elsewhere, then
  \[
    \gamma_{ut} = (g^{-1}xg)\,\gamma_t\,x^{-1}.
  \]
  Conjugation by \(x\) sends \(x_{i,i+1}(t)\) to \(x_{i,i+1}(ut)\) and
  \(x_{i+1,i}(-t^{-1})\) to \(x_{i+1,i}(-(ut)^{-1})\)
  (`conj_kpTransvectionPowerLift_of_diagonal`), and the rest is a group
  identity. `kpSimpleGaussTorus_mul_left` is the same identity in
  \(\widetilde T\), and `torusUnits_torusPermutationConj_mulSingle` states that
  \(g^{-1}xg\) has coordinate \(u\) at position \(i+1\) and \(1\) elsewhere.
- `commutatorElement_kpSimpleGaussTorus`: for a skew-symmetric symbol \(H\)
  (\(H(b,a)=H(a,b)^{-1}\)) and a cover whose cocycle on the torus is the
  pairing `torusPairing H c`, the commutator of \(\gamma_t\) with an element
  whose coordinates are \(a\) at position \(j\) and \(1\) elsewhere is the
  central coefficient \(H(\det(\gamma_t)^{2c+1}(\gamma_t)_j^{-1},a)\)
  (`commutatorElement_leviPreimage`, `torusCommutatorPairing_mulSingle`).
  `commutatorElement_kpSimpleGaussTorus_succ` specializes it to \(j=i+1\):
  the commutator is \(H(-t^{-1},a)\), since \(\det\gamma_t=-1\) and \(2c+1\)
  is odd.
- `kpSimpleGaussTorus_pow_mul`: for the same covers,
  \(\gamma_{y^nt}=z_y\gamma_t\), where \(z_y\) is the central power section
  (`kpTorusPowerSection`) of the coroot of \((i+1,i)\) at \(y\)
  (`kpSimpleResidueChangeLift_pow_mul`).

## The torus representation

In the namespace `KPPrincipalSeriesCharacter`:

- `torusEvaluation_ext`: vectors of \(\tau_P\) are determined by their
  evaluations; `torusEvaluation_representation`: \(\widetilde T\) acts by
  right translation, \((\tau_P(m)v)(b)=v(bm)\).
- `representation_of_mem_center`: a central element \(z\) of \(\widetilde T\)
  acts by the scalar \(\omega(z)\) (it lies in \(\Omega\), and
  \(v(bz)=v(zb)=\omega(z)v(b)\)).
- `torusEvaluation_kpBorelInducing`: the inducing representation
  `kpBorelInducing` of the lifted Borel subgroup, \(um\mapsto
  \delta^{1/2}(m)\tau_P(m)\), evaluated at an element \(m\) of \(\widetilde T\),
  gives \(v\mapsto \delta^{1/2}(m)\,v(bm)\) at \(b\).
- `torusEvaluation_kpBorelInducing_gaussFactor`: the shell integrand is
  \[
    (\text{inducing representation at }\gamma_t)\,v\,(b)
      = |t^{-1}|\;v(b\gamma_t).
  \]
- `representation_kpSimpleGaussTorus_mul_left` (unit law): let \(x\) have
  coordinate \(u\) at position \(i\) and \(1\) elsewhere, and let \(v\) satisfy
  \(\tau_P(x)v=\alpha v\) with \(\alpha\ne 0\) and
  \(\tau_P(g^{-1}xg)v=\beta v\). Then
  \[
    \tau_P(\gamma_{ut})v
      = \alpha^{-1}\beta\,\varepsilon\bigl(H(-t^{-1},u)\bigr)^{-1}\,
        \tau_P(\gamma_t)v,
  \]
  where \(\varepsilon\) is the faithful character by which the roots of unity
  act on genuine representations. The proof writes
  \(\gamma_{ut}=x'\gamma_tx^{-1}\) with \(x'=g^{-1}xg\) and
  \(x'\gamma_t=[x',\gamma_t]\,\gamma_t\,x'\), where the commutator acts by
  \(\varepsilon(H(-t^{-1},u))^{-1}\) (the private lemma
  `representation_conj_of_eigen` does this for any group representation).
- `representation_kpSimpleGaussTorus_pow_mul` (power law): for the same covers,
  \[
    \tau_P(\gamma_{y^nt}) = \chi_{i+1,i}(y)\,\tau_P(\gamma_t),
  \]
  where \(\chi_{i+1,i}\) is the root power character `kpRootPowerCharacter` of
  the central character of \(P\) at the root \((i+1,i)\): the value of
  \(\omega\) at \(z_y\).
