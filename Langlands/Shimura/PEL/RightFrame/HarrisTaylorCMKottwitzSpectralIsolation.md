# Spectral isolation on the Harris CM tower

`RightFrame.cmHarrisKottwitzSpectralIsolation` proves
`RightFrame.CMHarrisKottwitzSpectralIsolationStatement` at any small level `U`.
It gives the trace identity of Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties* (1992), (5.4)–(5.5), in the right frame.

The proof applies `cmHarrisKottwitzSpectralIsolation_of_inputs` with the two
theorems below at the same tower, coefficient system and level.

* `cmHarrisTowerSemisimpleHeckeModel` supplies a semisimple model over `K` for
  the Hecke action in each degree. The reduction uses the isolating operator's
  vanishing on the other simple types and its trace one on the chosen type.
  On that type the globalized local test acts by the scalar
  $\chi=\operatorname{tr}(f\mid\pi_{p_0}^{L_p})$. Thus the trace of the composite
  in degree $i$ is $\chi\,d_i(\lambda)$ after extending scalars, where
  $d_i(\lambda)$ is the dimension of the Hecke multiplicity space for $\pi_f$.
* `cmHarrisKottwitzEulerCharacteristic` gives a single integer $a$ such that
  $\sum_{i=0}^{2(n-1)}(-1)^i d_i(\lambda)=n a$ for every coefficient place
  $\lambda$. The reduction takes this integer before choosing the local prime,
  chart, factorization or test function.

Factoring $\chi$ out of the alternating trace gives $n a\chi$. The reduction
uses the scalar action of the local test directly, so it can choose the empty
exceptional set of primes. The unramified and level splitting hypotheses of
the statement still apply.
