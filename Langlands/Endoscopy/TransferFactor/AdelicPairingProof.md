# Evaluation of the quotient class

`Langlands.Endoscopy.TransferFactor.Global.adelicPairing` proves
`Langlands.Endoscopy.TransferFactor.Global.AdelicPairingStatement`, the ratio
identity of Langlands and Shelstad, *On the definition of transfer factors*,
§6.3, (6.3.2), `langlands-shelstad-1987-definition-transfer-factors`. The
statement and its normalization (the reference pair second) are those of the
module `Langlands.Endoscopy.TransferFactor.AdelicPairingStatement`.

The proof uses no premise beyond the two hypotheses of the statement:
`Langlands.Stabilization.Elliptic.GlobalTorusTateNakayamaStatement`, stated in
the module `Langlands.Stabilization.Elliptic.AdelicTorusDuality` (Kottwitz 1986,
(2.1.1)), and `AdelicTorusNaturalityStatement`, stated in
`Langlands.Endoscopy.TransferFactor.AdelicPairingStatement` (Kottwitz 1986,
Theorem 2.2, for homomorphisms of tori). This file proves neither of them.

## The proof as implemented

Let $l,r$ be the maps `r.left`, `r.right` from the two preimage tori to the
quotient torus $U$ (`r.U`), and let $\kappa$ restrict to $\kappa_a,\kappa_b$
(`PullsBack`).

1. The quotient $U$ is a torus (`r.quotient.isTorus`). The first hypothesis at
   $U$ gives an isomorphism
   $e : H^1(\Gamma, U(\bar{\mathbb A})/U(\bar F)) \simeq
   \operatorname{Hom}(\pi_0(\hat U^\Gamma),\mathbb C^\times)$, where
   $\bar{\mathbb A}=\bar F\otimes_F\mathbb A_F$, the cohomology is continuous
   (`TorusAdeleH1`) and $\bar\kappa$ is the component of $\kappa$
   (`component`), with
   $e(c)(\bar\kappa)=v \iff$ `HasAdelicTorusValue F r.U c κ v` for all
   $c,\kappa,v$. Only this defining equivalence is used; the finiteness of
   the cohomology group and the uniqueness of $e$ are not.
2. The preimage tori are tori (`scPreimage_isTorus`). The second hypothesis,
   applied to $l$ with the hypothesis that $y$ has value $d$ at $\kappa_a$,
   says that $l_*y$ has value $d$ at $\kappa$; by step 1,
   $e(l_*y)(\bar\kappa)=d$. In the same way $e(r_*y')(\bar\kappa)=d'$.
3. `RelativeTorus.mu y y'` is $l_*(y^{-1})\cdot r_*(y')$. Since $l_*$, $r_*$
   (`mapAdeleH1`) and $e$ are group homomorphisms and the group structure on
   characters is pointwise,
   $e(l_*(y^{-1})r_*(y'))(\bar\kappa)=d^{-1}d'=d'/d$.
4. First conclusion: by step 1, a value $v$ of `r.mu y y'` at $\kappa$ is the
   same as $e(\texttt{r.mu y y'})(\bar\kappa)=v$, which by step 3 is
   $v=d'/d$.
5. Second conclusion: if $y$ and $y'$ are the single-torus classes of the
   conjugator data, `HasMuT p a γT δ y` and `HasMuT p b γT' δ' y'`, then the
   class `r.mu y y'` witnesses `RelativeTorus.HasMu`, and by steps 1 and 3 it
   has value $d'/d$ at $\kappa$. This is `RelativeTorus.HasValue` at $d'/d$.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
