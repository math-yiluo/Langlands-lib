# Evaluating the coefficient expansions on a fixed test

This is a deduction from James Arthur, *A stable trace formula I. General
expansions* (2002), §2, (2.8), §8, (8.5) and (8.9), and §10, pp. 137–141,
(10.11)–(10.13). The registered source is `arthur-stable-trace-formula-I`,
SHA-256 `16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.

`LevelEvaluationStatement` gives two implications for a common family of
enlargements from $V$ to $S$ with proper Levi subgroups $M$. It uses the
form expansions in `LevelFormsStatement`, finite adjoint restrictions,
preservation and reflection of stability along nonzero entries of the
endoscopic restriction, and coverage of the orbital coefficients by the
extended domains. In each implication the corresponding extended domain
is discrete over bounded supports. The test $f$ is fixed **before** the
threshold on $S$. For each sufficiently large $S$ assume `EvaluationInputs`,
namely the form support, elliptic support and product coverage hypotheses
for expanding the differences, including containment of both product
preimages in the extended domains. Write $f_M$ for any constant terms.

* Given the coefficient formula (2.8) for every index at sufficiently
  large $S$ depending on the index, and assuming the enlarged proper Levi
  elliptic inputs including restriction of elliptic products to their
  first factors, we obtain
  $$I_{\rm orb}(f)-I_{\rm ell}(f,S)=
  \sum_{M\ne G}\frac{|W_0^M|}{|W_0^G|}\sum_\mu
  \left(\sum_k a^M_{\rm ell}(\mu k)r_M^G(k)\right) f_M(\mu).$$
  The inner class sum uses `ellipticClasses`. This supplies the invariant
  formula used on the quasi-split group in the proof of Proposition 10.3.
* On a quasi-split group with quasi-split Levis, suppose (10.11) holds
  eventually at each extended index. Assume `StableInputs` at the level
  considered. These include elliptic support at the proper Levis, the
  preimage and stable first-factor conditions, Global Theorem 1(b) on
  admissible extended elliptic indices of those Levis and admissibility of
  products contributing on the given constant terms. Then
  $$S_{\rm orb}(f)-S_{\rm ell}(f,S)=
  \sum_{M\ne G}\frac{|W_0^M|}{|W_0^G|}\sum_\nu
  \left(\sum_\ell b^M_{\rm ell}(\nu\ell)s_M^G(\ell)\right) f_M^{\mathcal E}(\nu).$$
  The inner class sum uses `stableEllipticClasses`. This implication is
  for evaluating the induction hypothesis on a smaller quasi-split group
  in (10.12). It does not establish (10.11) on that group.

Both conclusions include finite support of the displayed summands in
$\mu$ or $\nu$ for each $M$. The functions $r_M^G$ and $s_M^G$ and the
unit are those of the assumed coefficient expansions. No additional
assertion about the fundamental lemma at exceptional places is made.
