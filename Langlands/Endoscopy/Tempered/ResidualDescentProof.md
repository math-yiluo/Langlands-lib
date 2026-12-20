# Involutive extensions on the connected residual summands

`Langlands.Endoscopy.Tempered.residualDescent` proves
[`ResidualDescentStatement`](ResidualDescentStatement.md) in all its universe
parameters. Write $H$ for the subgroup of points of the identity component of the
residual group, $\pi_b$ for the full model of a packet occurrence $b$ and
$c_b=\langle s,\pi_b\rangle$ for its sign. The splittings $S_b$, the models
$\rho_d$, the tags and the picked summands $(b_d,k_d)$ are arbitrary, and the
proof makes one further choice: an equivalence $E_d$ from the picked summand
to $\rho_d$ for each tag $d$.

The construction follows the normalization in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Lemma 6.3.1 (pp. 106–107), with the conventions of Remark 1.6.2
(pp. 22–23) and Remark D.2.2 (p. 182). The only input from the packet data
is the naturality identity `residualNaturality`: for occurrences $a,b$ and
every $H$-intertwiner $f\colon\pi_a|_H\to\pi_b|_H$,

$$ f\,(c_a\pi_a(\epsilon))=(c_b\pi_b(\epsilon))\,f. $$

## Compressing an involution to a summand

`exists_summandExtension` is a statement about an arbitrary group $G$ with a
subgroup $H$. Let $\pi$ be a representation of $G$ and $\epsilon\in G$ with
$\epsilon^2=1$, and let $\theta$ be the automorphism of $H$ with
$\theta(h)=\epsilon h\epsilon^{-1}$. Let $i\colon\sigma\to\pi|_H$ and
$q\colon\pi|_H\to\sigma$ be $H$-intertwiners with $qi=1$, such that the
idempotent $iq$ commutes with $\pi(\epsilon)$, and let $e\colon\sigma\simeq\rho$
be an equivalence. Put

$$ L=e\,q\,\pi(\epsilon)\,i\,e^{-1}. $$

Then $L^2=e\,q\,\pi(\epsilon)\,(iq)\,\pi(\epsilon)\,i\,e^{-1}
=e\,q\,iq\,\pi(\epsilon)^2\,i\,e^{-1}=1$. For $h\in H$ the relation
$\pi(\epsilon)\pi(h)=\pi(\theta h)\pi(\epsilon)$ and the intertwining
properties of $e,q,i$ give $L\rho(h)=\rho(\theta h)L$. So $L$ is a linear
involution that is an equivalence $\rho\simeq\rho\circ\theta$, that is an
`Extension θ ρ`. The lemma returns it together with its formula and $L^2=1$.

## Signs, stability and the extensions

`ResidualComponent` gives $\epsilon^2=1$: either $\epsilon=1$, or $\epsilon$ is
$1$ or the given involution $e$ with $e^2=1$. `PacketTable.Paired` makes every
$c_b$ equal to $\pm1$, so $c_b^2=1$ and $c_b$ is a unit.

Naturality with $a=b$ and $f=\mathrm{inc}_k\,\mathrm{proj}_k$, the idempotent of
the $k$-th summand of $S_b$, reads
$c_b\,\mathrm{inc}_k\mathrm{proj}_k\,\pi_b(\epsilon)
=c_b\,\pi_b(\epsilon)\,\mathrm{inc}_k\mathrm{proj}_k$. Cancelling the nonzero
$c_b$ shows that this idempotent commutes with $\pi_b(\epsilon)$. Hence the lemma
applies to the picked summand $(b_d,k_d)$, with $i=\mathrm{inc}_{k_d}$,
$q=\mathrm{proj}_{k_d}$ and $e=E_d$. It gives $T_d$ with $T_d^2=1$ and

$$ T_d=E_d\,\mathrm{proj}_{k_d}\,\pi_{b_d}(\epsilon)\,\mathrm{inc}_{k_d}\,E_d^{-1}. $$

Take $p_d=c_{b_d}$. If $\epsilon=1$, then $T_d=E_d\,\mathrm{proj}_{k_d}\mathrm{inc}_{k_d}E_d^{-1}=1$.

## The identity for every morphism

Let $f\colon\rho_d\to\pi_b|_H$ be an $H$-morphism and $z\in\rho_d$. Apply
naturality with $a=b_d$ to $g=f\,E_d\,\mathrm{proj}_{k_d}$ at the vector
$\mathrm{inc}_{k_d}(E_d^{-1}z)$. Since $\mathrm{proj}_{k_d}\mathrm{inc}_{k_d}=1$,
the left side is $f(p_dT_dz)$ and the right side is
$c_b\pi_b(\epsilon)f(z)$. This is the last clause of the statement, for every
$b$ and every $f$.

## The restriction

The `ResidualRestriction` takes its index types, summands, inclusions and
projections from the splittings $S_b$; `resolve` is the total identity of each
splitting. Every summand is tagged, by $\mathrm{some}(\mathrm{tag}_b(k))$, so
`exchanged` is vacuous. For `fixed`, let $\mathrm{tag}_b(k)=d$ and let
$e\colon\sigma_{b,k}\simeq\rho_d$ be the equivalence given by hypothesis. Put
$\delta=p_dc_b$, so that $c_b\delta=p_d$ because $c_b^2=1$. The identity of the
previous section for $f=\mathrm{inc}_k\,e^{-1}$, followed by $\mathrm{proj}_k$,
then $e$, then multiplication by $c_b$, gives

$$ e\,\mathrm{proj}_k\,\pi_b(\epsilon)\,\mathrm{inc}_k\,e^{-1}=\delta\,T_d, $$

which is the required conjugation formula.

The remaining conclusions are immediate. The identity of each index type
matches the tags of the restriction with those of $S_b$. The projections are
left inverse to the inclusions by the splittings. `residualWeight` counts the
summands whose tag is $\mathrm{some}(d)$, which are those with
$\mathrm{tag}_b(k)=d$.
