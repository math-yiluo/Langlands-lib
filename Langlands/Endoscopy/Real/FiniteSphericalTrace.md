# Evaluating a matched pair of finite units

The product argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin
(AGIKMS, arXiv:2410.13504v3, Appendix E.3, pp. 197–199) needs nonzero
finite factors. At an omitted unramified place each side must have the
prescribed unit value. `Langlands.Endoscopy.Real.FiniteSphericalTraceStatement`
is a conjunction of two **conditional local trace targets**. They separate
the calculations behind the value one and apply to different groups.
Neither takes a transfer identity as a hypothesis.

## The two calculations

Take a locally compact, Hausdorff, totally disconnected topological group
with Borel Haar measure $\mu$ and compact open subgroup $K$.
`finiteUnit` is the image of the unit of the Hecke corner, hence the
test $e_K=\mathbf 1_K/\mu(K)$ by `HeckeAlgebra.Corner.toHeckeAlgebra_one`.
This fixes the volume in the trace calculation. In the twisted application
transport the measure by $g\mapsto g\theta$ and evaluate the test there
by $e_K(g)$. Use compatible measures throughout transfer.

* `WhittakerUnitTraceStatement` concerns an admissible complex
  representation $\pi$ and `WhittakerTwist` $T$ for $\theta$. The
  functional $\Omega$ is on $\pi$ itself. Require
  $\theta^{-1}K\subseteq K$, $\dim\pi^K=1$ and a fixed vector detected
  by $\Omega$. The target is
  $\operatorname{tr}(\pi(e_K)T)=1$. Indeed the intertwining equation
  gives preservation of the fixed space by
  `BaseChange.mem_fixedVectors_of_twisted`. On that line the eigenvalue
  $\lambda$ satisfies $\lambda\Omega(v)=\Omega(v)$ by normalization.
  Detection forces $\lambda=1$. The trace on this line gives the stated
  value by `BaseChange.twistedDistribution_corner_of_preserves_fixedVectors`
  and the unital corner action.
* `PacketUnitTraceStatement` concerns a finite family of admissible
  representations on one stable factor. It asks for value one of the
  sum of ordinary character distributions on $e_K$ when a designated
  member has a one-dimensional fixed space and the other fixed spaces
  vanish. The same corner calculation with identity operator and
  `BaseChange.twistedDistribution_one` gives each fixed-space dimension.
  The sum uses coefficient one for each occurrence. The spherical member
  must occur exactly once.

For a product, identify the stable distribution on the matching pure
unit with the product of the two such sums. Then its value is $1\cdot1$.
This factorization, packet description, identification of tests on both
sides, and matching are application hypotheses. The targets do not
construct packets or a matching map. If one proves a factor description
inductively for ranks $n_1,n_2$ with $n_1+n_2=N$, require $n_1,n_2>0$,
so $n_1=N-n_2<N$ and $n_2=N-n_1<N$.

## Spherical places in the unitary comparison

Use the pinned `Langlands.Endoscopy.glTwist` on the general linear side
and the pinned Whittaker datum with Artin normalization for the embedding
and transfer. AGIKMS §1.4, p. 18, normalizes the operator by preservation
of a Whittaker functional on the standard module and passage to the
quotient. Applying the first target directly requires that normalization
on the representation carrying the trace. If one works on a different
standard module, the descent of the operator and its action on the fixed
line in the quotient need separate justification. The existence of a
fixed line and nonvanishing of the functional there are also independent
local inputs.

C. P. Mok, *Endoscopic classification of representations of quasi-split
unitary groups* (arXiv:1206.0882v5), §7.1, pp. 189–190, specifies the
spherical condition and the role of the hyperspecial subgroup in the
unramified case. See also §7.3, Proposition 7.3.1(ii), and §7.7,
pp. 213–215, especially (7.7.3)–(7.7.5), for the uses of spherical
localizations. To apply the unit calculation check the actual localized
parameter, the embedding including its characters (§2.1, (2.1.9)–(2.1.11)),
and matching of the two normalized units (compare §3.1 after (3.1.3)).
For example, unramifiedness of $\chi^{-1}\eta_i$ in (7.1.1) alone
does not give it for $\eta_i$ when $\chi$ is ramified. Even an
unramified extension of local fields alone gives none of the required
fixed-vector hypotheses. A simple endoscopic datum and a simple
parameter are separate conditions.

## Two norm-one tori

The Lean `example` uses a nontrivial coefficient involution of a quadratic
extension with characteristic-zero nonarchimedean local upper field.
It specializes the first target to `glTwist σ 2 hσ` on $\mathrm{GL}_2(E)$.
For the stable factors it uses `ker (rankOneNorm σ)` in $\mathrm{GL}_1(E)$,
where the defining equation is $x\sigma(x)=1$ by `rankOneNorm_val`.
In the inert unramified setting take the whole compact norm-one torus
as hyperspecial subgroup. A character with a fixed vector for the whole
torus is trivial. The example assumes this triviality for each character,
and a probability measure, as for Haar measure of mass one. It assumes
the two forms on a supplied common test evaluate to the indicated twisted
trace and product of character integrals respectively. The first target
gives the twisted value. Substitution reduces each torus integral to
the integral of one, proving the stable value separately.

Thus the unit calculation can be used for $U(1)\times U(1)$ even with
discrete torus parameters. A torus has no proper parabolic subgroup.
The argument needs no implication from sphericity to nondiscreteness.
The discussion of §7.7 motivates the choice of tests only. All local
inputs, including normalized matching, must be justified independently
of the degree $N$ real transfer identity, its product multiplier being
one, Arthur Lemma 6.6.3, Mok Proposition 7.7.1 and their consequences.
This restriction includes any use of packet classification or stabilization.
