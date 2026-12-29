# Proof of stable lifting by separation of the greatest class

`stableLeadingLaws` proves `StableLeadingLaws`. In the expansion on a
single stable semisimple fibre, testing against the ambient stable kernel
leaves just the greatest logarithmic class and the original weighted
integral. Separating these terms gives both the missing lift and stability
of the integral.

This is the last step of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.1.2(ii)–(iii), pp. 315–317, especially
p. 317 (PDF p. 344). The source treats the unipotent fibre. The proof here
applies on a given positive-rank `StableCentralChart` with the specified
`LeadingDevelopment`. The development supplies the expansion and the
nonmaximal lifts that the source obtains from part (i) and induction.
The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## Testing for a stable lift

Let $K$ be the kernel of the ambient stable orbital integrals, and write
$i:Q^{\mathrm{st}}\to Q$ for `stableInclusion` from the stable to the
ordinary induction quotient. In `criterion` the map $r:Q\to K^*$ sends
$q$ to $f\mapsto (A.\mathrm{test}\,f)(q)$. If $r(q)=0$, the induced
distribution is stable, so the assumed lifting property `InductionLift`
of I.5.13, p. 147, gives $q\in\operatorname{im}i$. Conversely, take a
stable representative of a class in $Q^{\mathrm{st}}$. By `ConstantStable`
every $f\in K$ has constant term in the Levi stable kernel. By `pairing`
the value of $r$ on the image of the class at $f$ is the representative
applied to this constant term, hence zero.

Tensoring this exact sequence with the logarithmic space $V=U_J$ preserves
exactness over the field. The proof of `tensor_test` uses the injection
$V\otimes K^*\to\operatorname{Hom}(K,V)$, available by finite dimensionality
of $V$ from `rationalSpaceLaws`. Induction on tensors identifies evaluation
with the contraction used by the row. On $b\otimes q$ its value at $f$ is
$(A.\mathrm{test}\,f)(q)\,b$. Thus the coefficient lifts precisely when
all these contractions vanish on $K$. This criterion holds for every $J$
and every input, independently of the existence of a development.

## Separating the two surviving terms

Fix an input $v$ supported over the fibre with a development and a test
$f\in K$. Using equisingular expansion and regular stability,
`one_input` applies `StableCentral.translated_zero` to show that the
translated integral vanishes near one off the walls. Local induction
kills every intermediate term by `StableCentral.middle_zero`. The lower
lifts and the criterion kill all ambient terms except the one indexed by
`greatest`. Thus the expansion representative $g$ satisfies
$$
  [g]=[a\mapsto x]+b,\qquad
  x=S.\mathrm{integral}\,B\,v.\mathrm{val}\,f,\qquad
  b\in U_{J_{\max}},
$$
where $b$ is the remaining contraction. Only membership of `greatest` in
the class set and lifts at all other indices are needed to isolate it.

In `separate` put $k=g-x$, so $[k]=b$. On each admissible domain the
strict inequalities $c\,d(a)<|\alpha(a)-1|_F$ for $c>0$ exclude all walls
since $d$ is nonnegative. There the translated integral is eventually
zero, so the power saving in the expansion applies to $g$ itself.
As $k-(-x)=g$, this gives equivalence of $k$ to the constant $-x$.
The positive-rank separation in `rationalSpaceLaws`, corresponding to
II.3.1(3), p. 278, forces $b=0$ and $x=0$. Varying $f$ in $K$, the
criterion supplies the last lift, and vanishing of $x$ gives membership
of the integral in `stableDual`.

## Linear lifts

Suppose all inputs have the stipulated geometric support and every nonzero
input has a development on the same chart. For each ambient class $J$,
the image condition holds on every nonzero input by the preceding argument
and at zero by linearity of $\sigma_J$. The range characterization in
`stableImage` converts this into its test condition for every input.
Its factorization clause then gives a unique linear map $\tau$ with
$(\mathrm{id}_{U_J}\otimes i)\circ\tau=\sigma_J$.
