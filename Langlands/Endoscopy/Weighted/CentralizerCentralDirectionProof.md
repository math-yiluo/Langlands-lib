# Central directions of `G` are central in the connected centralizer

`centralizerCentralDirection` proves `CentralizerCentralDirectionStatement`
of [CentralizerArrangementInputs](CentralizerArrangementInputs.md)
(Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, pp. 142–143). Let $S$, $A'$, $A$ be split tori with
$f'\colon S\to A'$, $f\colon S\to A$, $i'\colon A'\to G$ and
$i_0\colon A\to D$, where $D=G_\eta$ is the connected centralizer of the point
$P$ and $i'\circ f' = \iota\circ i_0\circ f$ for the inclusion
$\iota\colon D\to G$. Let $x\in\mathbb R\otimes X_*(S)$ be such that
$f'_*x$ is killed by every relative root of $A'$ in $G$. The claim is that
$f_*x$ is killed by every relative root $\beta$ of $A$ in $D$.

## Two auxiliary facts

- [`CentralizerPoint.mono_incl`](CentralizerInclusion.md): the inclusion
  $\iota$ is a monomorphism of schemes over $F$.
- `locallyOfFiniteType_of_model`: a group scheme over a field $K$ with an
  integral model is locally of finite type. The generic fibre of the model
  is a base change of a morphism locally of finite type, and the chosen
  isomorphism `genericIso` identifies it with the group over $K$. It is
  applied to the reductive model `T.ambient` of $G$.

## The proof

By `mem_relativeCentralDirections` both membership conditions are
vanishing conditions on relative roots. By `eval_cocharacterMapReal_apply`,
$\langle\beta, f_*x\rangle = \langle f^*\beta, x\rangle$, where
$f^*\beta = f\circ\beta$ is the restriction of $\beta$ to $S$.

- If $f^*\beta = 0$, the pairing vanishes, since `eval_eq_pair` writes the
  evaluation at a character as a linear function of it.
- Otherwise $\beta$ is also a root of $A$ acting on the Lie algebra of $G$
  through $\iota\circ i_0$ (`roots_subset_comp`, using that $\iota$ is a
  monomorphism). Its restriction $f^*\beta$ is nonzero, so it is a root of
  $S$ acting on the Lie algebra of $G$ through $\iota\circ i_0\circ f$
  (`rootRestriction`). By the hypothesis $i'\circ f' = \iota\circ i_0\circ f$,
  this is the action through $i'\circ f'$. The Lie algebra of $G$ is the sum
  of the weight spaces of the split torus $A'$; this needs $G$ locally of
  finite type. Hence every root of $S$ through $i'\circ f'$ is the restriction
  $f'^*\alpha$ of a root $\alpha$ of $A'$ through $i'$
  (`mem_roots_comp_iff`). Then
  $\langle f^*\beta, x\rangle = \langle f'^*\alpha, x\rangle
  = \langle\alpha, f'_*x\rangle = 0$ by the hypothesis on $x$.
