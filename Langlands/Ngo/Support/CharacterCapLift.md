# Restricting local generators to one character

`CharacterCapLiftStatement` works with a commutative group $\Gamma$, a
character $\kappa$ and a family $\phi_t$ of endomorphisms of $A$ indexed
by $\Gamma$. Take a retract $C$ of $A$ satisfying `FreeCharacterStalks`
for these data. This hypothesis supplies the induced action whenever the
exterior generators commute with the operators and the character scalars.
No multiplication law on the chosen lifts $\phi_t$ is required here.

The base $S$ and the parameter $G$ are separated of finite type over a
separably closed finite or geometric field of positive characteristic
different from $\ell$, and $S$ has Noetherian underlying space. Fix
$g\colon G\to S$ and an endomorphism $b$ of $g^*A$ commuting with every
$g^*\phi_t$. Form a family indexed by two copies of $\Gamma$ by adjoining
the scalar endomorphisms $\kappa(t)$ to the $\phi_t$. Its pullbacks still
commute with $b$.

Fix any point and a finite dimensional generator space $V$. Suppose the
finite dimensional total stalk of $A$ has a scalar-compatible free action
of $\bigwedge V$ with local cap lifts equivariant for this enlarged family.
The total stalk of $C$ is then finite dimensional with a free exterior
action compatible with both retract maps. For that same action the local
lifts satisfy `SupportCapLift` for every family of exact support sums with
distinct support labels and every sequence of perverse objects.

This is a step in applying the argument of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 7.2.3, p. 114, to the local action of
§§7.6–7.7, pp. 125–128. The two copies of the index set allow a single
choice of generators for the two commutation conditions on the character
retract. Naturality of the action of endomorphisms of the tensor unit
accounts for the added operators after pullback.
