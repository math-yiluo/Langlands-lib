# Base Levi counts supported on a coroot line

For a normalized local family $U$ and a regular parameter $b$,
`U.baseSupport h b` is the set of rational classes admitting an integral
translate in the base cell (the cell of `chartVector 0`). Write $N(c)$
for `U.baseCosetCount h b c`, the extended nonnegative coset count at the
standard compact subgroup of the stabilizer, and $n(c)$ for its `toReal`
cast into $\mathbb C$. For classes outside the support, each indicator
in the double coset sum vanishes, giving $N(c)=0$. Thus `baseCount_on`
restricts the class sum to any finite set containing the support and
`baseCount_congr_on` allows weights agreeing there to be substituted.

Suppose the base parameter is the image of a regular parameter on $S$
under an induction from $S$ into $M$. Fix an ordinary chart $A$ over a
toral point $Z$ and assume that this support is contained in
`A.corootClasses i`. Write $c_0$ for the distinguished class. For the
weight selected by `local_character` the following conclusions hold.

* `baseCount_of_square` gives $n(c_0)$ for an exceptional pair with
  square descended value. Indeed the Galois action preserves the pair,
  and the root value is fixed and nonzero in characteristic different
  from two. Hence the root is fixed. By `dual_action`, pairing with
  this root descends to a homomorphism from the cocharacter coinvariants
  to $\mathbb Z$. It kills torsion and takes $m\alpha_i^\vee$ to $2m$.
  Since every ordinary class index is torsion, injectivity identifies
  the only possible class with $c_0$.
* `baseCount_of_nonsquare` gives $n(c_0)-n(c)$ for an exceptional pair
  with nonsquare descended value, $i\notin S$, and $Z$ representing the
  given parameter on $S$. Here $c$ is distinct from $c_0$ and has index
  the image of $\alpha_i^\vee$. The proof applies `classes_of_nonsquare`
  and the values $1,-1$ at these two classes.
* `baseCount_of_internal` replaces the weight by the constant $1$ if
  $i\in S$ and $Z$ represents the parameter on $S$. This follows from
  `local_character_internal` for every lift on the coroot line.

These conditional reductions of the class sum are derived for
Halleck-Dubé, arXiv:2611.26750v1, (16.4.1), (16.4.3) and Lemmas
16.20–16.21 (pp. 158–160 for the lemmas). They neither establish the
support inclusion nor compute the remaining individual coset counts.
