# Counting embeddings at a prime

Let $L$ be a number field and let $w$ be a prime over the rational prime $p$.
Fix an embedding $θ$ of the complex field into an algebraic closure of
$\mathbb Q_p$. Exactly $e_w f_w$ embeddings $σ:L\to\mathbb C$ induce $w$ via
$θσ$, where $e_w$ is the absolute ramification index and $f_w$ the residue
degree.

This form of the decomposition group count is useful when prescribing a CM
type by the number of its embeddings over each prime. It follows from the
decomposition group order formula (`Ideal.card_stabilizer_eq`) applied in a
normal closure over the rationals and over $L$, and multiplicativity of
ramification indices and residue degrees.
