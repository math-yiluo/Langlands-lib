# The Galois action on the finite étale fibre functor of a field

Let \(\Omega\) be an algebraic closure of \(K\) that is Galois over \(K\).
The theorem `fieldGaloisSurjectivity` shows that every automorphism of the finite
étale fibre functor at \(\operatorname{Spec}\Omega\to\operatorname{Spec}K\)
comes from a \(K\)-automorphism of \(\Omega\).
The map uses precomposition on geometric points.

A connected cover has connected source because a nonempty open and closed
subscheme is a finite étale subobject. Its coordinate ring is finite étale
over \(K\), hence reduced and Artinian. Its prime spectrum is connected and
discrete, so that ring is a field. Two lifts of the geometric point are
therefore embeddings of the same finite extension, and normality of
\(\Omega/K\) extends the comparison between them to an automorphism of
\(\Omega\). The fibre actions are transitive on Galois covers and continuous
for the Krull topology. Compactness of the Krull Galois group then gives
surjectivity by `PreGaloisCategory.toAut_surjective_of_isPretransitive`.

The lemma `fundamentalGroupMap_fieldPointGaloisActionAt` compares the actions
for a pointed morphism and a tower of fields. Both sides act on a geometric
lift by precomposition with the same automorphism of \(\Omega\).
