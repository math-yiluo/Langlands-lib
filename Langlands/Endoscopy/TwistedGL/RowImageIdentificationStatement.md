# Identifying a quotient with the image of a row reversal

In AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §3.3, pp. 68–69 and the proof of
Theorem 3.4.2, pp. 72–74, the first standard module maps onto the induction
of its row quotients. In particular the bottom of the right rectangle
uses an identification of a transported quotient with the quotient of the
transported standard module. `RowImageIdentificationStatement` isolates
this identification in a form independent of the permutation and twist.

Let the ambient degree be positive. In each row take irreducible admissible
tempered blocks, strictly decreasing real offsets and a surjection \(q_i\)
from their twisted product \(X_i\) to an irreducible unitarizable quotient
\(J_i\). Fix regular normalized presentations of the row reversals, with
one additive character and its self-dual Haar measure. `imageRowMaps`
collects their corestrictions \(p_i:X_i\to L_i\) to their images.

There is a unique family of representation equivalences \(b_i:J_i\to L_i\)
satisfying \(b_i q_i=p_i\). This is `IdentifiesRowImages`. Specifying the
quotient maps fixes the scalar in each equivalence. The underlying reason is
that all irreducible quotient maps of a standard module with irreducible
head have the same kernel. For every outer complex parameter \(t\) and
section \(f\) of the flattened induction the statement also gives
\[
 I_t(b)\bigl(\operatorname{fromRows}(q,t)f\bigr)
   = \operatorname{rowQuotient}(Q,t)f .
\]
Both composites use the same inverse induction in stages. Only the row
operators are evaluated at their fixed real offsets. No regularity in the
outer parameters is required here.
