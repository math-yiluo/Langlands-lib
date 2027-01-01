# The epimorphism before the second terminal quotient

`Langlands.Aubert.General.RationalPointFamily.RationalAubertBoundaryEpiStatement`
is an internal form of the natural square problem. Fix a connected reductive
group over a nonarchimedean local field, a maximal split torus, a generic
cocharacter and an order on the $r$ simple relative roots. Let $j$ include
the full finite-length rank $t$ category into smooth representations, with
$t<r$, and put $d=r-t$. Let $F$ be `rationalAubertRankFunctor` at $t$,
the terminal quotient in degree $d$.

Apply the complex of `rationalFaceFamily` to $F(jX)$. With $A$ denoting
this family of complexes, the assertion asks for a natural map
$f:A^d\to j$ such that

$$
f\circ \partial^{d-1}=0,\qquad f_X\text{ is epi for every }X.
$$

Here `Complex.signedQuotients` from `General.ComplexSignedQuotients`
uses removed roots as indices. Its `pre` operation evaluates the whole
diagram on $j\mathbin{⋙} F$. In particular $A^d$ is still the entire
degree with its induction–Jacquet summands.

The formulation comes from the quotient presentation of the second
application of $F$. The equation is precisely the hypothesis for
`SignedQuotients.exists_desc` in `General.FaceQuotient`. The resulting
map out of the quotient remains objectwise epi by right cancellation.
Transport to the assembled functor, the subject of
`RationalAubertProperRankEpiStatement`, also requires the comparison
`rationalAubertRankIso` and preservation of finite rank.
