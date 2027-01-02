# Orientation factors for all refinements under opposition

`Langlands.Aubert.CutComplex.oppositionFaceSign` proves
`OppositionFaceSignStatement`. For a finite Coxeter system `cs` on a finite
linearly ordered set $B$, write $I^*$ for `associatedSubset cs I` and $I^c$
for the labels omitted from $I$.

By `card_associatedSubsetEquiv`, each $\{a\}^*$ is a singleton, say
$\{\sigma(a)\}$. The involution `associatedSubset_involutive` is injective,
so $\sigma$ is injective and hence permutes $B$. For $a\in I$,
`associatedSubset_mono` gives $\sigma(a)\in I^*$. The inclusion
$\sigma(I)\subseteq I^*$ is an equality by cardinality. Thus
$\operatorname{face}_\sigma(I^c)=(I^*)^c$.

Choose the same coefficients for all refinements by setting
$$
\rho(I)=\operatorname{faceSign}_\sigma(I^c).
$$
They are nonzero by `faceSign_ne_zero`. When $|I|+1=|B|$, the singleton
$I^c$ has no inversions, and there are no labels outside the image of
$\sigma$. Both products defining `faceSign` then equal one.

For $a\in K$, put $I=K\setminus\{a\}$ and
$F=\operatorname{face}_\sigma(K^c)$. The first face hypothesis gives
$F=\operatorname{face}_e(\varnothing)$. Since $I^c=K^c\cup\{a\}$,
the second hypothesis and `face_insert` give
$$
F\cup\{e(b)\}=F\cup\{\sigma(a)\}.
$$
As $e(b)\notin F$, the labels agree. By `faceSign_insert` for $\sigma$
and `sign_insert_self`,
$$
\operatorname{sign}(I^c,a)\,\rho(I)
=\rho(K)\,\operatorname{sign}(F,\sigma(a)).
$$
Expanding `faceSign` on $\{b\}$ gives exactly
$\operatorname{sign}(F,e(b))$. Multiplying by this factor gives $\rho(K)$
by `sign_square`. This argument uses only finite Coxeter indexing and the
signed cut complex, with no classification or Cheng input.
