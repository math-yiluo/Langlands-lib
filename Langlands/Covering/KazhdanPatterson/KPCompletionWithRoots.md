# A totally complex completion model containing roots of unity

`kpCompletionWithRoots` proves `KPCompletionWithRootsStatement`. Suppose a characteristic-zero nonarchimedean local field $F$ contains a primitive $n$-th root of unity, with $n>0$. There is a totally complex number field containing a primitive $n$-th root of unity and a finite place whose completion is topologically isomorphic to $F$. The result uses the absolute value completion in which the local Hilbert symbols for the number field are defined.

Start with a totally complex model $K_v$ from `JacquetLanglands.exists_totallyComplex_completion`. Transport the root to $K_v$ and adjoin it to $K$ inside $K_v$. This gives a finite extension $L$ since the root satisfies $X^n-1=0$. It remains totally complex. Its image in $K_v$ contains the dense image of $K$. Thus `Global.FieldRealization.exists_adicCompletion_ringEquiv` supplies a place $w$ of $L$ with $L_w$ topologically isomorphic to $K_v$.

In `Langlands.ClassFieldTheory.Global.Artin.AdicComparison`, `adicComparison w`
maps the absolute-value completion of $L$ to `FiniteCompletion L w`. The proof
composes $F \to K_v \to L_w$ with `(adicComparison w).symm` to reach the
absolute-value completion. The last map is continuous by
`continuous_adicComparison_symm`. The inverse composite starts with
`adicComparison w`, which is continuous by `continuous_adicComparison`.
