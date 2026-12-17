# Extending a field frame to a tame frame

`Langlands.Endoscopy.Weighted.tameFrameExistence` proves
`TameFrameExistenceStatement` from [FieldComparison](FieldComparison.md).
For any nonarchimedean local field $F$, finite field $k$ and
`A : FieldFrame k F`, it constructs a witness of `Nonempty (TameFrame A)`.
The universes of $F$ and $k$ are independent. Both the identification of
the base residue field with $k$ and the uniformizer $\pi$ are those of $A$.

## The residue field

Write $\kappa$ for the residue field of $F$ and $L$ for the residue field
of `fixedFieldIntegers F`. With the algebra structure given by
`residueToFixedField F`, the theorem
[`fixedFieldResidueIsAlgClosure`](../../Galois/Local/SeparableUnramifiedArithmeticProof.md)
identifies $L$ as an algebraic closure of $\kappa$.
The lemma `extend_residue_equiv` uses `IsAlgClosure.equivOfEquiv` to extend
`A.residue` to an isomorphism $L\simeq\overline{k}$.
`IsAlgClosure.equivOfEquiv_algebraMap` says that on the image of each
$x\in\kappa$ the isomorphism takes the value `A.residue x` embedded in
$\overline{k}$. This is the `residue_base` law.

## A simultaneous choice of roots

Let $p=\operatorname{char}(k)$, prime since $k$ is finite. For each
positive $e$ with $p\nmid e$, `tame_exponent_ne_zero` shows that $e$ is
nonzero in $F^{\mathrm{sep}}$. Otherwise injectivity of the inclusions of
$F$ and its ring of integers would make $e$ zero in that ring. Reduction
and `A.residue` would give $e=0$ in $k$, contradicting $p\nmid e$.
Thus `IsSepClosed.exists_pow_nat_eq` gives an $e$-th root of the image
of $\pi$ in $F^{\mathrm{sep}}$ at each index.

The general argument in `compatible_tame_roots` starts with an element $x$
of a field admitting all these roots. For every finite set $s$ of tame
indices, its product $d_s$ is again a tame index because $p$ is prime.
Choose $y_s$ with $y_s^{d_s}=x$. Use one ultrafilter $U$ extending `atTop`
on the finite sets ordered by inclusion. For each $e$, the sets $s$
containing $e$ are large in $U$, so $e\mid d_s$ holds on a large set.
There $y_s^{d_s/e}$ belongs to the finite set `nthRootsFinset e x`.
By `Ultrafilter.eventually_exists_mem_iff` there is an $e$-th root $r_e$
which equals this projected value on a large set.

For $e\mid m$, take $s$ where both projections equal their selected values
and $m\mid d_s$. Such an $s$ exists by finite intersection in $U$. Then

$$
 r_m^{m/e}=y_s^{(d_s/m)(m/e)}=y_s^{d_s/e}=r_e.
$$

Applying the construction with $x$ the image of $\pi$ gives `root_pow`
and `compatible` for the same family. These choices and the residue
isomorphism give all the fields of `TameFrame A`.
