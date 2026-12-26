# The Weil parameter and the kernel character of auxiliary data

Arthur, *A stable trace formula I*, §4, p. 58, attaches the character
$\widetilde\lambda'$ on $\widetilde C'(\mathbb A_F)/\widetilde C'(F)$
to the composite
\[
 W_F\longrightarrow\mathcal G'\xrightarrow{\widetilde\xi'}
 {}^L\widetilde G'\longrightarrow{}^L\widetilde C'.
\]
The first arrow is any section. The character enters the target character
through its extension to the preimage of the central torus. The convention
here takes the character of the parameter directly. A test transforming
by the inverse central character will therefore transform by the inverse
of this character on the kernel.

## Weil group and normalization

`Setting.WeilModel` identifies the ambient group over the absolute Galois
group with the projective limit of the relative Weil groups of the finite
Galois layers of $\bar F/F$. It requires the arithmetic fundamental classes
(`RelativeWeilGroup.IsArithmeticClassFamily`), a transitive `WeilMapSystem`,
and surjectivity of its projections as in `WeilLevelSurjectiveStatement`.
At finite places the local groups are identified over their Galois groups
with `Weil.Local.localWeilGroup`, and the maps to the global group must
satisfy `WeilMapSystem.IsLocalWeilMap`. At infinity the ambient `Setting`
conditions are unchanged. This module does not construct these data.

`Normalized` specifies properties required of the input `pair`. It extends
`IsGlobalTorusCorrespondence` of [KernelCharacter](KernelCharacter.md),
with multiplicativity on continuous cocycles of tori and the following
induced-torus condition. All correspondence laws are restricted to tori.
In particular, naturality requires `IsTorus` at **both** ends. This is
the global counterpart of the Shapiro normalization in
`Endoscopy.TorusLLC.Basic`, using the idele class group in place of the
local multiplicative group. Let $E$ be a finite subextension of $\bar F/F$
and $T=\operatorname{Res}_{E/F}\mathbb G_m$. Write $\nu_E$ for the
cocharacter of the identity embedding. For a continuous cocycle $a$ and
$x\in T(\mathbb A_F)$ the condition is
\[
 \mathrm{pair}_T(a)(x)=a(w)(\nu_E)
\]
whenever `Represents E w x` holds. This relation uses a finite Galois
layer $K/F$ containing $E$. There must be a preimage of $w_K$ in
$W_{K/E}$ under `RelativeWeilGroup.restrictionInclusion` whose transfer
to $C_E$ is the class of the idele corresponding to $x$. We use
`RelativeWeilGroup.transfer` for the arithmetic classes with no inversion.
The normalization is a condition for every such representation, including
all choices of layer. No uniqueness of a Weil element is needed.

At the degree-one layer, transfer is the identity on idele classes.
Evaluation on the generator for a parameter given by a Hecke character
therefore gives that character on the idele, including its value on a
sign idele. For example over $\mathbb Q$ divide an idele $y$ by
$d(y)=\operatorname{sgn}(y_\infty)\prod_p p^{v_p(y_p)}$ and reduce its
$3$-component modulo $3$. This gives a continuous character into
$\mathbb F_3^\times=\{\pm1\}$ since the sign, valuations and unit
residue are locally constant in the idele topology and $d(r)=r$ for
rational $r\ne0$. The sign supported at infinity has value $-1$.
The inclusion of $\mu_2$ into the split torus cannot be used in
`natural` to force the opposite conclusion.

`inducedPoints` identifies these points with ideles by corepresentability
of `WeilGm` and the algebra isomorphism
$E\otimes_F\mathbb A_F\simeq\mathbb A_E$ of `NumberFieldAdeleTensorComparison`.
`exists_represents` takes $K$ to be the normal closure of $E$, lifts the
idele class by `RelativeWeilGroup.relativeWeilTransferReciprocity` over $E$,
then lifts its image over $F$ to the absolute group using the surjectivity
field. In particular the normalization tests every idele. No assertion
of existence of a normalized pairing or of a global bijection for arbitrary
tori is made here.

## Attached auxiliary data

For `A : R.QuasiSplitAuxiliary`, `Attached pair A` specifies a natural
dual projection `proj` as in `KernelCharacter`, a parameter `parameter`
through which `proj` composed with the given embedding factors, and the
equality of the stored character with its image under `pair`.
`Attached.cocycle` proves continuity and the cocycle identity by descent
from the extension. `Attached.canonical` gives `IsCanonicalCharacter`,
so uniqueness for fixed projection and pairing follows from
`IsCanonicalCharacter.unique`.

`exists_attached` applies `kernelTrivial` and `exists_canonicalCharacter`
to a supplied projection. It installs the resulting character without
changing the extension, the embedding, or the unramified conditions.
For a supplied inverse image of a central torus, a frame-compatible
embedding into the quasi-split inner form, and compatible dual projections,
`Attached.extension` specializes `canonicalExtensionStatement`. Its
canonical extension restricts to the stored kernel character. This does
not assert that every extension already recorded in `Auxiliary.Central`
is canonical.

## Existence statement

`Realization.QuasiSplitAuxiliary.Attached.ExistenceStatement` is a
proposition, left unproved here. For each setting with this Weil model and
normalized pairing and each realized datum it asks for auxiliary data with
`Attached`. For a finite set $V$, if the datum and the local realizing
groups are unramified outside $V$, it also asks for such data satisfying
`QuasiSplitAuxiliary.IsUnramifiedOutside V`. The latter includes the local
group and kernel conditions, hyperspecial subgroups, their projected
integral points, and lifts centralizing the dual group over inertia, as
specified in [QuasiSplitAuxiliary](QuasiSplitAuxiliary.md).

This formulation extends the use in Arthur, §4, p. 58 and §7, Lemma 7.1,
pp. 90–92, to the stated hypotheses on a realization. Arthur works with
elliptic data and $V$ containing the ramified places of the source. The
Lean condition on lifts concerns their conjugation action. It does not
by itself imply triviality of a central twist on inertia or the unit
conditions on test functions. Transfer with prescribed units still uses
its separate good-place hypotheses.
