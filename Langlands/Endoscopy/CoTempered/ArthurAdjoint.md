# Adjoint scalar for the maximal reflection

`ReflectionAdjoint.ArthurAdjointStatement` gives a conditional calculation
of Arthur (2013), (2.3.3), (2.3.6), and the scalar step of (2.3.10),
pp. 87–88. The Weyl convention is (2.3.26)–(2.3.27) and AGIKMS,
arXiv:2410.13504v3, §1.7, Theorem 6.5.1, Steps 3–4, and §A.6.
It applies equally to the unitary convention of Mok, arXiv:1206.0882v5,
Proposition 3.3.1(b), with the corresponding parameter data.

## Same Levi

For the ordered pair $P,Q$ let $B$ be an `ArthurBlock`. The application
has $P=D$ and $Q=\widetilde w^{-1}P\widetilde w$ (`w.pullback`). The two
grades are precisely those of `MainDiagram.ArthurMultipliers`.

* Grade one is the Weil–Deligne induction from $E$ to $F$ of the tensor of
  the Artin parameter associated to the GL Arthur block $X$ with the dual
  of $Y$.
* Grade two is the Weil–Deligne pair of the base-field parameter $T$.

The factors use the geometric Frobenius $\Phi$ of `parameterFrobenius`,
the normalized local-constant system and a self-dual measure for $\psi_F$.
For a grade $a$ write
$$
 L_a(z)=\det(1-q^{-z}\Phi\mid(\ker N_a)^{I_F})^{-1},\qquad
 \delta_a(z)=\epsilon_a(z)/\epsilon_a(1/2+z).
$$
Here `gradeEpsilon` includes the monodromy correction. For $a_1,a_2$ the
two grades, `B.factor` is
$$
 r_{Q|P}(s)=\prod_{j=1,2} \frac{L_{a_j}(js)}{\delta_{a_j}(js)L_{a_j}(1+js)}.
$$
For the block $C$ of $Q,P$ the twist has the opposite weights. Thus
$r_{P|Q}(t)$ is `C.oppositeFactor` at $t$, namely `C.factor` at $-t$.

`B.Opposite μ C` asks for two pieces of local parameter information for
each pair of corresponding grades. In some bases of the inertia-fixed
monodromy kernels the matrices of geometric Frobenius are entrywise complex
conjugates. The two full epsilon factors satisfy
$\epsilon(1/2+z)=\epsilon(1/2)\exp(cz)$ with a common real $c$ for that
pair. Their values at the half can be different. Under these hypotheses
the statement gives
$$
 \overline{r_{Q|P}(s)}=r_{P|Q}(-\bar s).
$$
The inputs refer to the parameter $\phi_\psi$ in (2.3.6). In particular
the GL block retains the Arthur $\mathrm{SL}_2$ shifts through
`associatedArtinRep`. For a general packet the Frobenius comparison must
be made **after** including those shifts. Arthur's passage from $\mu$ to
$-\mu$ by conjugacy on p. 88 explains the expected matching of opposite
weight spaces. The statement does not assume that each shifted eigenvalue
has modulus one, or identify the parameter of the packet member with
$\phi_\psi$.

## Weyl representative and actual normalizers

Write $E_B(s)=\prod_{j=1,2}\epsilon_{a_j}(1/2+js)$ and
$H_B(s)=\prod_{j=1,2}\epsilon_{a_j}(js)L_{a_j}(1+js)/L_{a_j}(js)$.
The statement identifies $r_{Q|P}^{-1}$ with `arthurSameLevi`, or $H_B/E_B$.
For the inversion fields $I$ of $\widetilde w$, `weylLambda` multiplies
one extension constant per split rank-one type and
$\lambda(E_a/F)^2/\lambda(F_a/F)$ for each unitary tower.
`B.left` is $k_B=\lambda(w)^{-1} E_B$, the multiplier of left translation
in §A.6. The statement gives
$$
 \texttt{B.multiplier}(s)= k_B(s) r_{Q|P}(s)^{-1}.
$$
This is `gradedMultiplier`, the multiplier of the raw Weyl integral in
§1.7 used in §6.5. All pointwise formulas use total inversion, including
at singular arguments. They do not select continued values there.

`AdjointScalars` packages the following data for $w$, the given
normalizer $r$, the reverse normalizer $r'$, the comparison $e$ and the
convergence region $A$. The block table is read at $(P,Q)$ and $(Q,P)$
and the inversion fields at $\widetilde w$ and $\widetilde w^{-1}$. Besides
the opposite grade conditions, it requires
$$
 |k_B(0)|=1,\qquad \zeta k_C(0) k_B(0)=1.
$$
These are a root-number condition and the scalar part at zero of the
left-translation cocycle of AGIKMS Lemma A.6.1. The constant unit $\zeta$
converts the chosen reverse representative to the literal group inverse.
For example, if the chosen reverse lift is $z\widetilde w^{-1}$ for
$z$ central in the returning Levi, its left translation contributes the
action of $z^{-1}$ on the returning inducing space. The constancy and
value of that correction are inputs. This distinction also applies to
representatives in the full even orthogonal group.

Finally, on $A$ one requires $e(s)/r(s)=\texttt{B.multiplier}(s)$,
and on $-\bar A$ one requires $1/r'(t)=\zeta\,\texttt{C.multiplier}(-t)$.
The forward identity translates directly to the scalar premise of
`NormalizerComparisonStatement` by the displayed factorization. It permits
$e=1$ for the full §1.7 normalization. The factor comparing two different
diagram arrows in §6.5 is a separate quantity. The conclusion is
$$
 \overline{e(s)r(s)^{-1}}=r'(-\bar s)^{-1}\qquad(s\in A).
$$
This is the scalar equality needed because the compact pairing is
conjugate-linear in its first entry. Constructing the tables from a pinned
model, verifying the spectral and central conditions, and identifying the
two actual normalizers are external to this conditional result.
