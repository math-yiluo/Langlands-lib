# Subtraction of the proper semi-global terms

Arthur, *A stable trace formula I*, §6, pp. 83–84, (6.2)–(6.3),
defines a stable residual by subtraction in the quasisplit case.
The spectral version on pp. 88–89 gives the problem of vanishing
and stability in Local Theorem 2′(b). We compare this subtraction
with the finite sum over elliptic translates of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.7,
pp. 1198–1199, (1)–(2), and the transfer theorem and remark in
X.4.8, p. 1200.

Fix a `CompoundDescent` with its weighted limits, test maps and
ordinary unitary row. For each translate \(j\), `transfer` sends
the level test to the corresponding quotient by the source
identification, the target identification and the transfer of
`PlaceCharacter`. `branch` evaluates the transferred stable
character at the variable spectral parameter. `branch_zero`
shows it vanishes when the \(j\)-transfer vanishes. Indeed the
splitting sum for \(j\) keeps only terms whose parent is \(j\).
Each of their integrands is a linear tensor evaluation applied to
a restriction of that zero class.

`Partial` chooses a set \(K\) of translates and linear forms on
the transferred spaces. For \(j\in K\) their evaluations on the
transferred tests must be the weak limits of the individual
branches. Only those forms are used. `proper` sums them with
the weights of `CentreTranslates`, namely the rational `iLevi`
weights viewed in \(\mathbb C\). Define
\[
   \mathrm{residual}=\mathrm{row}-\mathrm{proper}.
\]
Under `UnitaryCentre`, `residual_limit` proves that the remaining
weighted sum tends to this linear form. It subtracts the finite
sum of known limits from `CompoundDescent.endoscopic_limit`.
When the complement is a singleton of weight one, this also
proves convergence of its individual branch.

Suppose zero belongs to the closure of the regular set. The limit
is then unique. `zero_of_transfers` and `kernel` show that the
residual kills any subspace on which the remaining transfers
vanish. Thus `zero` and `complete` give zero residual and equality
of the full sum with the ordinary row when \(K\) contains every
translate. For a single remaining translate, `principal_kernel`
gives factorization through its transfer image.

These are conditional conclusions. Applying them to the ordinary
quasisplit case requires the proper terms and weights to correspond
to (6.2), the correct identification of the principal translate
or its absence, and vanishing of the principal transfer on unstable
tests. The module does not supply those identifications or assume
a weak limit for the principal term in the singleton argument.
