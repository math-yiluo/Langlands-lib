# Proof of logarithmic inversion and regrouping

`germInversion` proves `GermInversionStatement` of
`Langlands.Stabilization.Local.WeightedReal.LogGerms`, the algebraic
cancellation in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), V.6.2(4)–(5), pp. 567–568. Fix the root set `R`, the
Levi split space \(a\) and the entries \(r_{LK}\) (`r L K`) with
\(r_{LL}=1\) for every \(L\) in `leviSpaces R a`. Write \(b_L\) for
`inverseRow R a r L`, \(\epsilon_{LK}=(-1)^{\dim L-\dim K}\) for
`expansionSign L K`, and \(m_L=\epsilon_{aL}b_L\) for
`inverseMultiplier R a r L`. The proof uses only finite-sum algebra, the
lemma `mem_leviSpaces_iff` (a subspace \(L\) lies in `leviSpaces R a`
exactly when \(L\le a\) and \(L\) is a Levi space) and the two results
`WeaklyZero.add` and `logProduct` of the module
`Langlands.Stabilization.Local.WeightedReal.LogGermsProof`.

## The inverse row and the lift

`first_entry`: \(b_a=1\) is the first branch of the recursion defining
`inverseRow`.

`convolution` proves \(\sum_{K\le L} b_L r_{LK}=\mathbf 1_{K=a}\) for
\(K\) in `leviSpaces R a`, the sum running over `leviSpaces R a`. Each
summand with \(K\le L\) is split into the diagonal term (\(L=K\)) and the
strict term (\(K<L\)). Since \(K\) lies in `leviSpaces R a` and
\(r_{KK}=1\), the diagonal terms add up to \(b_K\). If \(K\ne a\), the
recursion gives \(b_K=-\sum_{K<L} b_L r_{LK}\) over the same index set, so
the two parts cancel. If \(K=a\), every \(L\) in `leviSpaces R a` satisfies
\(L\le a\) by `mem_leviSpaces_iff`, so no strict term occurs and the sum is
\(b_a=1\).

The value of `inverseLift R a r L d` under `evalLift R a D H` is
\(m_L(H)\,d\) by the definition of `evalLift` on a pure tensor (evaluation
at \(H\) on the first factor followed by `TensorProduct.lid`); Lean accepts
it by `rfl`.

## The exact expansion

`signed_column` evaluates the convolution at a regular point \(H\), with the
signs included: for \(K\) in `leviSpaces R a` and \(z\in\mathbb C\),
\[
 \sum_L m_L(H)\,[K\le L]\,\epsilon_{LK}\,r_{LK}(H)\,z=\mathbf 1_{K=a}\,z .
\]
For \(K\le L\le a\) the dimensions satisfy
\((\dim a-\dim L)+(\dim L-\dim K)=\dim a-\dim K\) (natural-number
subtraction, valid by monotonicity of `finrank`), so
\(\epsilon_{aL}\epsilon_{LK}=\epsilon_{aK}\) does not depend on \(L\).
Evaluation at \(H\) is complex linear on `logFunctions R a`, so the
left side equals \(\epsilon_{aK}\) times the value at \(H\) of
\(\sum_{K\le L} b_L r_{LK}\), times \(z\). By `convolution` this is
\(\mathbf 1_{K=a}\epsilon_{aa}z=\mathbf 1_{K=a}z\).

`exact_expansion` applies this to `signedExpansion`: for every function
\(c\) on subspaces and every regular \(H\),
\(\sum_L m_L(H)\,\mathrm{signedExpansion}_L(c)(H)=c_a\). It interchanges
the sums over \(L\) and \(K\), uses `signed_column` with \(z=c_K\) for each
\(K\), and keeps the single term \(K=a\), which belongs to
`leviSpaces R a` because \(a\le a\) and \(a\) is a Levi space.

## From individual expansions to weak equivalence

`sum_representatives`: for a fixed \(L\), if \(\sum_{i\in s} v_{iK}=c_K\)
for every \(K\) in `leviSpaces R a` with \(K\le L\), then
\(\sum_{i\in s}\mathrm{signedExpansion}_L(v_i)(H)=
\mathrm{signedExpansion}_L(c)(H)\). The sums are interchanged and each
coefficient \(\epsilon_{LK}r_{LK}(H)\) is taken out of the sum over
\(i\).

`weak_sum`: a finite sum of weak equivalences is a weak equivalence, by
induction on the finite set and `WeaklyZero.add`; the empty sum is zero.

`weak_mul`: if \(f\) is weakly equivalent to \(g\) and \(m\) lies in
`logFunctions R a`, then \(mf\) is weakly equivalent to \(mg\), because
\(mf-mg=(f-g)m\) and `logProduct` keeps \(f-g\) weakly zero after
multiplication by \(m\).

In `germInversion`, the first three conjuncts are `first_entry`,
`convolution` and the `rfl` evaluation of the lift. For the last, fix
\(L\) in `leviSpaces R a`. Applying `weak_sum` to the hypotheses on the
\(F_{Li}\), \(i\in s_L\), and then `sum_representatives` with the
hypothesis on the \(v_{LiK}\) shows that \(\sum_{i\in s_L}F_{Li}\) is weakly
equivalent to \(\mathrm{signedExpansion}_L(c)\). Then `weak_mul` with the
multiplier \(m_L\) and `weak_sum` over `leviSpaces R a` show that
\(\sum_L m_L\sum_{i\in s_L}F_{Li}\) is weakly equivalent to
\(\sum_L m_L\,\mathrm{signedExpansion}_L(c)\), which equals the constant
function \(c_a\) by `exact_expansion`.
