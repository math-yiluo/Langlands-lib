# Proper and identity terms at a fixed Levi

`LeviDatumRowsStatement` supplies the inner sums for the change of
Levi family in Arthur, *A stable trace formula I. General expansions*,
§10, pp. 135–136 and 140–141. It relates the nested sums of (10.9)
and (10.13) to sums over pairs used by the coefficient recursion.

## The datum index

In `C.datumRows k U J W`, the group of `C` plays the role of a Levi
\(M\). The predicate \(U\) selects the proper representatives to include.
For (10.9) all are retained. For (10.13) it can select the representatives
unramified outside \(V\) among the data at \(S\). The coefficient of a
proper pair \(x=(M',\delta')\) is `C.lower k x`, on the stable auxiliary
basis with the usual extension by zero. Its value is \(W\) at the image
of \(\delta'\), or zero if there is no image. Its weight is the given
endoscopic weight of \(M'\).

There is one more datum exactly when \(M\) is quasi-split. Its weight
is one, its index set is \(J\), and it contributes the residual
coefficients in range \(k\) against \(W\). The first part of the
statement allows any \(J\). In the orbital application \(J\) is the
stable orbital domain, and in the elliptic application one can take
the stable basis with zero extension of the coefficients.

Finite support of the products on the selected proper pairs and on
the identity domain implies finite support in each row and the
decomposition of the sum into the proper pairs plus the identity
contribution.

## The orbital application

`L.weightedRows W` uses the transfer (6.4) of the weighted values on
\(\Gamma^{\mathcal E}(M,V,\zeta)\). Its sum equals
\[
  \sum_{\gamma\in\Gamma^{\mathcal E}(M,V,\zeta)}
    a^{M,\mathcal E}(\gamma)\,W(\gamma).
\]
The result includes finiteness of the contributing terms on a fixed
test. `WeightedInputs` requires support of the coefficient families and
weighted values, coverage of the extended domains, part (b) of Global
Theorem \(1'\) for this smaller Levi when quasi-split, and nonzero proper
endoscopic weights. The latter recover support before multiplication
by the weights. The quasi-split specialization uses (7.2) and containment
of the invariant support in the ordinary orbital domain to give the sum
with \(a^M\) over that domain. No vanishing of the proper stable weighted
distributions on the ambient group enters this calculation.
