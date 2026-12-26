# Principal comparison through weighted sums of Lie equations

`Langlands.Endoscopy.Generic.principalRowTransfer` proves
`PrincipalRowTransferStatement` at the universe generality of the statement.
It constructs the intermediate distributions on \(Z\) out of the first
family of Lie rows. The file also proves the public lemma `RefinesRow.value`,
which evaluates a refined row as the weighted sum of the refining rows.

## Equal integrals of transported terms

Let \(A,B\) be orbital terms related by `OrbitTransport` for the identity
automorphism and an element \(h\), with \(x_A=h^{-1}\cdot x_B\).
`OrbitTransport.measure` supplies a measure-preserving equivalence of the
two left quotients which sends the class of \(j\) to the class of \(hj\).
Changing variables by it and using
\[
 j^{-1}\cdot x_A=(hj)^{-1}\cdot x_B
\]
on representatives identifies the two integrands, so the two unweighted
orbital integrals agree on every test.

## Values of refined and transported rows

`RefinesRow.value` states that if the rows \(A_1,\dots,A_m\) with
coefficients \(a_1,\dots,a_m\) refine \(R\), then
\[
 R(\varphi)=\sum_j a_j A_j(\varphi).
\]
The proof expands the right side into a sum over all terms of all \(A_j\)
with `Fintype.sum_sigma'` and groups these terms by their image under the
refining map with `Fintype.sum_fiberwise`. In each fiber all terms have the
same unweighted integral as the image term, by the previous paragraph, and
the weight formula of `RefinesRow` gives the weight of the image term
(for a term of \(R\) with empty fiber it gives weight zero, and both sides
of the fiber equation vanish).

The private lemma `transport_id` treats `RowTransport` for the identity
automorphism and the identity map: reindexing by the bijection of terms
with `Fintype.sum_equiv`, the weight relation and the same equality of
integrals give \(A(v)=zB(v)\).

## The intermediate distributions

By the refinement hypothesis there is a threshold \(n_0\) after which, for
every stable index \(i\), a finite list \((j_t,w_t)\) with scalars
\((a_t,z_t)\) as in the statement exists. For \(n\ge n_0\) the proof
chooses such data and puts
\[
 V_{n,i}(v)=\sum_t a_t B_{j_t}(v),
\]
and \(V_{n,i}=0\) for \(n<n_0\). For \(n\ge n_0\):

* if \((x,v)\) is a first Lie match, then `RefinesRow.value` and the
  equations \(A_{j_t}(x)=B_{j_t}(v)\) give \(R_{n,i}(x)=V_{n,i}(v)\);
* if \((v,y)\) is a second Lie match, then `RefinesRow.value` for the
  coefficients \(a_tz_t\), the equations \(B'_{w_t}(v)=C_{w_t}(y)\) and
  \(B_{j_t}(v)=z_tB'_{w_t}(v)\) from `transport_id` give
  \(D_{n,i}(y)=V_{n,i}(v)\).

The distributions are \(U_{n,i}=s\,q_n\,V_{n,i}\). For a first match
\((x,v)\), the twisted hypothesis at \(x\) together with \(n\ge n_0\) turns
the matching equation for the values \(s q_n R_{n,i}(x)\) into the one for
\(U_{n,i}(v)\). For a second match \((v,y)\), the ordinary hypothesis is
applied to the test \(s\,y\). Linearity of \(D_{n,i}\) gives
\(SO_i(\pi M_n(sy))=q_n\,s\,D_{n,i}(y)=U_{n,i}(v)\). In both cases the
filter `eventually_ge_atTop` keeps one threshold for all stable indices.
