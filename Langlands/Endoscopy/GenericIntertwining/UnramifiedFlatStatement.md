# The compact picture for unramified twists

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82:
the operators \(J_{P'|P}(\pi_\lambda)\) act between spaces
\(\mathcal H_P(\pi) \to \mathcal H_{P'}(\pi)\) that do not depend on \(\lambda\).
This is the compact picture of induced representations: restriction to a maximal
compact subgroup \(K\) with \(G = PK\) identifies \(\mathcal I_P(\pi_\lambda)\)
with a space of functions on \(K\) independent of \(\lambda\), because the
twisting character \(e^{\lambda(H_M(\cdot))}\) is trivial on \(M\cap K\).

## Statement

`UnramifiedFlatStatement.{u, v, w} : Prop` quantifies over a locally compact
non-archimedean group `G`, a complex vector space `V`, a finite type `ι`, a
subgroup `M`, a parabolic decomposition `Q : LeviParabolic M`, a subgroup `K`, a
representation `π` of `M` on `V`, a homomorphism `H : M →* Multiplicative (ι → ℤ)`
and a real number `q`. It asserts that if

1. `K` is open;
2. every `g : G` is `p * k` with `p ∈ Q.P` and `k ∈ K`;
3. `H` is trivial on the Levi component `Q.toParabolic.split.projection p` of every
   `p ∈ Q.P ∩ K`;

then `Q.HasFlatExtensions K (unramifiedTwist π H q)` (modules
`Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation` and
`Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist`). That is, for every
`s₀ : ι → ℂ`, every section of `I_Q(π_{s₀})` is the value at `s₀` of a family of
sections of the `I_Q(π_s)` whose restriction to `K` does not depend on `s`.

## Notes

- Why the statement holds. Let `f` be a section of `I_Q(π_{s₀})`. Put
  \(f_s(pk) = \delta_Q^{1/2}(p)\,\chi_s(m_p)\,\pi(m_p)\,f(k)\) for
  \(p \in Q.P\), \(k\in K\), where \(m_p\) is the Levi component and
  \(\chi_s\) the unramified character. Hypothesis 3 makes this independent of the
  decomposition \(g = pk\): two decompositions differ by an element of
  \(Q.P\cap K\), on which \(\chi_s = \chi_{s_0} = 1\). Hypothesis 2 makes \(f_s\)
  defined everywhere. Smoothness of \(f\) under an open subgroup \(U\) gives
  smoothness of \(f_s\) under the open subgroup \(U \cap K\) (hypothesis 1). Then
  \(f_s = f\) on \(K\) and \(f_{s_0} = f\).
- In the application `K` is a good maximal compact subgroup, for which
  \(Q.P\cap K = (M\cap K)(N_Q\cap K)\), and `H` is the vector of valuations of the
  block determinants, which vanishes on the compact group \(M\cap K\).
