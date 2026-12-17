# Aligning the pinning with the lowering element

Let $p$ be a split pinning over a field $k$, with simple vectors $e_a$.
`IsPrincipalExpansion p c` is the integral equation
$$
  2\rho^\vee=\sum_{\beta>0}\beta^\vee=\sum_{a\text{ simple}}c_a a^\vee.
$$
The middle expression is `Ngo.principalCocharacter p`.

For `KostantRootMaps p c` the two additive group maps $x_a,x_{-a}$
have torus weights $a,-a$ and satisfy `RootCell.RelationOver` with
cocharacter $a^\vee$ on all test schemes. Write $E_{\pm a}$ for their
derivatives on the unit tangent vector. The required normalization is
$$
  c_a E_a=e_a.
$$
The rank-one relation gives $[E_a,E_{-a}]=d a^\vee(1)$ in the ambient
Lie algebra by `Ngo.LinkedRoots.bracket_eq` in `PrincipalRootBracketProof`.
This is the opposite-vector convention in Waldspurger E §1.5.

`KostantPinningStatement` assumes `Ngo.GoodCharacteristic`, namely
characteristic zero or characteristic greater than twice `coxeterBound`.
It asserts uniqueness and existence of the expansion, invertibility of
every $c_a$ in $k$, existence of the root maps, and for every such family
$$
  \sum_a E_{-a}=\operatorname{principalMinus}(p).
$$
For a torus the sum is empty. To see the origin of the scaling, let $f_a$
be the opposite vector normalized against $e_a$. The simple-coroot
expansion in `Ngo.PrincipalConstructionProof` gives the lowering vector
$\sum_a c_a f_a$ for the principal triple. The bracket normalization
thus calls for $E_{-a}=c_a f_a$. Nonvanishing of $c_a$ is predicted by
injectivity of the lowering operator on degree one. A missing simple
term would make $e_a$ commute with the entire lowering vector.

This identifies the negative sum in Kottwitz's description of the slice
with the translating vector in `Ngo.InKostantSlice`. It specifies the
pinning to use **before** forming the normalizer correction of E §6.5.
For a Cartan point $Z$, a Kostant value $Y$ and a lift $C$ from $Z$ to $Y$,
write $m_\sigma=C^{-1}\sigma(C)$. If this is the correction for that
pinning, the ordinary class at $Y$ is trivial. Replacing the correction
by $m'_\sigma$ while keeping $Y$ gives the representative
$C(m_\sigma(m'_\sigma)^{-1})C^{-1}$ in its stabilizer, by substitution
in the formula of E §6.5 with $g=C^{-1}$. The absolute factor of E
§8.4(1) evaluates the inverse class of this representative. Thus comparing
ratios alone leaves a base factor to determine in the normalization of
Halleck-Dubé Proposition 16.3. The present field statement concerns the
root vectors. It makes no assertion of integral descent, existence of
the lift $C$ with the specified correction, or invariance under arbitrary
changes of pinning.

## Sources

* Ngô, `ngo-2010-fundamental-lemma-published`, §§1.1–1.2 pp. 8–9, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §1.5 pp. 8–9, §6.5 p. 57 and §8.4(1) p. 69, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Kottwitz, `kottwitz-transfer-lie-1999-pdf`, §4.3 pp. 134–135, SHA-256 `061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
* Halleck-Dubé, `halleck-dube-2611-26750-v1`, §16.1 pp. 149–151, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
