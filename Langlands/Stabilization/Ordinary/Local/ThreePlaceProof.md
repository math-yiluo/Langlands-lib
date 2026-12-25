# Proof of the three-place vanishing criterion

`Langlands.Stabilization.Ordinary.Local.threePlaceVanishing` proves
`Langlands.Stabilization.Ordinary.Local.ThreePlaceVanishingStatement`
(module `Langlands.Stabilization.Ordinary.Local.ThreePlace`).

## Role in Arthur III

Lemma 8.1 of James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), p. 118, concerns smooth
functions \(e_v\) on the strongly regular loci of the local tori \(\dot T_v\),
\(v\in V\). It assumes the global sum relation (8.2) and the antisymmetry
(8.3) of \(e=e_{u_0}\), and concludes that \(e\) vanishes on
\(T_{G\text{-reg}}(F)\). After the duality argument that gives the
isomorphism (8.7), p. 122, Arthur shows that each \(e_v\) is invariant under
\(\dot T_{v,\dot E}\), so that \(e\) becomes a function on the finite group
\(T(F)/T(F)_{\dot E}\). With two further places \(u_1,u_2\) he proves that this
function is a homomorphism to \(\mathbb C\), hence zero (pp. 123–124).

`ThreePlaceVanishingStatement` isolates this finite quotient step. The
finite group \(Q\) stands for \(\dot T_V/\dot T_{V,\dot E}\), the three copies
of \(T\) for the places \(u_0,u_1,u_2\), and \(R\) for the other places of
\(V\). The closure hypothesis on \(S\) records what (8.7) and the extension of
(8.2) to \(\dot T_{V,\dot E}\) supply; `ThreePlace.md` describes the
dictionary. The theorem does not prove the description (8.7) of the closure.
Nor does it prove (8.2) and (8.3): they are hypotheses of Lemma 8.1, which
Arthur verifies in its application on p. 124 from Corollary 7.5 and
Lemma 6.5.

## The Lean proof

The proof does not pass through translation invariance and additivity as
Arthur does. It averages over \(Q\) instead.

1. *Extension to the closure.* Write \(F(x,y,z,r)=e(x)+e(y)+e(z)+c(r)\).
   It is continuous at every point of the open set \(A^3\times B\). A point
   of this open set in the closure of \(S\) lies in the closure of
   \(S\cap(A^3\times B)\), where \(F\) vanishes by hypothesis. Hence \(F=0\)
   at every tuple in \(A^3\times B\) with
   \(\pi(x)\pi(y)\pi(z)\rho(r)=1\).
2. *Representatives.* The fibres of \(\pi\) and \(\rho\) over points of the
   discrete group \(Q\) are open. Density of \(A\) and surjectivity of \(\pi\)
   give \(a(q)\in A\) with \(\pi(a(q))=q\) for every \(q\in Q\). Density of
   \(B\) gives \(r\in B\) with \(\rho(r)=1\).
3. *Shift identity.* For \(x\in A\) and \(q\in Q\), the tuple
   \((x,a(q),a(\pi(x)q)^{-1},r)\) satisfies the product condition, and
   \(a(\pi(x)q)^{-1}\in A\). With the antisymmetry of \(e\) on \(A\),
   step 1 gives
   \[
     e(x)+c(r)+e(a(q))=e(a(\pi(x)q)).
   \]
4. *Averaging.* Summing over \(q\in Q\), left multiplication by \(\pi(x)\)
   permutes \(Q\), so the two sums of values \(e(a(q))\) cancel and
   \(|Q|\,(e(x)+c(r))=0\). As \(|Q|\neq0\) in \(\mathbb C\),
   \(e(x)+c(r)=0\) for every \(x\in A\).
5. *Vanishing of \(e\).* Applying step 4 to \(x\) and to \(x^{-1}\in A\) and
   using \(e(x)+e(x^{-1})=0\) gives \(2e(x)=0\).
6. *Vanishing of \(c\).* For \(s\in B\), the tuple
   \((a(1),a(1),a(\rho(s)^{-1}),s)\) satisfies the product condition, and
   step 1 with step 5 gives \(c(s)=0\).

The constant \(e(x)+c(r)\) of step 4 plays the part of Arthur's
\(\varepsilon_0\), whose correct value is \(0\) (see `ThreePlace.md`). The
argument never evaluates \(e\) at the identity of \(T\), which need not be
strongly regular, and never extends \(e\) across singular points.

## Scope

The proof uses only point-set topology, the finiteness of \(Q\) and
arithmetic in \(\mathbb C\). It uses no trace formula, no global or twisted
argument and no induction hypothesis of the stabilization.
