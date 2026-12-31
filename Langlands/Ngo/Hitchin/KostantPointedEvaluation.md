# Rigidification on the pointed base of a Kostant family

`KostantPointedEvaluationStatement` is a consequence of the marked centralizer argument in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and Proposition 4.5.7, pp. 62–63. It gives a relative uniqueness result for the pointed parameter of §5.3.1, pp. 93–94, used for the Picard component sheaves of §5.5, p. 98.

## Family and marked point

Let $X_0$ be a smooth proper geometrically connected curve over $k_0$ and $D$ a line bundle on it. Take an affine pinned group whose root datum is identified with a reduced root datum with finite root set and finite free lattices. Assume `GoodCharacteristic` for the pinned base, meaning characteristic zero or characteristic greater than twice its Coxeter bound. Take the toral and group twists for a finite group acting through an étale torsor on $X_0$. Require agreement of the two actions on characters under the given identification. Take a descended Kostant pair and centralizer data. These supply the twisted characteristic space, the toral cover, the regular semisimple open and the line-twisted commutative centralizer $J_0$.

For any $k_0$-scheme $S$, take a cartesian square identifying $X$ with the pullback of $X_0$ to $S$. Pull back the preceding spaces and group to this curve. Write $J$ for the pulled-back group over the characteristic space $C$. `HasPointedRigidity` ranges over all $S$-schemes $A$, parameters on $A\times_S X$ and sections $x$ of $X/S$. The pointed scheme $Y$ restricts to the parameters regular at $x$ and chooses a toral lift there. Write $c$ for its tautological parameter and $z$ for the fixed section over $Y$. No degree bound on $D$ is needed for these assertions about a given pointed scheme. They do not imply nonemptiness or irreducibility of $Y$.

## Conclusions

`HasMarkedRigidity X J c z` gives the following properties.

* On every test $T\to Y$, evaluation along $z$ is injective on sections of the pullback of $J$ to $T\times_S X$.
* Isomorphism classes of torsors with a trivialization at $z$ form an fppf sheaf on $Y$. A `RigidifiedRepresentation` exists exactly when this presheaf of classes is represented by a smooth scheme over $Y$. This criterion leaves existence of that scheme as a separate question.
* For any commutative group $J'$ over $C$ with a monomorphism of underlying $C$-schemes into $J$, evaluation is again injective on every test. Between any two framed $J'$-torsors there is at most one morphism. This applies to the open inclusion of the relative identity component without requiring $J'$ to be affine over $C$. The sheaf and representability assertions above concern the full group $J$.
