# Freeness by induction over the supports meeting a locus

`SupportInductionStatement` assembles the support and filtration steps of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.10, 7.6 and 7.7. It uses the strict inclusion relation from Proposition 7.7.4 and the filtration argument on pp. 131–132. Restricting the induction to supports meeting a subset $W$ is a useful variant for testing support on an open. Every occurring support that contains a member of this family also meets $W$.

Work over a finite field or its algebraic closure, with $\ell$ invertible. Let $C$ be a retract of $A$ in the bounded constructible category on a finite type scheme. Assume `SplitPerverseDegrees` for $A$ and `VanishingSteps` for $C$. Write $P_n={}^pH^n(C)$. The conclusion gives a finite partition of each $P_n$ by exact support, a splitting into shifted perverse objects, and a relative open neighborhood of each generic point where `SupportRowAt` holds. For any subset $W$, choose points $y_i$ in these neighborhoods for the supports $Z_i$ meeting $W$. The points need only lie on their respective supports and in the indicated opens. The conclusion supplies stalk coordinates for this common splitting before choosing the exterior actions.

## Inputs to the induction

For each such $i$, `SupportInductionStep` takes a vector space $V_i$ of rank $2(d-\delta_i)$, with natural subtraction. On the total ordinary stalk of $C$ at $y_i$ it requires a scalar-compatible action of $\Lambda V_i$, finite dimensionality over the coefficient field, freeness over $\Lambda V_i$ and `SupportCapLift`. The latter includes local degree $-1$ lifts and Hom vanishing between distinct supports in consecutive perverse degrees. No equivariant splitting of $C$ is assumed.

The result constructs scalar-compatible exterior actions on the rows
$$R_{it}(m)=\bigoplus_n H^m(B_{t,n})_{y_i}$$
for every occurring support $Z_t$. They lower the perverse index on generators and are the indicated blocks of the total action. Set $M_i=R_{ii}(-\dim Z_i)$. The remaining transfer hypothesis is that whenever $Z_i\subsetneq Z_t$, freeness of $M_t$ over $\Lambda V_t$ implies freeness of every $R_{it}(m)$ over $\Lambda V_i$. With this implication, descending induction gives freeness of each $M_i$ and `FreeSupportAction` for $Z_i$.

The statement takes the ranks, actions, lift conditions, total freeness and transfer implication as inputs. Their geometric construction and the interpretation of $\delta_i$ as the minimum affine dimension are separate questions.
