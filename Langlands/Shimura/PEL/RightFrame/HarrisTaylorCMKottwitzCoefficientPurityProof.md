# Pointwise purity of the Harris coefficients

`cmHarrisCoefficientPointwisePurity` proves `CMHarrisCoefficientPointwisePurityStatement`. Suppose a central scalar $t$ acts through $t^w$. For every smooth proper coefficient model in the statement, its restriction to the closed fibre is pointwise pure of weight $w$ at every coefficient place above the chosen rational prime.

## Reduction to the generic point of a lift

If the coefficient prime belongs to the place ideal, each generic stage is killed by a power of that prime. Faithfulness of restriction for the finite locally constant stages on the smooth trait model gives the same annihilation on the model. The model also supplies an annihilator prime to the residue characteristic. Bézout's identity makes each stage zero, so there are no eigenvalues to test. This is `cmHarrisCoefficientPointwisePure_of_residuePrime`.

In the other case the coefficient prime is nonzero in the residue field. Write $q$ for its field cardinality and $Q=q^j$ for the power being tested, with $j>0$. Apply `coefficientModel_isPointwisePure_of_unramifiedGenericPointFrobenius`. A fixed point descends to the degree-$j$ residue extension. Smooth lifting and uniqueness in an étale neighbourhood give an integral point fixed by inertia and the chosen Frobenius power. Comparing finite locally constant sections along this lift identifies the closed point operator with generic pullback and makes inertia trivial on the generic coefficient section diagram. The comparison intertwines the operators after passing to the limit and extending scalars.

## The framed family and its reduction

`cmHarrisCoefficientPoint_hasWeilEigenvalues_of_unramified` handles these generic sections. The separate comparison `cmHarrisCoefficientPointTateIntertwiner` in `HarrisKottwitzCoefficientTateAction` identifies their coefficient space with $K_\lambda\otimes_K W$. The pullback acts there by the representation of the same local similitude that acts by right multiplication in Tate frame coordinates for **inverse** monodromy. The inverse geometric Frobenius acts on residues by the $Q$th power, giving multiplier $Q$ by the Tate twist calculation. Inertia has multiplier one.

The smooth proper model in the statement supplies the coefficients. To analyze the abelian variety of the generic frame, pass separately to a finite local extension giving semistable reduction. For a suitable inertia action $H$ and positive power of inverse Frobenius, the kernel of $H-1$ carries the semiabelian filtration. The image of $H-1$ is the toric part, with eigenvalue $Q^d$ for the power $d$ used in the comparison. The abelian quotient contributes weight one for $Q^d$ by the finite-field Frobenius Weil theorem. This calculation allows a toric part even though inertia acts trivially on the coefficient space.

The scalar hypothesis specializes to `HasRationalScalarWeight` by evaluating it on the scalar similitude. The filtered Tate frame criterion uses this character and the trivial coefficient action of inertia to give weight $w$ for the powered coefficient operator. Descent of Weil weights along positive powers gives weight $w$ for $Q$ itself. This holds for every complex embedding in the pointwise test, and the lift comparison transfers it to the closed fibre.
