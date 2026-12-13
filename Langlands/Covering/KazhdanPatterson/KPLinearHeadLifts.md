# Linear lifts with compatible scalar character

These conditional lemmas organize the central character and linear classification steps in Zou's Proposition 3.16. They start with a genuine irreducible essentially square-integrable representation of a positive-rank cover and its central character $χ$.

On the coefficient group, $χ$ agrees with the prescribed genuine character by evaluating the two actions on a nonzero vector. Restricting $χ$ along the scalar power homomorphism gives a linear scalar character trivial on $μ_n$. `exists_kpLinearLift_with_character` applies the fixed-character correspondence hypothesis to obtain a linear lift with this character.

`scalarPowerLift_character_of_lift` also assumes linear lift uniqueness. It compares any indicated essentially square-integrable lift whose scalar character is trivial on $μ_n$ to the one just constructed. Transport along the equivalence and uniqueness of the scalar action give the desired equality on scalar powers.

`exists_kpLinearHeadLift` instead uses the linear segment classification hypothesis to realize the constructed lift as a segment head up to equivalence and rank reindexing. The head supplies a representative of its cuspidal base, which has a scalar character. The proof transports the lift and its character to the head, using that reindexing preserves scalar matrices.
