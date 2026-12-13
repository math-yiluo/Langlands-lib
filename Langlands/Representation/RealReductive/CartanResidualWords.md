# Real directional words over the invariant symbols

`CartanRadial.wordSymbol` sends a list of real directions to the product of their images in the symmetric algebra of the complexification. The empty word gives the unit.

`CartanRadial.exists_residual_words` supplies the finite module decomposition used in Wallach, *Real Reductive Groups I* (1988), §7.A.4.2, printed pp. 278–280. It suffices that the action is by a finite group of complex algebra automorphisms and that the coefficient map covers every invariant symbol.

First the real words span over any complex subalgebra. Induction on the symmetric algebra proves that multiplication by any element preserves their span. In the generator case, tensor induction reduces this to multiplying by a complex scalar and prepending one real direction. Apply the result to the unit.

A basis identifies the symmetric algebra with a polynomial algebra in finitely many variables. It is integral over the invariant subalgebra by the finite group action, and of finite type over it, hence finite as a module. Extract a finite subset from the spanning words and index it by a finite ordinal. Expanding any symbol in this spanning set and lifting each invariant coefficient gives the claimed equality. No uniqueness of the expansion is needed.
