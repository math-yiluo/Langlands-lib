# Restriction of the section norm to a maximal subfield

Suppose $L\subset K\subset M$, with $K$ the center of the Harris algebra $A$, and $M$ embedded as a $K$-algebra in $A$ with $[M:K]=n$, the reduced degree. Then `sectionNorm_subfield` identifies the section norm of an element from $J\otimes_{\mathbf Q}M$ with its component norm for $M/L$. This permits evaluation on the CM field of a regular element even when the element being evaluated has coefficients in a larger field.

`componentTower` identifies $F\otimes_L M$ with $(F\otimes_L K)\otimes_K M$ over $F$ by sending $r\otimes m$ to $(r\otimes 1)\otimes m$. Lean obtains it by the scalar extension equivalence and interchanging the factors of the intermediate tensor product.

To prove the restriction formula, write $R=K\otimes_E(E\otimes_{\mathbf Q}J)$ for the relative center. In $R\otimes_K M$ the input $r\otimes m$ becomes $(1\otimes(1\otimes r))\otimes m$. The restriction formula `reducedNorm_eq_field_norm_tensor` computes the relative reduced norm as the determinant norm down to $R$. Extend this norm along the homomorphism from $R$ to $F\otimes_L K$ induced by the chosen embeddings. On pure tensors the resulting element agrees with projection to the component followed by `componentTower`. Naturality and transitivity of the determinant norm now give the claimed equality.
