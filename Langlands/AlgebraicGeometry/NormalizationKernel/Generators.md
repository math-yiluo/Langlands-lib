# Functions from sections of a framed line

This affine generation argument is used to prove surjectivity in the
conductor description of `NormalizationKernelStatement`. A framed line
$L$ determines functions upstairs on the preimage of $V$ by pulling
back sections over $V$ and taking their coefficients in the specified
frame. `Realizes` describes this set of functions. It is closed under
addition and multiplication by functions downstairs. If $v$ represents
$L$ on a smaller open, multiplication by $v$ converts the function
into the pullback of the coefficient in the corresponding local frame.

`Patch.generates` proves that these functions generate the unit ideal.
At a point upstairs take a frame downstairs on a principal neighborhood
of its image. By quasi-coherence and the extension lemma
`Modules.AffineVanishing.exists_pow_smul_eq_res_aux`, multiplication
by a power of the defining function extends that frame to a section on
$V$. Its coefficient upstairs is a unit on the preimage of the
neighborhood. These principal opens cover the affine preimage of $V$.

`Patch.choose_function` uses the auxiliary ideal $J$ of `Reduces`.
Modulo $J$, any coefficient upstairs can be replaced by one from
downstairs, by surjectivity onto the upper conductor algebra and
residue detection. Induction on ideal span gives a realized function
with the same residue as one modulo $J$.
