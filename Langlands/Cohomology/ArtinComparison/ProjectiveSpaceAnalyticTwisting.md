# Twisting holomorphic modules on complex projective space

`complexProjectiveAnalyticTwist n d` sends a holomorphic module \(F\) on
\(\mathbf P^n(\mathbb C)\) to \(F(d)=F\otimes_{\mathcal O}\mathcal O(d)^{\mathrm{an}}\).
The module \(\mathcal O(d)^{\mathrm{an}}\) is obtained by pulling the algebraic
integer tensor power of the hyperplane line bundle back along the analytification
map. Pullback commutes with the tensor product and carries the structure sheaf
to the structure sheaf. These comparisons transport the addition and zero laws
for algebraic tensor powers to isomorphisms \(F(a)(b)\cong F(a+b)\) and
\(F(0)\cong F\).

`ProjectiveSpaceAnalyticTwistStalkGenerationStatement` expresses the section
condition used in the proof of Serre's [GAGA, Lemme 8](https://doi.org/10.5802/aif.59).
For each coherent holomorphic module \(F\) on complex projective space and each
point \(x\), there must be a nonnegative integer \(m\) and a finite family of
global sections of \(F(m)\) whose germs generate \(F(m)_x\) over the holomorphic
stalk ring. The degree and the family may depend on \(x\). The free-module
coproduct identifies such a family with a map \(\mathcal O^{\oplus r}\to F(m)\).
The tensor-stalk comparison identifies
the stalk of its twist by \(-m\) with the tensor product of its original stalk map
and an identity. Tensoring a surjective linear map preserves surjectivity.
Commuting the tensor product and analytification with the relevant coproducts
identifies the resulting source with the analytification of
\(\mathcal O(-m)^{\oplus r}\). The addition and zero isomorphisms identify the
target with \(F\). This proves `projectiveSpaceAnalyticStalkGeneration_of_twists`.
