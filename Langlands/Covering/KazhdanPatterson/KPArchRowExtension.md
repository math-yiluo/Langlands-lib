# Triangular integrals under powering of the diagonal

`KPArchRowExtension` derives an arbitrary rank comparison from the complex
column integral in `KPArchColumnIntegral`. For a complex matrix $T$, put
$R(T)=T^{\mathsf t}(T^{\mathsf t})^*$. This is the transpose of $T^*T$.
`HasSingularSquares T x` means there is a unitary $U$ with
$R(T)=U\operatorname{diag}(x)U^*$. The definition allows any ordering.

For measurable $F$ on complex $r$ by $r$ matrices, `rowIntegral a F` denotes
iterated Lebesgue integration of $F$ on upper triangular matrices with
prescribed diagonal $a$. The variables are the entries strictly above the
diagonal, with the first row integrated first. In rank zero the value is
$F(0)$. The weight `triangularWeight n x` is

$$D_n(x)=n^{\binom r2}\prod_{i<j}\sum_{l=0}^{n-1}x_j^l x_i^{n-1-l}.$$

For $n>0$, let $F,G$ be measurable complex-valued functions on matrices.
Suppose that for every strictly increasing positive $x$ and every pair
$T,S$ having singular squares $x,x^n$ respectively, one has
$F(T)=D_n(x)G(S)$. Here and below powers of tuples are componentwise.
Then `rowIntegral_pow` proves, for every diagonal $a$ with nonzero entries,

$$\texttt{rowIntegral}\ a\ F = \texttt{rowIntegral}\ (a^n)\ G.$$

The assertion concerns iterated Bochner integrals in Lean's total convention.
Replacing these by integrals for a product measure requires separate
integrability arguments.

## Proof

Adjoin a row $(b,(Uv)^{\mathsf t})$ to the top of $T$, with a column of
zeros below $b$. The transpose Gram matrix of the result is the conjugate
by $\operatorname{diag}(1,U)$ of

$$\operatorname{diag}(0,x)+(b,v)(b,v)^*.$$

This follows by matrix multiplication. Permuting the eigenvectors in the
spectral theorem puts the singular squares in the order of `columnSpectrum`.
The substitution $v\mapsto Uv$ preserves volume. Indeed, the determinant
of the underlying real linear map is the squared modulus of the complex
determinant, which is one by unitarity.

`integral_extendRow_pow` applies the one-column formula in the two
respective eigenbases. For a remaining block of size $k$ with singular
squares $x$ and an enlarged spectrum $u$, the relative weight satisfies

$$\texttt{columnWeight}\ n\ x\ u\cdot D_n(x)=D_n(u).$$

Thus integrating the first row preserves the comparison hypothesis in one
smaller rank. The integrated functions are measurable by continuity of
row extension and measurability of parameterized integrals. Induction
finishes at the empty matrix, where the weight equals one.
