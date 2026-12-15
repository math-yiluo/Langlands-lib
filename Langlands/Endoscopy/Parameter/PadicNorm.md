# Arithmetic norm and positive square root on the local Weil group

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, PDF `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.1 p. 16, send arithmetic Frobenius to a uniformizer of norm $q^{-1}$. The associated L-parameter in §1.5 p. 19 uses the positive half power of this norm. This module implements the normalization on the actual p-adic group in `Langlands.Weil.Local.Assembly`.

Take a prime `p`, `[Fact p.Prime]`, `F : PadicField.{u} p` (the field playing the role of $E$) and set

$$W=\texttt{localWeilGroup F},\quad q=\#\texttt{(localResidueField F)},\quad d(w)=\texttt{localDegreeInt F w}.$$

The Library uses **geometric** degree, so $d$ is $+1$ on geometric Frobenius and $-1$ on arithmetic Frobenius. In `Langlands.Endoscopy.Parameter`, `padicNorm F` supplies $q^{d(w)}$ and `padicHalfNorm F` supplies $\sqrt{q^{d(w)}}$. The degree is continuous into the discrete integers, and positive real integer powers are multiplicative in the exponent for $q>0$. Composition gives the positive continuous norm. `padicNorm_complex` uses `Weil.Local.normCharacter_apply` and the power law for a negative exponent to identify its complex value with the **inverse** of `Weil.Local.localNormCharacter F w`. `padicNorm_arithmetic` evaluates on the inverse of `localGeometricFrobenius F` by its degree theorem, giving $q^{-1}$. `padicHalfNorm_spec` proves positivity and the square identity by real square root properties. In particular the half norm at that inverse lift is $\sqrt{q^{-1}}$.

For any dimension `N` and `ψ : ARep .nonarchimedean W N`, `padicAssociatedHom F ψ` is a homomorphism from $W\times\mathrm{SL}_2(\mathbb C)$ to $\mathrm{GL}_N(\mathbb C)$. The evaluation example checks by definitional equality that $(w,d_0)$ is sent to $\psi((w,d_0),\mathrm{diag}(t,t^{-1}))$ with $t=\texttt{padicHalfNorm F w}$.

The last three Lean examples check these precise specializations, each conditional on the indicated proposition.

* `AssociatedLStatement .nonarchimedean W N (padicNorm F)` supplies `IsL` for this homomorphism by extracting the validity witness at `ψ`.
* `TemperedSpecializationStatement .nonarchimedean W N (padicNorm F)` evaluates it as $\psi((w,d_0),1)$ under `TemperedA ψ` by applying the homomorphism equality at $(w,d_0)$.
* `SwapInvolutionStatement W N` applies twice-exchange to any `AClass .nonarchimedean W N`, as in §1.10 p. 29.

The example does not prove the three general statements or compare the two reciprocity isomorphisms.
