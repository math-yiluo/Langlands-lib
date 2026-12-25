# Proof of the first Tamagawa ratio

The theorem `tamagawaVolume` proves `TamagawaVolumeStatement` from the
module `Langlands.Stabilization.Descent.TamagawaVolume`. That statement
isolates the counting and integration in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.12,
pp. 904–907. The proof has three private lemmas, one for each
conclusion, and a final assembly.

## Counting the lifted classes

The lemma `integral_kernel_count` proves $|U|=|D|\,|B|$, where
$D=\ker(g|_K)$ and $B=\{x\in U: f(\pi x)=1\}$. Restrict $f$ to the
homomorphism $\varphi:f^{-1}K\to K$. Exactness, $\operatorname{im}f=\ker g$,
shows that the image of $\varphi$ is $D$. Choose an identification of each
fibre of $\pi$ with $W$. These choices give $U\simeq f^{-1}K\times W$, and
the same equivalence restricts to $B\simeq\ker(\varphi)\times W$. Lagrange's
theorem and the first isomorphism theorem give
$|f^{-1}K|=|D|\,|\ker\varphi|$. Hence
$|U|=|D|\,|\ker\varphi|\,|W|=|D|\,|B|$. All cardinals are `Nat.card`.

## The image volume

The lemma `integral_fibres` evaluates the integral in the compatibility
hypothesis. For $t\in g(K)$ the fibre $\{a\in K:g(a)=t\}$ is equivalent
to $D$ by translation (`MonoidHom.fiberEquivKer`). For $t\notin g(K)$
the fibre is empty. So the integrand is $|D|$ times the indicator
function of $g(K)$. Since $g(K)$ is measurable, the integral is
$\nu(g(K))\,|D|$. The compatibility hypothesis thus gives
$\mu(K)=\nu(g(K))\,|D|$. Multiplying by $|B|$ and using the count
$|U|=|D|\,|B|$ gives the second conclusion,
$\nu(g(K))\,|U|=\mu(K)\,|B|$.

## The ratio

The subgroup $g(K)$ has finite index and is measurable, and $\nu$ is left
invariant. So `MeasureTheory.Subgroup.index_mul_measure` gives
$[T:g(K)]\,\nu(g(K))=\nu(T)$ as extended reals. Taking real parts and
using $|P|=[T:g(K)]$ gives $|P|\,\nu(g(K))=\nu(T)$; this uses the finiteness
of $\nu$.

The set $U$ is finite and nonempty, so $|U|\ne0$. By the count, $|B|\ne0$
as well. The lemma `volume_ratio` is the remaining real algebra. Write
$z=\prod_{v\in V}|C_v|$. Then
\[
 |P|\,\tau_G\,|B|
 =|P|\,\tau_G\,\mu(K)\,z\,|B|
 =|P|\,\tau_G\,z\,\nu(g(K))\,|U|
 =\nu(T)\,\tau_G\,z\,|U|
 =\tau_I\,|B|\,d\,z\,|U| .
\]
The first step uses $\mu(K)z=1$, the second the image-volume identity,
the third the index identity, and the fourth the total-volume hypothesis
$\nu(T)\tau_G=\tau_I|B|d$. Cancelling $|B|\ne0$ and dividing by
$\tau_G|U|\ne0$ gives
\[
 \frac{|P|}{|U|}=\frac{\tau_I}{\tau_G}\,d\prod_{v\in V}|C_v| .
\]
