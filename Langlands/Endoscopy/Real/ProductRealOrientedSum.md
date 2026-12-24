# Testing character identities by oriented exponents

An oriented exponent $a$ determines a continuous character $\tau_a$ of the $\rho$-cover by `orientedFrequency`, the continuous form of the weight lift. Given coefficients $d(a)$, `orientedSum` evaluates the sum of $d(a)\tau_a$ and `orientedFourier` collects its coefficients as a finitely supported function on continuous cover characters.

Assume the orthogonal section matches a discrete real sum. The cardinality formula `OrientedSpectrum.card` proves finiteness of the indexing type. By linearity, the character sum of `orientedFourier` equals `orientedSum`. With `IsConnectedRealPoints`, a compact Cartan with positive system, and a frame with independent forms, `ellipticCharacter_inj` implies injectivity of the frequency map. Consequently `orientedFourier_apply` recovers $d(a)$ at $\tau_a$.

With a connected Cartan and a Haar measure on the norm-one group, consider class weights $f$ and write $b_f$ for `weightedNumerator`. Every nonzero coefficient of $b_f$ lies in the support of a class. By `OrientedFamily.weightLift_of_occurrence` its frequency is $\tau_a$ for some oriented exponent. Thus two coefficient families $b_f$ and `orientedFourier` agree everywhere if and only if they agree on these frequencies. `weightedCharacter_iff_orientedSum` uses uniqueness of finite Fourier coefficients on the regular cover to give the equivalent identity

$$
\Delta(y)\sum_C f(C)\Theta_C(\bar y)=\sum_a d(a)\tau_a(y)
\qquad (y\text{ regular})
\quad\Longleftrightarrow\quad
\forall a,\ b_f(\tau_a)=d(a).
$$

Here $\Delta$ is the Weyl denominator and $\bar y$ is the projection of $y$.
