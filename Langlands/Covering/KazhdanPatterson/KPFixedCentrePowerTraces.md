# Traces of the matching finite factors

`KPTraceCoverData.HasPowerTraceFactors` records how two compact local factors act in representations. Given a test $u$ over regular powers, it supplies an ordinary test $l$ and a covered test $y$ in twisted coordinates. The ordinary factor and the transport of $y$ to the adelic local model satisfy `LocalTest` and are locally constant. Their central averages satisfy `IsKPPowerMatch` and have regular elliptic support if $u$ lies over elliptic powers.

For the given group Haar measures the traces have the following form.

* For every genuine admissible covered representation $\rho$, the trace of $y$ is $b$ times the trace of $u$ in $\rho$.
* For every admissible pair $\rho,\pi$ satisfying the character lift identity, the trace of $l$ in $\pi$ is $a$ times the trace of $u$ in $\rho$.

`exists_powerTraceFactors` gives nonzero $a,b$ simultaneously for all such tests and representations. The two group Haar measures and the two central Borel Haar measures can be fixed arbitrarily. The constants work for all compatible characters with ordinary character trivial on the positive real ideles.

## Proof

Use the rescaled star pullback and genuine projection from `exists_powerFactors`, with scales $a_0,b_0$. The theorem `distribution_antiGenuineProjection` gives $b=b_0$. The trace identity `kpTrace_of_characterLift` uses an ordinary Haar measure $\mu_0$ determined by the covered measure. Write $\mu_0=s\mu$ for the specified ordinary measure $\mu$ and $s>0$. By `distribution_smul_measure` the ordinary trace changes by $s$. Taking $D$ to be `kpTraceTransferFactor` gives $a=a_0/(Ds)$, which is defined and nonzero by `kpTraceTransferFactor_ne_zero`.
