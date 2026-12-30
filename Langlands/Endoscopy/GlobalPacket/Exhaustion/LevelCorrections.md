# Proper corrections at a common level

`LevelCorrectionsStatement` computes the correction of
`HeckeSystem.SimpleFamily.Balance` from level data. Fix an expansion $Y$
with `AtParameters` for a comparison, simple sites $Z$ with spectra $Q$,
and a compatible family $V$ of symmetric representatives. For all
sufficiently large finite sets $L$ of finite places, **simultaneously for
all parameters** $\psi$, the relation `LevelCorrections.Value` holds
exactly for the original weighted correction at $V$. Thus the value exists
and is independent of the allowed choices at those levels. The threshold
can depend on $V$.

`Value` sums with the system coefficients over the finite support of $V$.
At a datum outside the simple set, `Row` uses the full stable parameter
form on the representative. At a simple datum, `Row` asks for a test at
level $L$ representing that coordinate and a matching family on the proper
system at $t=\Phi.t(\psi)$. The value there is

$$
 H.\mathrm{remainder}(\delta,\delta.\mathrm{fibre}(q\circ\mathrm{classOf},t,c),l)
 - \sum_{i\in B.\mathrm{active}(L)}\iota_i\,
      (B.Y_i).\mathrm{component}(q\circ q_i,C'_i,c)(g_i),
$$

where $c=\Phi.c(\psi)$, $q$ is the transfer from the simple site, and
$q_i$ is the transfer into it. The first term uses the ordinary inducing
model of $Q$ and its level display $\delta$. The second uses the proper
system and its class expansion at the same radius. Neither term refers
to predicted packet multiplicities.

The derivation uses `SpectralExpansion.AtParameter` for simple rows,
`correction_product` for the remaining rows, and the compatible levels
of the Hecke spaces. This is an internal step toward the comparisons of
Arthur, *The Endoscopic Classification of Representations*, §1.5,
pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5,
pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8). It assumes the parameter
comparison and model inputs. It implies neither vanishing of the proper
terms nor a packet classification.
