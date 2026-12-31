# The global real map $\epsilon$ and its orbital identity

`realEpsilon` proves [RealEpsilonStatement](RealEpsilon.md) in the orbital
coordinates of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.8.3, pp. 1116–1117. The proof takes the local
representatives of IX.8.2 (p. 1112), the partition of unity operators,
the component identity and compact bound, and the cuspidality and finite
types of the theta difference as hypotheses. All orbital identities below
hold on the prescribed regular generators, for every transfer presentation.

## Gluing the compact correction

Fix a test class $f$ and a component $p$. Write $E_\delta$ for its orbital
evaluation at a regular generator $\delta$, and let $d$ transfer to the
embedding of $\delta$. Put $T_f=\operatorname{thetaDefect}(f)$, the class
written ${}^c\varphi_f$ in IX.8.3. Write $C_d$ and $I_d$ for `compactDefect d`
and `defect d` respectively. Both differences take the endoscopic value
minus the ordinary value. The [component identity](RealDefectLink.md) is

$$
 C_d(f)=E_\delta(T_f)+I_d(f).
$$

Choose a compact set $H$ from `CompactBound`. At each semisimple point
$x$ choose a neighbourhood $U_x$ and a cuspidal compact class $q_x$ from
`LocalRepresentatives`. Thus $E_\delta(q_x)=I_d(f)$ whenever the support
of $\delta$ meets the twisted conjugates of $U_x$. Apply `Partitions` to
$H$ and these neighbourhoods. For its finitely many selected points
$x_i$, weights $\rho_i$ and operators $m_i$, form

$$
 \Phi_p=\sum_i m_i(T_f+q_{x_i}).
$$

Each summand is compact on every component and evaluates to zero on
regular generators of every other component. On $p$ one has

$$
 E_\delta(m_i(T_f+q_{x_i}))=\rho_i(\delta) C_d(f).
$$

Indeed, if $\delta$ avoids $U_{x_i}$, the weight vanishes. Otherwise use
the local identity for $q_{x_i}$ and the component identity. Summing gives
$(\sum_i\rho_i(\delta)) C_d(f)$. If $\delta$ avoids $H$, the compact bound
makes $C_d(f)$ zero for this very presentation. In the remaining case the
weights sum to one. Thus $E_\delta(\Phi_p)=C_d(f)$ in both cases.

`RealKData.Locus.glue` sums the $\Phi_p$ over the finite component set.
Only the matching component contributes to each evaluation. Both finite
sums preserve `FullCompact` because each projection is linear and its
compact classes form a submodule. This proves `AdmitsCorrection`.

## Characterization, linearity and cuspidality

For any witness of `AdmitsCorrection`, let $\phi_f$ be its chosen
correction. It satisfies the same compact orbital identity.
`RealKData.realizes_epsilon` subtracts $T_f$ and obtains

$$
 E_\delta(\epsilon(f))=E_\delta(\phi_f-T_f)=C_d(f)-E_\delta(T_f)=I_d(f).
$$

By `Locus.present` one can use a presentation at every regular generator.
By `Locus.separates` agreement on those evaluations implies equality of
classes. Applying this to each identity gives uniqueness. Conversely the
chosen classes satisfy `Correction` and `Realizes` by construction.
For additivity, use the same $d$ for $f+g$, $f$ and $g$ and apply linearity
of the scalar form $C_d$ or $I_d$. The same argument for scalar multiples
proves complex linearity of both maps, even though the local choices may
depend on the input.

For a nonelliptic regular generator, `Locus.meets` supplies a semisimple
point $x$ such that the generator cannot avoid any neighbourhood of $x$.
In particular it cannot avoid $U_x$. Hence $E_\delta(\epsilon(f))$ equals
$E_\delta(q_x)$, which vanishes by local cuspidality. Adding back the
cuspidal $T_f$ proves cuspidality of $\phi_f$. Finally

$$
 \epsilon(f)=\phi_f+(-T_f).
$$

The first summand is compact and cuspidal. The second is almost compact
and cuspidal with finite compact types, since negation preserves both the
vanishing and the component submodules `finiteClasses`. This is the
preliminary decomposition on p. 1117. Finiteness of compact types for
$\epsilon(f)$ itself is a separate assertion.
