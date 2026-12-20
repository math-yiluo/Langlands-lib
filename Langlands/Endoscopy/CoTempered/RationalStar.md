# The inducing packet member in rational coordinates

In the proof of Lemma 7.2.3, the first Jacquet module tested for a constituent with a negative twist is that of $\pi_0$. The comparison here applies to this inducing representation itself. It transports a given occurrence and makes no assertion that a negative twist occurs. See Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 125 and Appendix C.1, pp. 165–167 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

For `X : StarCaseData W` and `S : StarCaseRealization X T`, write `D = X.D`. The key data `T` already identify `D.inducing` with the marked member at `p.residual`. Applying dependent congruence to `StarMember.rep` gives `StarKeyData.inducing_rep`. It identifies `D.π₀` with the model of the label at `T.inducingOcc`. The equality is heterogeneous because each action's group depends on its marked member. The field `D.residual` instead refers to the tempered part of the chosen standard module.

Use the canonical local field structure on `D.factors.F.Carrier` and the topology of `fieldData D.factors.F D.factors.E` on `D.factors.E.field`. The group and fields lie in the same universe `u`.

* `StarData.inducing_occurs` takes a classical parabolic system on `D.G₀` with a connected rational realization `A`. At each maximal proper member `P`, it applies `occurs_point_iff` and `occurs_standard_iff` to `A.data P h` and `D.π₀`. The representation universe is arbitrary.
* `StarData.inducing_inSeries` uses only a rational chart on `D.G₀`. The chosen model of the inducing packet label is irreducible by construction. In carrier universe `max (u+1) r`, `RationalRealization.exists_inSeries` therefore supplies a standard cuspidal series for its pullback. For the system above the same chart is available as `A.toRationalRealization`.

The two applications use `D` directly. They require neither the good-parity conditions of `S` nor any parameter identities. Existence of a connected realization and passage to disconnected groups lie outside these comparisons.
