# Proof of finite parity for the fixed-point Dieudonné realization

`harrisKottwitzFixedPointFiniteParity` proves
`HarrisKottwitzFixedPointFiniteParityStatement`. Its route is the proof of
`harrisKottwitzRegularVirtualEvenComparison`, with the Dieudonné realization
fixed at the start instead of chosen by `VirtualDieudonne.exists_coherentSource`.

Fix the supplied reference $Z$. The residue closure is algebraically closed of
characteristic $p$. Take the finite source $d$ to be
`VirtualDieudonne.primitiveSource` and its coherent dual to be the element
chosen from `VirtualDieudonne.primitiveSource_coherentDual`. The realization
$\Delta$ built from them is `fixedPointDieudonne v` by definition. The
characteristic and algebraic-closure instances are propositions, so the proof
records this as `rfl`.

* `VirtualDatum.alternatingFrame_of_coherent` turns this coherent dual into the
  alternating frame for the polarization of $Z$.
* The initial comparison and `nonempty_frame` give a spanning Frobenius frame.
  `VirtualReference.exists_atP_pairedFrame` then gives a rational change $b_p$
  and a paired frame $q$ for $\Delta$.
* The admissibility data give the virtual reference conditions, with $\delta$
  as the norm and lattice witness. `VirtualReference.exists_normComparison`,
  applied to $q$ with `VirtualCMModel.exists_geometricPeriod_index` in even
  degree, gives a change $b_0$, a `RationalAwayFrame` for $b_0$ and
  $$N_p(b_p)\iff\bigl(N_p(b_0)\iff N_\infty(b_0)\bigr),$$
  where $N_w$ denotes `EvenAt L` at $w$ with scalar one.
* `PairedFrame.isVirtualFrame` and the Weil duality
  `VirtualDatum.isWeilDual_weilTowerIso` turn the same $q$ into
  `MatchesAtP` for $\Delta$ and $b_p$.

`VirtualReference.RationalAwayFrame.exists_differences` takes the frame, this
match and the sign relation. It returns one family $\beta$, with at-$p$ entry
$b_p$, that satisfies both `Z.Differences compatibility U t Δ β` and
`β.FiniteParity L`. This is the conclusion for `fixedPointDieudonne v`.

## The regular geometric fibre

`fixedPoint_finiteParity` specializes the theorem to a regular class $i$ of the
test datum $T$. It uses the period extension `fixedPointExtension c T hv`, the
representative `tripleRepresentative D C T i.val` and the reference
`VirtualAdmissible.reference P v hAway hdiv`. Its type is exactly the even-degree
parity hypothesis of `regularFibreEquiv_of_parity` in
`HarrisKottwitzFibreHasse`.
