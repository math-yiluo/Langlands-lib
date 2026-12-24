# Compatible measures in both directions across a wall

Assume that $Q$ and $P$ refine $L$ by $T$ and its opposite and that the representative of the lift is one. Start with a single measure $\mu_0$ on $N_T$. The forward map to the quotient is `Refines.quotientHomeo`. The reverse map `Refines.reverseHomeo` first takes the Cartan involution to $N_{T^{\mathrm{op}}}$ and then projects to the reverse quotient. The image measures are `Refines.quotientMeasure` and `Refines.reverseMeasure`.

`Refines.measuredChart` proves the coordinate properties for this pair whenever the inner split space is contained in the prescribed line. Both maps are homeomorphisms. In particular, they are measurable for Borel spaces, and their pushforwards give exactly the two measures used by the chart.

For Haar $\mu_0$, its Cartan image is again Haar by the continuous group isomorphism `Refines.cartanEquiv`. Functoriality of pushforward therefore gives the reverse measure law from the forward calculation with the roles exchanged. The reverse measure, like the forward one, is finite on compact sets. This fixes the relative scale between the two directions while leaving the initial Haar scale free.
