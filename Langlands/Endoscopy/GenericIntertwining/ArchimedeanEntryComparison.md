# Split Whittaker comparison with signed matrix entries

This is a change of measure in the split case of AGIKMS v3, §1.7 and Theorem 1.8.1. It identifies the scalar that compensates for the use of `EntryFrame.volume` on the target. The source frame $A$ and target frame $E$ may use different families of real entries. `MovesEntries` requires each target entry, pulled back along the representative, to agree up to sign with a source entry. The integration scale $s$ must be nonzero.

`entryCorrection` is the product of `volumeScale` for the source bases and scale $s$ over the directions crossed from the base chamber to $j$. The chart hypothesis `SplitCharts` furnishes `SplitWalls` for these bases. The formula `SplitWalls.splitMeasure_eq`, the identification of the label measure with the transported root volume, and `EntryFrame.volume_eq` then give

$$
 \mathrm{splitMeasure}(j)=\mathrm{entryCorrection}(A,s,j)\,\mathrm{volume}(E,s,j).
$$

The product is positive by nonvanishing of the left side. `matches_entry` transfers this factor to the scalar in the matching condition. `RealTrace.entryData` uses the target volume and multiplies the ground product by this constant. Its two defining expressions can be formed without a transport assumption. Under `MovesEntries` and the chart hypotheses, `entry_normalizes_iff` applies `Matches.normalizes` in both directions, so the same smooth meromorphic family is normalized by these data exactly when it is normalized by `RealTrace.splitData`.

A `SplitPresentation` can use bases and a scale independent of the two frames. Its smooth existence theorem now gives `exists_entry`. Under the cuspidal Jacquet existence, inducing datum, Levi symmetry, real trace and entire Jacquet hypotheses, let a regular family be given by the target volume and the ground product multiplied by a complex unit $k$. `whittaker_iff_entryCorrection` rescales the unit comparison, so the Whittaker equation holds exactly when $k$ equals the displayed correction. `exceptional_iff_entryCorrection` uses the translated Jacquet family on the equal chamber and gives the identical criterion for the equation with the left translation by the exceptional representative. The formulas do not assert that the product of the wall factors is one for arbitrary entries.
