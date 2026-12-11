# Extremal endpoint choice for two centered segments

Write \([a_i,b_i]\) for the real endpoints of centered segment \(i\), in the order \(i=0,1\) of the inducing blocks. The two segments are unseparated in the sense of `SegmentEndpointsSeparated`. This is the endpoint inequality tested in the reduction of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §§ I.7–I.8, after dropping the discrete-series parameter term.

The theorem `centeredSegmentPairEndpointChoice` gives four possible choices of an extremal entry. A highest entry can come from segment \(0\), or from segment \(1\) with \(b_1-b_0<1\). In either case its segment maximizes the pair \((b_i,a_i)\) lexicographically. A lowest entry can come from segment \(1\), or from segment \(0\) with \(a_1-a_0<1\). Its segment minimizes \((a_i,b_i)\) lexicographically.

When \(b_1<b_0+1\), the proof compares the upper endpoints and uses the lower endpoints to break ties. When \(b_0+1\le b_1\) and \(a_1<a_0\), the lowest entry is in segment \(1\). Otherwise \(a_0\le a_1\) and \(b_0<b_1\), so the lowest entry is in segment \(0\). Nonseparation then forces \(a_1<a_0+1\).
