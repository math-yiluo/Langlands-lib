# Matching joined charts with marked interval lists

`tailIntervals L t` lists the intervals from zero-based index `t` onward in chart order, storing each length minus one and its label. `tailSlot` translates a list position back to the chart. `joinTargetsEquiv` subtracts the length of the prefix ending at `j` to identify later intervals with label `L j` with all occurrences of that label in the tail. Its inverse adds the prefix length. This keeps positions distinct even for repeated identical intervals.

For the shorter chart of `IsJoinBase` with one fewer interval, `tailIntervals_eq` identifies its tail starting at `j.val` with the original tail starting at `j.val + 1` after lengthening the corresponding marked occurrence. The proof writes lengthening as a list update, checks each slot through the ordered deletion map and uses positivity of the old length. `marked_index` computes the retained index. Thus `markTail_eq` identifies the entire marked list, including both neighbouring lists, by its underlying list and the length of the prefix before the mark.

These identities connect the joined interval charts of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, pp. 661–662, with the marked counting in the descent on pp. 663–664. They concern ordered indices and labels only.
