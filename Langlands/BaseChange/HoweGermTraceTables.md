# The matrix sum for the rotation-test trace

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 11 (printed pp. 877–878), evaluates
rotation-test traces by summing products over nonnegative integer tables
with fixed row and column sums. The first calculation uses \(r\) repeated
columns. The second keeps the tables of the form \(rB\), where \(B\) has
entries in \(\{0,1\}\).

`incidenceCount_repeated_columns` evaluates the count for the first
calculation. A row sum \(r a_i\) across \(r>0\) columns forces \(a_i\leq 1\).
In that case each column consists of the same subset of rows, namely those
with \(a_i=1\). This table has the required column sums and is unique.

`howeGermTraceTables` assumes that each column factor vanishes when a
column has an entry outside \(\{0,r\}\) and is constant on the surviving
columns of that margin. It restricts the sum to tables whose entries are
all zero or \(r\). Keeping the rows with entry \(r\) in each column gives
a zero-one table with the unscaled margins. The inverse multiplies the
indicator entries by \(r\). The sum therefore gives the incidence count
times the product of the column factors.
