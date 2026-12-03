# Initial truncation and precedence

`precedenceOrdered_endpointSeparated` gives the endpoint condition of
Zelevinsky's Theorem 6.2. If a later segment begins at the successor of
an earlier end, the integral coordinates satisfy the three inequalities
for the earlier segment to precede the later one. This contradicts the
precedence order.

`precedenceOrderedList_filterMap_lower` treats the truncation in the
rank induction for Theorem 6.1(a). If one surviving truncation precedes
another, restoring both last members adds one to both upper endpoints.
This preserves the strict endpoint inequalities and the overlap or
adjacency. The original segments would then have been in the same
precedence relation. The list argument keeps the relative order and
discards the singleton segments, whose truncations are empty.

The interval criterion is from §4.1, printed p. 184. The use of
the endpoint condition and truncation in the induction is on printed
p. 188. The retained source is `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
