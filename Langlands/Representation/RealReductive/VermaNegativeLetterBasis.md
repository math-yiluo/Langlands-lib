# Verma basis indexed by negative letters

`negativeLetterBasis` reindexes the ordered basis of the mirror Verma quotient. Its indices are arbitrary natural exponents on the letters of negative real weight. Extending by zero recovers the original indexing, preserving total degree and the weight sum.

For a coordinate of strictly higher total degree, `negativeLetterBasis_action` says the action of a basis letter has nonzero entry exactly when that letter is negative and its exponent is increased by one. This follows by transferring the leading coordinate formula through extension by zero. `negativeLetterBasis_weight` gives the Cartan eigenvalue as the generating weight plus the sum of letter weights counted with multiplicity.
