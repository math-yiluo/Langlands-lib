# Nested segments with a common final coordinate

On the cuspidal line of a given segment, `endingAt b i` is the interval
\([b-i,b]\). Every such interval has the same final weak class. For
\(i+1\) preceding members, removing the final member gives
\([b-(i+1),b-1]\), so the nonempty initial pieces form another family
with a common final coordinate.

The enumeration `commonEndLadder b k` contains one segment of each
length from one to \(k\). Its initial weak classes are distinct by
injectivity of the weak class as a function of the line coordinate.
Under uniqueness of the positive reducibility exponent, any weak
linkage of two of the intervals would align their coordinates.
Equality of the weak classes on the common line forces that shift to
be zero. The common final coordinate forces one interval to contain
the other, which contradicts weak linkage.

This derived family is a one-sided version of the nested segments used
in the repeated-cuspidal comparison of Lapid and Mínguez, *On parabolic
induction on inner forms*, Appendix A, Lemma A.5, manuscript pp. 47–48.
The common final class is the class to be selected by the final block
in a Jacquet module. The distinct initial classes allow the
distinct-head criterion for segment socle products to apply.
