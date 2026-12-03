# Exponents in the comparison of two positive reducibility points

In the comparison of two positive steps, let \(a>1\) be the ratio of the larger step to the smaller one. `exists_reducibilityComparison_interval` takes \(k=\lceil a\rceil-1\), so \(k\ge1\) and \(k<a\le k+1\). `reducibilityComparisonWord k a` puts \(a\) before the descending string \(k,\ldots,0\). Its sum is \(k(k+1)/2+a\), and `reducibilityComparisonMean k a` divides that sum by the length \(k+2\).

`IsReducibilityComparisonShuffle p` says that reading the word at the indices \(p(i)\) preserves the order of \(k,\ldots,0\) and puts \(a\) before \(0\). These order conditions force \(0\) to be last. In any shuffle the position of the \(i\)-th term of the descending string, indexed from zero, is at least \(i\). Thus at every position \(i<k\) the label is at least \(k-i\), since the extra label also exceeds \(k\).

For \(k<a<k+1\), the mean \(e\) is less than \((k+1)/2\). The lower bound on the centered sum over a prefix of length \(1\le j\le k\) is \(j(k-(j-1)/2-e)>0\). The prefix of length \(k+1\) has centered sum \(e>0\), since the complete centered sum is zero and the last centered label is \(-e\).

The final theorem rules out a permutation of the centered labels obtained by reversing a permitted shuffle and negating its centered labels. The resulting first label would be \(e\), so the corresponding original label would be \(2e\). In fact \(2e-a=k(k+1-a)/(k+2)>0\), and every original label is at most \(a\).

These are the finite order and real exponent calculations in the noninteger branch of Lapid–Mínguez with Tadić, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Appendix A, Lemma A.3, manuscript PDF pp. 46–47. Kaplan–Lapid–Zou use this comparison for the covers after Proposition 7.2, printed p. 1082. The prefix bound follows by estimating each position of the shuffle. [Lapid–Mínguez with Tadić](https://arxiv.org/abs/1411.6310) · [Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659)
