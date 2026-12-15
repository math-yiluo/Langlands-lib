# Local words and the full central average

The word argument for spectral isolation inserts a sequence of local
convolutions into the factors of a tensor. `kpTracePlaceWord` discards
letters at other places and removes the place label from each retained
letter. `kpTraceInsertWordAt.place` identifies the resulting coordinate
with the action of this subword. This uses injectivity of the map from
letter places to tensor coordinates. Induction on the list applies the
update at the specified coordinate and skips every other update, preserving
the order even when a place occurs repeatedly.

`kpTraceInsert.center` allows a continuous parametrization $j$ of the
left translates, a compactly supported continuous density $b$ and a
compactly supported continuous test $f$. Averaging the inserted test
against a continuous character of the centre gives the same result as
inserting into the averaged test. Indeed, at $g$ the double integrand
can be nonzero only if $x$ lies in the support of $b$ and the central
variable lies in $j(\operatorname{supp} b)\operatorname{supp}(f)g^{-1}$.
The centre is closed. These bounds give compact support and justify
Fubini with the stated measures. Centrality then interchanges the two
translations. Induction using compact support and continuity of each
intermediate test proves `kpTraceInsertWord.center` for a whole local
word. Compact support is imposed on the original test before averaging.
