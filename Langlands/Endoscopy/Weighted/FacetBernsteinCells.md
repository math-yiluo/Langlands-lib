# Double coset labels and contraction

The predicate `Bernstein.Labels K c` records exactly the double coset information used in the parabolic cell calculation for `FacetHeckeRealization`. For a group $G$ with a topology, a compact open subgroup $K$, a type $W$ and a function $c:G\to W$, it means
$$
c(x)=c(y) \quad\Longleftrightarrow\quad x\in KyK.
$$
This abstracts the uniqueness of the motion in `IwahoriBruhatStatement`. The predicate itself imposes no surjectivity or group law on the labels.

With a group law on $W$ and a choice of representatives, the level product lemmas give multiplication of labels and uniqueness of the intermediate coset $zK$ when lengths add and the corresponding operators multiply. A two-term relation allows two possible labels. Descending on the length of a fixed right factor $y$ gives a finite set of possible corrections $c(x)^{-1}c(xy)$ independent of $x$. The length zero case uses additivity directly.

For contracting elements $D_N$ and chosen lifts $\sigma_m$, suppose $c(D_N\sigma_m)=c(D_N)m$. For fixed $x$, the finite correction set gives a compact union of sets $xK\sigma_m^{-1}$. At every $N$ some element of that union conjugates into $K$ by $D_N$. The compactness criterion assumed by `Labels.cover` supplies an element of the parabolic in the union, giving $x\in P\sigma_m K$.

In the other direction, convergence of $D_N p D_N^{-1}$ to a Levi element and openness of $K$ determine the eventual label of $D_N p$ under the hypotheses of `Labels.eventually_parabolic`. For $ua\in PK$, compare the eventual label of $D_Nua$ with the label obtained after multiplication by $a^{-1}$. Length additivity and separation of the compact and translation labels give $u\in K$. Uniqueness of the intermediate coset then gives $a^{-1}ua\in K$. These hypotheses are explicit in `Labels.translation_unique`.
