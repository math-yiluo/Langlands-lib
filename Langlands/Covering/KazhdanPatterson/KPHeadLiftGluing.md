# Determining the lift from a cut

`kpHeadLift_of_cut` implements the induction step behind Zou's Proposition 3.16. Assume the fixed-character correspondence, the maximal Jacquet formula for lifts, the linear segment classification and the covering product calculus. Suppose the terminal and initial covering heads lift to linear heads with scalar characters trivial on $μ_n$.

The full covering head is irreducible and essentially square-integrable by the head property and `kpSegmentEssentialSquareIntegrability`. It has its specified central character. `exists_kpLinearHeadLift` therefore produces a linear head of some segment $Δ'$ lifting it.

The proof obtains a socle at the same character and a comparison map for the terminal-first two-block shape. The last clause of `kpSegmentJacquet` realizes the Jacquet module of the full head as a tensor of the indicated terminal and initial heads. The second clause of `KPHeadMaximalJacquetLiftStatement` now identifies the base of $Δ'$ with the initial linear base and its length with the sum of the two linear lengths. `IsKPCharacterLift.of_head_data` transfers the lift to the prescribed linear head with these data.
