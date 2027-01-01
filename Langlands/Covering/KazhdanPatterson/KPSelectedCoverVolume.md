# The integral box of the finite cover

`KPTraceCoverData.finiteIntegralBox` consists of the elements of the finite adelic cover whose projections are integral invertible matrices at every finite place. The box is measurable by continuity of each coordinate and countability of the finite places.

Take a nonempty finite set $V$ containing all nontame places and choose splitting data on $V$. Let $\eta$ be Haar measure on the finite cover and $m_v$ Haar measures on the selected local covers. Suppose that projecting $m_v$ to the linear group gives $a_v$ times `kpLinearCompletionHaar` in completion coordinates fixing the number field. Then `selectedCoverMass_volume` gives the identity of real volumes

$$\operatorname{selectedCoverMass}(\eta,m)\,\eta_{\mathbb R}(\operatorname{finiteIntegralBox})=\prod_{v\in V}a_v.$$

Here the real volume is `Measure.real`. This computation derives the normalization of the selected tensor integral from the Haar pushforward in `ProductAssembly.scale` and the open image in `kpJointOpenProduct.scale`.

* `ProductAssembly.volume` applies the Haar pushforward equation to a measurable set. `kpJointOpenProduct.volume` applies that result inside the open range, where comapping Haar by the inclusion recovers the ambient volume on subsets of the range.
* `selectedCoverMap_range` places the whole box in this image because every outside place is tame. Its preimage is the entire outside factor times the product of the inverse images of the integral subgroups. This uses `kpJointCoordinates.inside` and `traceLocalEquiv_right` for the selected coordinates.
* The outside law is a probability. Each remaining factor has volume $a_v$ by the projection hypothesis and `kpTraceCompletion.integral_volume`. The uniqueness of the completion isomorphism follows from `kpTraceCompletion.unique`. The finite product formula for measures gives the stated identity.
