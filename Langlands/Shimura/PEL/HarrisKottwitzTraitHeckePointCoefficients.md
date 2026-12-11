# The Harris Hecke coefficient map on point sections

`PointCountLevelCoefficients.pointLiftEvaluation` evaluates the sections of a stage of the Harris coefficient diagram at a point of the trait model. The point source is the spectrum of a strictly henselian local ring. A lift to the representing coefficient cover specifies the frame, and the constant terminal-section isomorphism identifies the evaluated sections with the coefficient module of that stage.

`PointCountHeckeCoefficients.pointSections_transport` uses a lift of the point to the common Hecke refinement at a single stage. The two refinement maps to the coefficient cover give the frames at the two leg points. The resulting formula identifies the coefficient correspondence between those sections with `reducedTransport`, the reduction of the scaled lattice map in the coefficient module coordinates.

The proof first applies `inverseImageAssociatedFrameEvaluation_ofLift_etale` to identify the evaluation on each étale chart with the evaluation in `PointCountHeckeCoefficients.transport_evaluation`. Hence the given equation on charts is an equation of sheaf maps on the refinement. The point formula follows from `correspondencePointSectionsMap_refinedEvaluation_app` and naturality of the constant terminal-section isomorphism.
