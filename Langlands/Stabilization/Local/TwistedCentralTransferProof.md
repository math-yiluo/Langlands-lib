# Matching after projection

`twistedCentralTransfer` proves `TwistedCentralTransferStatement`.
Surjectivity of the source character projection supplies a compact
lift of each character test. Transfer its upper class and take a
representative using surjectivity of the target quotient. The compatibility
hypothesis says that averaging this representative produces all the
required orbital values.

Apply `SimultaneousTransfer.transferDescent` with these matches and the
assumed determination of stable classes. This gives existence and
uniqueness of a linear transfer. For any upper transfer pair, each
selected evaluation of the transferred source average agrees with the
evaluation of the target average. `Matching.Determines.eq_of_eval_eq`
identifies their stable classes. Conversely, the class identity on upper
pairs implies the matching equations by lifting a source test as above
and applying the selected evaluations.
