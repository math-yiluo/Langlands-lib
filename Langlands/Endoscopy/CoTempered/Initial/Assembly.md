# Conditional packet application

Given the Jacquet table and its previous step, `initialAssemblyCheck` derives the scalar equation in the almost supercuspidal case. It chooses bases, applies the Arthur shape formula, and uses the standard parameter formula at these bases. These two shapes and the singleton calculation supply the factor data. In the good-type case `checkSameTable` extracts the character comparison on the same table. The opposite-type case requires no such comparison.

The standard shape on the inducing row, the table hypotheses, the conditional good-type data and the indicated parameter results remain inputs. `Initial.Bases` uses `StarShapeStatement` for the packet induction.
