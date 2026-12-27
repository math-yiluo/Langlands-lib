# Comparing vertex charts with varying stabilizer mass

The measure conventions in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.4 and 5.3, compare corresponding tori. For the comparison of two Lie rows it suffices to know that the two stabilizer measures assign the same positive mass to their respective largest compact subgroups at each matched pair.

`LieSumData.Measures.divideClasses` applies `Measures.divide` separately at every rational class. Dividing the stabilizer measure by \(v(c)>0\) multiplies its compatible quotient measure by \(v(c)\). The equality `term_divideClasses` proves that this also multiplies the normalized integral at \(c\) by \(v(c)\), by the scaling rule for integration.

`VertexChart.matchedCoordinates` takes a class bijection and a vertex chart at one matched pair. Assuming that division by the indicated masses makes both rows standard, it transports the mass function along the inverse bijection and applies `VertexChart.coordinates` to those standardized rows. The quotient map thus preserves the two measures multiplied by the same number. Multiplication by its reciprocal recovers preservation for the supplied quotient measures. The geometric coordinates, volume and vertex identities stay unchanged. This argument allows different classes to have different compact masses.
