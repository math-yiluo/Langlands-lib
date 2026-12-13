# Descent of units in the norm resolution

The geometric stabilizer invariant uses the algebraic closure of a completion. To descend an invariant pair over a possibly infinite Galois extension, `descendAmbient` flattens the centralizer algebra to a single field tensor product. In a basis of that field, each coefficient is fixed by all automorphisms, so the infinite Galois fixed field theorem puts it in the ground field. The same applies to the multiplier. Applying descent also to inverses gives units, since coefficient extension is injective by the same basis calculation.
