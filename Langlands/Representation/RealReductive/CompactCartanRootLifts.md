# Root vectors lifting the compact quotient basis

`CompactRootLifts` retains the compact root vectors used to form a basis modulo the complex Cartan. This supplies representatives for evaluating cochains and records both the root equation in the full algebra and the quotient weight equation.

For a compact Cartan and a positive system take the sorted compact eigenbasis and keep its nonzero weights. The quotient basis theorem identifies the images as a basis. The one-dimensional root lines give injectivity of the weights, and the compact basis construction includes every positive compact root. Every chosen lift is nonzero since its quotient vector is nonzero.

`positive_slots` indexes the positive slots by a finite interval of size equal to the number of positive compact roots. Each weight is either positive or the negative of a positive compact root. Counting this union gives `card_le`, the required upper bound on the number of slots.
