import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointLift
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointSemisimple
import Langlands.Endoscopy.GenericIntertwining.MatrixWeightPairsProof

/-! # Transport of dual Levi cocycles by relative Tits lifts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint

open ClassicalTits ClassicalWeight ClassicalMatrix MatrixWeight OppositeRoot SelfDualBlocks
open scoped _root_.Matrix Classical

variable {k : Kind} {n : ℕ} {L M : Levi k n} {a : Signed n}
  {t : Twist} {G : Type} [Group G] [TopologicalSpace G] {η : G →ₜ* ℂˣ}

/-- Transport of functions on the split lattice by precomposition with the inverse. -/
def moveWeight (a : Signed n) : Weight n ≃+ Weight n where
  toFun β y := β (a.inverse.act y)
  invFun β y := β (a.act y)
  left_inv β := funext fun y => congrArg β (a.inverse_act_act y)
  right_inv β := funext fun y => congrArg β (a.act_inverse_act y)
  map_add' _ _ := rfl

theorem moveWeight_transport (ha : L.Relative M a) :
    Transport L M a (moveWeight a).toAddMonoidHom := by
  have h := center_iff ha (Coroot.act_injective a) a.dotProduct_act
  refine ⟨h, fun β y => congrArg β (a.inverse_act_act y), fun α => ?_⟩
  funext z
  obtain ⟨y, rfl⟩ := Function.RightInverse.surjective a.act_inverse_act z
  change (if a.act y ∈ M.splitCenter then dotProduct (a.act α) (a.act y) else 0) =
    restrict L α (a.inverse.act (a.act y))
  rw [a.inverse_act_act, h, a.dotProduct_act]
  rfl

theorem moveWeight_eq {u : Weight n →+ Weight n} (h : Transport L M a u) (β : Weight n) :
    moveWeight a β = u β := by
  funext y
  change β (a.inverse.act y) = u β y
  rw [← h.eval β (a.inverse.act y), a.act_inverse_act]

theorem moveWeight_coord (ha : L.Relative M a) (i : Fin (size k n)) :
    restrict M (weight k n (dualPerm k a i)) = moveWeight a (restrict L (weight k n i)) := by
  rw [weight_dualPerm ha.1]
  exact (moveWeight_transport ha).comm _

/-- Conjugation on all matrices by the dual representative. -/
def moveMatrix (k : Kind) (a : Signed n) : Mat (size k n) ≃ₗ[ℂ] Mat (size k n) where
  toFun X := (dualLift k a).val * X * (dualLift k a)⁻¹.val
  invFun X := (dualLift k a)⁻¹.val * X * (dualLift k a).val
  left_inv X := by
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  right_inv X := by
    simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem moveMatrix_mul_lift (k : Kind) (a : Signed n) (X : Mat (size k n)) :
    moveMatrix k a X * (dualLift k a).val = (dualLift k a).val * X := by
  change (dualLift k a).val * X * (dualLift k a)⁻¹.val * _ = _
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem moveMatrix_mul (k : Kind) (a : Signed n) (X Y : Mat (size k n)) :
    moveMatrix k a (X * Y) = moveMatrix k a X * moveMatrix k a Y := by
  change _ = moveMatrix k a X * ((dualLift k a).val * Y * (dualLift k a)⁻¹.val)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, moveMatrix_mul_lift, Matrix.mul_assoc _ X Y]
  rfl

theorem moveMatrix_zero_iff (k : Kind) (a : Signed n) (X : Mat (size k n))
    (i j : Fin (size k n)) :
    moveMatrix k a X (dualPerm k a i) (dualPerm k a j) = 0 ↔ X i j = 0 :=
  ClassicalForm.monomial_zero (dualPerm k a) (BC.Transporter.scalar ℂ k.dual a)
    (moveMatrix_mul_lift k a X) i j

theorem moveMatrix_supported (ha : L.Relative M a) (β : Weight n) (X : Mat (size k n)) :
    Supported (fun i => restrict M (weight k n i)) (moveWeight a β) (moveMatrix k a X) ↔
      Supported (fun i => restrict L (weight k n i)) β X := by
  constructor
  · intro h i j hij
    have e := h _ _ (mt (moveMatrix_zero_iff k a X i j).mp hij)
    dsimp only at e
    rw [moveWeight_coord ha, moveWeight_coord ha, ← map_sub] at e
    exact (moveWeight a).injective e
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (dualPerm k a).surjective i
    obtain ⟨j, rfl⟩ := (dualPerm k a).surjective j
    dsimp only
    rw [moveWeight_coord ha, moveWeight_coord ha, ← map_sub]
    exact congrArg (moveWeight a) (h _ _ (mt (moveMatrix_zero_iff k a X i j).mpr hij))

theorem moveMatrix_blocks (ha : L.Relative M a) {X : Mat (size k n)}
    (h : Blocks (fun i => restrict L (weight k n i)) false X) :
    Blocks (fun i => restrict M (weight k n i)) false (moveMatrix k a X) := by
  intro i j hij
  obtain ⟨i, rfl⟩ := (dualPerm k a).surjective i
  obtain ⟨j, rfl⟩ := (dualPerm k a).surjective j
  have e : restrict L (weight k n i) = restrict L (weight k n j) :=
    h _ _ (mt (moveMatrix_zero_iff k a X i j).mpr hij)
  simp only [moveWeight_coord ha, e, Bool.false_eq_true, ↓reduceIte]

private theorem cancel_lift (k : Kind) (a : Signed n) {X Y : Mat (size k n)}
    (h : (dualLift k a).valᵀ * X * (dualLift k a).val =
         (dualLift k a).valᵀ * Y * (dualLift k a).val) : X = Y := by
  let U := dualLift k a
  have e (Z : Mat (size k n)) :
      (U⁻¹).valᵀ * (U.valᵀ * Z * U.val) * (U⁻¹).val = Z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Units.mul_inv,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  exact (e X).symm.trans ((congrArg (fun W => (U⁻¹).valᵀ * W * (U⁻¹).val) h).trans (e Y))

theorem moveMatrix_lie_iff (k : Kind) (a : Signed n) (X : Mat (size k n)) :
    moveMatrix k a X ∈ lie k n ↔ X ∈ lie k n := by
  let U := dualLift k a
  let Y := moveMatrix k a X
  have e (hk : k ≠ .linear) : U.valᵀ * (Yᵀ * gram k n + gram k n * Y) * U.val =
      Xᵀ * gram k n + gram k n * X := by
    have hy : Y * U.val = U.val * X := moveMatrix_mul_lift k a X
    have hi : U.valᵀ * gram k n * U.val = gram k n := dualLift_isometry k a hk
    calc _ = (Y * U.val)ᵀ * gram k n * U.val + U.valᵀ * gram k n * (Y * U.val) := by
               simp only [Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
         _ = Xᵀ * (U.valᵀ * gram k n * U.val) + (U.valᵀ * gram k n * U.val) * X := by
               rw [hy]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
         _ = _ := by rw [hi]
  constructor
  · intro h hk
    have he : Yᵀ * gram k n + gram k n * Y = 0 := h hk
    rw [← e hk, he, Matrix.mul_zero, Matrix.zero_mul]
  · intro h hk
    apply cancel_lift k a
    rw [e hk, h hk, Matrix.mul_zero, Matrix.zero_mul]

theorem dualLift_conj_mem (a : Signed n) {x : GL (Fin (size k n)) ℂ} (hx : x ∈ group k n) :
    dualLift k a * x * (dualLift k a)⁻¹ ∈ group k n := by
  intro hk
  obtain ⟨hi, hd⟩ := hx hk
  let U := dualLift k a
  let y := U * x * U⁻¹
  have hy : y.val * U.val = U.val * x.val := moveMatrix_mul_lift k a x.val
  have hu : U.valᵀ * gram k n * U.val = gram k n := dualLift_isometry k a hk
  refine ⟨cancel_lift k a ?_, ?_⟩
  · change U.valᵀ * (y.valᵀ * gram k n * y.val) * U.val = _
    calc _ = (y.val * U.val)ᵀ * gram k n * (y.val * U.val) := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
         _ = x.valᵀ * (U.valᵀ * gram k n * U.val) * x.val := by
                rw [hy]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
         _ = _ := by rw [hu, hi]
  · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hd, mul_one,
      ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]

variable (hL : t.Fits L) (hM : t.Fits M) (ha : L.Relative M a)

/-- Transport of a Levi cocycle by the pinned relative representative. -/
def Parameter.transport (φ : Parameter L t η) (hL : t.Fits L) (hM : t.Fits M)
    (ha : L.Relative M a) : Parameter M t η where
  toFun g := dualLift k a * φ.toFun g * (dualLift k a)⁻¹
  continuous := (continuous_const.mul φ.continuous).mul continuous_const
  dual g := dualLift_conj_mem a (φ.dual g)
  levi g := moveMatrix_blocks ha (φ.levi g)
  cocycle g h := by
    change moveMatrix k a (φ.toFun (g * h)).val = moveMatrix k a (φ.toFun g).val *
      (if η g = 1 then moveMatrix k a (φ.toFun h).val else
        (twistUnit t (dualLift k a * φ.toFun h * (dualLift k a)⁻¹)).val)
    rw [φ.cocycle, moveMatrix_mul, map_mul, map_mul, map_inv, dualLift_fixed hL hM ha]
    split_ifs <;> rfl

theorem Parameter.transport_apply (φ : Parameter L t η) :
    (φ.transport hL hM ha).toFun = fun g => dualLift k a * φ.toFun g * (dualLift k a)⁻¹ := rfl

omit [Group G] [TopologicalSpace G] in
private theorem bounded_mul {f : G → GL (Fin (size k n)) ℂ}
    (h : IsCompact (closure (Set.range f))) (U : GL (Fin (size k n)) ℂ) :
    IsCompact (closure (Set.range fun g => U * f g * U⁻¹)) := by
  have hc : IsCompact ((fun x => U * x * U⁻¹) '' closure (Set.range f)) :=
    h.image ((continuous_const.mul continuous_id).mul continuous_const)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨g, rfl⟩
  exact ⟨f g, subset_closure (Set.mem_range_self g), rfl⟩

theorem Parameter.transport_bounded (φ : Parameter L t η) :
    (φ.transport hL hM ha).Bounded ↔ φ.Bounded := by
  constructor
  · intro h
    have e := bounded_mul (k := k) (n := n)
      (f := (φ.transport hL hM ha).toFun) h (dualLift k a)⁻¹
    simp only [transport_apply, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul] at e
    simpa only [Parameter.Bounded, mul_assoc, inv_mul_cancel, mul_one] using e
  · exact fun h => bounded_mul (k := k) (n := n) (f := φ.toFun) h (dualLift k a)

theorem moveMatrix_twistDiagonal (ha : L.Relative M a) (χ : Weight n → G →ₜ* ℂˣ) (g : G) :
    moveMatrix k a (twistDiagonal L χ g) =
      twistDiagonal M (χ ∘ (moveWeight a).symm) g := by
  have h : (dualLift k a).val * twistDiagonal L χ g =
      twistDiagonal M (χ ∘ (moveWeight a).symm) g * (dualLift k a).val := by
    ext i j
    rw [twistDiagonal, twistDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
      dualLift, monomial_apply]
    by_cases e : i = dualPerm k a j
    · subst i
      simp only [moveWeight_coord ha, Function.comp_apply, AddEquiv.symm_apply_apply, mul_comm]
    · simp [e]
  change (dualLift k a).val * twistDiagonal L χ g * (dualLift k a)⁻¹.val = _
  rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem Parameter.transport_twist (φ ψ : Parameter L t η) (χ : Weight n → G →ₜ* ℂˣ)
    (he : ∀ g, (φ.toFun g).val = twistDiagonal L χ g * (ψ.toFun g).val) (g : G) :
    ((φ.transport hL hM ha).toFun g).val =
      twistDiagonal M (χ ∘ (moveWeight a).symm) g * ((ψ.transport hL hM ha).toFun g).val := by
  change moveMatrix k a (φ.toFun g).val = _ * moveMatrix k a (ψ.toFun g).val
  rw [he, moveMatrix_mul, moveMatrix_twistDiagonal ha]

include hL hM ha in
theorem moveMatrix_diagram (X : Mat (size k n)) :
    twistLie t (moveMatrix k a X) = moveMatrix k a (twistLie t X) := by
  change twistLie t ((dualLift k a).val * X * (dualLift k a)⁻¹.val) = _
  rw [twistLie_conj]
  have hi := dualLift_fixed hL hM ha
  change (twistUnit t (dualLift k a)).val * twistLie t X *
    (twistUnit t (dualLift k a))⁻¹.val = _
  rw [hi]
  rfl

theorem Parameter.transport_adjoint (φ : Parameter L t η) (g : G) (X : Mat (size k n)) :
    adjoint (φ.transport hL hM ha) g (moveMatrix k a X) =
      moveMatrix k a (adjoint φ g X) := by
  have hi : ((φ.transport hL hM ha).toFun g)⁻¹.val =
      moveMatrix k a (φ.toFun g)⁻¹.val := by
    rw [transport_apply, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    rfl
  rw [adjoint, adjoint, hi, moveMatrix_diagram hL hM ha, moveMatrix_mul, moveMatrix_mul]
  split_ifs <;> rfl

private theorem map_eq_of_iff {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) (S T : Submodule ℂ V) (h : ∀ x, e x ∈ T ↔ x ∈ S) :
    S.map e.toLinearMap = T := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map, h]
  constructor
  · rintro ⟨z, hz, he⟩
    exact e.injective he ▸ hz
  · exact fun hx => ⟨x, hx, rfl⟩

/-- Conjugation by the dual lift on the dual Lie algebra. -/
def moveLie (k : Kind) (a : Signed n) : lie k n ≃ₗ[ℂ] lie k n :=
  (moveMatrix k a).ofSubmodules _ _ (map_eq_of_iff _ _ _ (moveMatrix_lie_iff k a))

variable (hη : η ^ 2 = 1)

/-- The adjoint constituent on the split central weight `β`, with zero monodromy. -/
abbrev constituent (hη : η ^ 2 = 1) (hL : t.Fits L) (φ : Parameter L t η) (β : Weight n) :=
  subpair (fibre (A := adjointPair hη hL φ) L (adjointRead hη hL φ) (weight k n) β)
    ((adjointPair_adjoint hη hL φ).stable β)

theorem constituent_continuous (φ : Parameter L t η) (β : Weight n) :
    (constituent hη hL φ β).toFiniteRepresentation.IsContinuous :=
  FiniteRepresentation.isContinuous_subrepresentation (adjointLift hη hL φ).property
    (stableRep _ ((adjointPair_adjoint hη hL φ).stable β))

/-- The semisimplicity on the complex Weil subgroup used for presentations. -/
theorem constituent_semisimple (φ ψ : Parameter L t η) (hψ : ψ.Bounded)
    (χ : Weight n → G →ₜ* ℂˣ)
    (he : ∀ g, (φ.toFun g).val = twistDiagonal L χ g * (ψ.toFun g).val)
    (β : Weight n) (g : G) (hg : η g = 1) :
    Module.End.IsSemisimple ((constituent hη hL φ β).representation g) := by
  have hs := adjointLift_semisimple hη hL φ ⟨ψ, hψ, χ, he⟩ g hg
  have hp : fibre (A := adjointPair hη hL φ) L (adjointRead hη hL φ) (weight k n) β ∈
      Module.End.invtSubmodule ((adjointLift hη hL φ).val.representation g) :=
    (Module.End.mem_invtSubmodule _).mpr fun _ hx => ((adjointPair_adjoint hη hL φ).stable β).1 g hx
  exact hs.restrict hp

/-- The same change of coordinates on the source and target weight spaces
will intertwine both the Weil actions and the diagram actions. -/
def moveFibre (φ : Parameter L t η) (β : Weight n) :
    constituent hη hL φ β ≃ₗ[ℂ]
    constituent hη hM (φ.transport hL hM ha) (moveWeight a β) :=
  (moveLie k a).ofSubmodules
    (fibre (A := adjointPair hη hL φ) L (adjointRead hη hL φ) (weight k n) β)
    (fibre (A := adjointPair hη hM (φ.transport hL hM ha)) M
      (adjointRead hη hM (φ.transport hL hM ha)) (weight k n) (moveWeight a β))
    (map_eq_of_iff _ _ _ fun x => moveMatrix_supported ha β x.val)

/-- Transport on the actual adjoint weight representations. -/
def moveConstituent (φ : Parameter L t η) (β : Weight n) :
    FiniteRepresentation.Equiv (constituent hη hL φ β).toFiniteRepresentation
      (constituent hη hM (φ.transport hL hM ha) (moveWeight a β)).toFiniteRepresentation where
  toLinearEquiv := moveFibre hL hM ha hη φ β
  isIntertwining' g := by
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    apply (adjointPair_adjoint hη hM (φ.transport hL hM ha)).injective
    exact (Parameter.transport_adjoint hL hM ha φ g (adjointRead hη hL φ x.val)).symm

/-- Transport as an equivalence of Weil–Deligne representations. -/
def moveConstituentPair (φ : Parameter L t η) (β : Weight n) :
    WeilDeligneRepresentation.Equiv (constituent hη hL φ β)
      (constituent hη hM (φ.transport hL hM ha) (moveWeight a β)) where
  representationEquiv := moveConstituent hL hM ha hη φ β
  comm_monodromy := by
    refine LinearMap.ext fun x => ?_
    exact (map_zero (moveFibre hL hM ha hη φ β))

/-- Transport on the pinned diagram weight representations. -/
def moveDiagram (φ : Parameter L t η) (β : Weight n) :
    FiniteRepresentation.Equiv ((adjointDiagram hη hL φ).pin β)
      ((adjointDiagram hη hM (φ.transport hL hM ha)).pin (moveWeight a β)) where
  toLinearEquiv := moveFibre hL hM ha hη φ β
  isIntertwining' g := by
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    apply (adjointPair_adjoint hη hM (φ.transport hL hM ha)).injective
    change moveMatrix k a (adjointRead hη hL φ ((adjointDiagram hη hL φ).ρ g x.val)) =
      adjointRead hη hM (φ.transport hL hM ha)
        ((adjointDiagram hη hM (φ.transport hL hM ha)).ρ g (moveFibre hL hM ha hη φ β x).val)
    rw [adjointDiagram_apply, adjointDiagram_apply]
    let X := adjointRead hη hL φ x.val
    change moveMatrix k a (if η g = 1 then X else twistLie t X) =
      (if η g = 1 then moveMatrix k a X else twistLie t (moveMatrix k a X))
    rw [moveMatrix_diagram hL hM ha]
    split_ifs <;> rfl

section Even

/-- The even orthogonal convention puts the middle exchange on the right. -/
theorem dualLift_outer (ho : outside .even a) :
    (dualLift .even a).val.det = -1 ∧
    dualLift .even a = dualLift .even (connectedPart .even a) * middleUnit := by
  constructor
  · rw [dualLift_even_det, neg_one_pow_eq_parSign, parSign, ZMod.val_natCast, ho.2, pow_one]
  · rw [← dualLift_swapLast]
    apply Units.ext
    simp only [Units.val_mul, dualLift_val (k := .even) (a := a) (fun e => by cases e),
      dualLift_val (k := .even) (a := connectedPart .even a) (fun e => by cases e),
      dualLift_val (k := .even) (a := swapLast n) (fun e => by cases e)]
    change matrix .even ℂ a =
      matrix .even ℂ (connectedPart .even a) * matrix .even ℂ (swapLast n)
    rw [Pinning.matrix_component a ℂ]
    cases n with
    | zero => simp [outside, Signed.flips] at ho
    | succ m =>
      rw [Even.matrix_swapLast]
      simp only [componentMatrix, ho, Even.outside_swapLast, ↓reduceIte]

theorem moveMatrix_swapLast (X : Mat (size .even n)) :
    moveMatrix .even (swapLast n) X = twistLie .orthogonal X := by
  rw [twistLie, submatrix_middle, ← dualLift_swapLast]
  rfl

variable {D E : Levi .even n}

/-- For a pair of Levis related by the last sign change, the transported
parameter is the original cocycle acted on by the outer involution. -/
theorem Parameter.transport_swapLast (φ : Parameter D t η) (hD : t.Fits D) (hE : t.Fits E)
    (hs : D.Relative E (swapLast n)) (g : G) :
    ((φ.transport hD hE hs).toFun g).val = twistGroup .orthogonal (φ.toFun g) :=
  moveMatrix_swapLast (φ.toFun g).val

/-- The full relative condition for an extended Levi ensures that conjugation
by the lift respects the additional outer action even for a split group. -/
theorem moveMatrix_outer (hf : D.FullRelative E a) (he : D.extended = true)
    (X : Mat (size .even n)) :
    twistLie .orthogonal (moveMatrix .even a X) =
      moveMatrix .even a (twistLie .orthogonal X) := by
  have hc := dualLift_commutes (hf.2.2 he)
  have hi := congrArg Inv.inv hc
  rw [mul_inv_rev, mul_inv_rev] at hi
  let U := dualLift .even a
  let Z : GL (Fin (size .even n)) ℂ := middleUnit
  rw [twistLie, twistLie, submatrix_middle, submatrix_middle]
  change Z.val * (U.val * X * U⁻¹.val) * Z⁻¹.val =
    U.val * (Z.val * X * Z⁻¹.val) * U⁻¹.val
  calc _ = (Z * U).val * X * (U⁻¹ * Z⁻¹).val := by
          simp only [Units.val_mul, Matrix.mul_assoc]
       _ = (U * Z).val * X * (Z⁻¹ * U⁻¹).val := by
          rw [show Z * U = U * Z from hc.symm, show U⁻¹ * Z⁻¹ = Z⁻¹ * U⁻¹ from hi.symm]
       _ = _ := by simp only [Units.val_mul, Matrix.mul_assoc]

end Even

end Langlands.Endoscopy.GenericIntertwining.ClassicalAdjoint
