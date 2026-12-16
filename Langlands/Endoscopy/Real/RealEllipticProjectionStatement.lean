import Langlands.Endoscopy.Real.RealEllipticBlockWeilStatement
import Langlands.Endoscopy.Real.RealEllipticCrossStatement

/-! # The preimage of the elliptic torus and the connected parameter -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil EllipticInvolution EllipticComponent
  EllipticBlockWeil EllipticPlanes EllipticCross Langlands.QuadraticForm

namespace EllipticProjection

variable {m : ℕ} {r : PairSigns m} {χ : RealWeil →* ℤˣ}
  {η : EllipticBlockWeil.Lift r χ} {f : EllipticLift m χ}

/-- Transport the standard action to the hyperbolic pairs. -/
def act (χ : RealWeil →* ℤˣ) (z : dual m ⋊[EvenOrthogonal.twist m χ] RealWeil) (x : Pairs m) :=
  torusPairs m ((standard m χ z).val ((torusPairs m).symm x))

theorem ext {z v : dual m ⋊[EvenOrthogonal.twist m χ] RealWeil} (hr : z.right = v.right)
    (he : act χ z = act χ v) : z = v := by
  have h : standard m χ z = standard m χ v := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply (torusPairs m).injective
    simpa only [act, LinearEquiv.symm_apply_apply] using congrFun he (torusPairs m x)
  refine SemidirectProduct.ext (Subtype.ext ?_) hr
  change z.left.val * component m 1 (χ z.right) = v.left.val * component m 1 (χ v.right) at h
  rw [hr] at h
  exact mul_right_cancel h

theorem act_block (hη : IsBlockMap η) (g : Factors r) :
    act χ (η (g, 1)) = combine r (g.1.val, g.2.val) := by
  funext x
  apply (decompose r).injective
  rw [combine, LinearEquiv.apply_symm_apply]
  simpa only [act, coords, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_one,
    one_smul] using hη.2.2 (g,1) ((torusPairs m).symm x)

private theorem proper_range (I : Type) [Fintype I] (s : ℤˣ) :
    Set.range (fun g : Proper I s => fun x => g.val x) =
      properActions (quadratic I ((s : ℤ) : ℂ)) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    have h : LinearEquiv.det g.val = 1 := g.property.2
    refine ⟨⟨⟨g.val,(preserves_iff _ _).mp g.property.1⟩, ?_⟩,rfl⟩
    exact (LinearEquiv.coe_det g.val).symm.trans (congrArg Units.val h)
  · rintro ⟨⟨g,h⟩,rfl⟩
    refine ⟨⟨g.toLinearEquiv,(preserves_iff _ _).mpr g.map_app, ?_⟩,rfl⟩
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact h

/-- Over the identity the two odd groups give exactly the neutral centralizer. -/
theorem image (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (hη : IsBlockMap η) :
    Set.range (fun g : Factors r => act χ (η (g,1))) = neutral r := by
  have hp : properActions (plusQ r) = Set.range (fun g : Proper (Pos r) (r none) =>
      fun x => g.val x) := (proper_range _ _).symm
  have hn : properActions (minusQ r) = Set.range (fun g : Proper (NegIdx r) (-r none) =>
      fun x => g.val x) := by
    rw [proper_range, Units.val_neg, Int.cast_neg]
    rfl
  rw [component_eq hi hc, hp, hn]
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_, ⟨⟨g.1,rfl⟩,⟨g.2,rfl⟩⟩, (act_block hη g).symm⟩
  · rintro ⟨⟨u,v⟩,⟨⟨g,rfl⟩,⟨b,rfl⟩⟩,rfl⟩
    exact ⟨(g,b),act_block hη _⟩

/-- The last multiplier is trivial on the dual of the ordinary torus. -/
def torus (m : ℕ) : Subgroup (EllipticLGroup m) where
  carrier := {x | x.left none = 1}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.left none = 1 at hx
    change y.left none = 1 at hy
    change (x.left * ellipticAction m x.right y.left) none = 1
    rw [ellipticAction_apply]
    cases x.right.parity <;> simp [hx, hy]
  inv_mem' {x} hx := by
    change x.left none = 1 at hx
    change (ellipticAction m x.right⁻¹ x.left⁻¹) none = 1
    rw [ellipticAction_apply]
    cases (x.right⁻¹).parity <;> simp [hx]

def torusSection (b : Half m → ℕ) (hb : b none = 0) : RealWeil →* torus m :=
  (ellipticSection b).codRestrict _ fun w => by
    change (w.complexPart / star w.complexPart) ^ (b none) = 1
    rw [hb, pow_zero]

/-- Adjust the torus parameter by the difference of the two half sums. -/
def translate (r : PairSigns m) : torus m →* torus m where
  toFun x := ⟨⟨x.val.left * (ellipticSection (shift r) x.val.right).left, x.val.right⟩, by
    change x.val.left none * (ellipticSection (shift r) x.val.right).left none = 1
    rw [show x.val.left none = 1 from x.property, one_mul]
    exact (torusSection (shift r) rfl x.val.right).property⟩
  map_one' := by
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    change 1 * (ellipticSection (shift r) 1).left = 1
    rw [map_one, one_mul]; rfl
  map_mul' x y := by
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    let a := ellipticSection (shift r)
    let u := x.val
    let v := y.val
    change (u * v).left * (a (u.right * v.right)).left =
      u.left * (a u.right).left * ellipticAction m u.right (v.left * (a v.right).left)
    rw [map_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_left, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem translate_section (r : PairSigns m) {b : Half m → ℕ} (hb : b none = 0) (w : RealWeil) :
    translate r (torusSection b hb w) = torusSection (b + shift r) (by simp [hb,shift,stableWeight]) w := by
  apply Subtype.ext
  refine SemidirectProduct.ext ?_ rfl
  funext i
  exact (pow_add (w.complexPart / star w.complexPart) (b i) (shift r i)).symm

theorem image_over_one (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (hη : IsBlockMap η)
    (z : dual m ⋊[EvenOrthogonal.twist m χ] RealWeil) (hz : z.right = 1) :
    z ∈ η.range ↔ act χ z ∈ neutral r := by
  rw [← image hi hc hη]
  constructor
  · rintro ⟨⟨g,w⟩,rfl⟩
    have e : w = 1 := (hη.2.1 (g,w)).symm.trans hz
    subst w
    exact ⟨g,rfl⟩
  · rintro ⟨g,hg⟩
    exact ⟨(g,1), ext ((hη.2.1 _).trans hz.symm) hg⟩

theorem act_inl (hf : IsEllipticLift f) (t : EllipticDual m) :
    act χ (f (SemidirectProduct.inl t)) = fun x => scale t x := by
  funext x i
  rw [act, hf.2, LinearEquiv.apply_symm_apply]
  change pairScale (t i) (twoDimensionalAction (planeCharacter (torusRho m i)) 1 (x i)) = _
  rw [plane_formula]
  have h : (1 : RealWeil).complexPart = 1 := rfl
  simp [h, show (1 : RealWeil).parity = false from rfl, scale, pairScale]

theorem inr_mem (hf : IsEllipticLift f) (hη : IsBlockMap η) (w : RealWeil) :
    f (SemidirectProduct.inr w) ∈ η.range := by
  let φ : OrthogonalSection m χ := ⟨f.comp SemidirectProduct.inr,
    MonoidHom.ext fun v => hf.1 (SemidirectProduct.inr v)⟩
  let k := fun i : Fin m => m - i.val
  have h : IsWeightBasis φ.toFull k (torusPairs m) := by
    intro v x i
    change torusPairs m ((standard m χ (f (SemidirectProduct.inr v))).val x) i = _
    rw [hf.2]
    change pairScale 1 _ = _
    simp only [pairScale, inv_one, Units.val_one, one_mul, Prod.mk.eta]
    rfl
  exact ⟨sourceParameter r k w, DFunLike.congr_fun (hη.factor h) w⟩

/-- In the full elliptic L-group the pullback of the block image has exactly
one equation, including over the odd Weil coset. -/
theorem preimage (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (ht : RealEllipticComponentStatement)
    (hf : IsEllipticLift f) (hη : IsBlockMap η) :
    η.range.comap f = torus m := by
  ext x
  have hw := inr_mem hf hη x.right
  have he : f x = f (SemidirectProduct.inl x.left) * f (SemidirectProduct.inr x.right) := by
    rw [← map_mul]
    congr 1
    exact SemidirectProduct.ext (by simp) (by simp)
  change f x ∈ η.range ↔ x.left none = 1
  rw [he, Subgroup.mul_mem_cancel_right _ hw, image_over_one hi hc hη _ (hf.1 _),
    act_inl hf, scale_mem_iff hi hc ht]

/-- A lift to the two odd groups using their own half sums. -/
abbrev ConnectedLift (r : PairSigns m) := torus m →* Factors r × RealWeil

def IsConnectedLift (ι : ConnectedLift r) : Prop :=
  Function.Injective ι ∧ (∀ x, (ι x).2 = x.val.right) ∧
  (∀ x u, (ι x).1.1.val u = diagonalAction (fun i : Pos r => x.val.left (some i.val))
    ((parameter (fun i : Pos r => rho r (some i.val)) (r none) x.val.right).val u)) ∧
  (∀ x v, (ι x).1.2.val v = diagonalAction (fun i : NegIdx r => x.val.left (some i.val))
    ((parameter (fun i : NegIdx r => rho r (some i.val)) (-r none) x.val.right).val v))

end EllipticProjection

open EllipticProjection

/-- The connected torus lift with half sums computed in each sign block. -/
def RealEllipticProjectionStatement : Prop :=
  ∀ (m : ℕ) (r : PairSigns m), ∃ ι : ConnectedLift r, IsConnectedLift ι

namespace EllipticProjection

variable {m : ℕ} {r : PairSigns m} {χ : RealWeil →* ℤˣ}
  {η : EllipticBlockWeil.Lift r χ} {f : EllipticLift m χ} {ι : ConnectedLift r}

theorem translate_bijective (r : PairSigns m) : Function.Bijective (translate r) := by
  constructor
  · intro x y h
    have hv := congrArg (fun z : torus m => z.val.right) h
    change x.val.right = y.val.right at hv
    have hu : x.val.left * (ellipticSection (shift r) x.val.right).left =
        y.val.left * (ellipticSection (shift r) y.val.right).left :=
      congrArg (fun z : torus m => z.val.left) h
    rw [hv] at hu
    exact Subtype.ext (SemidirectProduct.ext (mul_right_cancel hu) hv)
  · intro y
    let t := ellipticSection (shift r) y.val.right
    have ht : t.left none = 1 := (torusSection (shift r) rfl y.val.right).property
    refine ⟨⟨⟨y.val.left / t.left, y.val.right⟩, ?_⟩, Subtype.ext (SemidirectProduct.ext ?_ rfl)⟩
    · change (y.val.left / t.left) none = 1
      rw [Pi.div_apply, ht, div_one]
      exact y.property
    · exact div_mul_cancel _ _

private theorem diag_cancel {I : Type} [Fintype I] (a : I → ℂˣ) (k : I → ℕ) (s : ℤˣ)
    (w : RealWeil) (x : OddSpace I) :
    letter (orientation I s) w • diagonalAction a ((parameter k s w).val x) =
      diagonalAction a (block k s w x) := by
  rw [← parameter_cancel]
  refine Prod.ext ?_ rfl
  funext i
  simp [diagonalAction, pairScale, mul_left_comm]

private theorem ordinary_pair (r : PairSigns m) (i : Fin m) (t : ℂˣ) (w : RealWeil)
    (x : ℂ × ℂ) :
    pairScale (t * planeCharacter (shift r (some i)) w.complexPart)
      (twoDimensionalAction (planeCharacter (rho r (some i))) w x) =
    pairScale t (twoDimensionalAction (planeCharacter (torusRho m (some i))) w x) := by
  have he : planeCharacter (torusRho m (some i)) w.complexPart =
      planeCharacter (shift r (some i)) w.complexPart * planeCharacter (rho r (some i)) w.complexPart := by
    rw [← rho_add_shift r, Pi.add_apply, add_comm]
    exact pow_add _ _ _
  rw [plane_formula, plane_formula, he]
  simp [pairScale, mul_left_comm, mul_assoc, mul_comm]

private theorem axis_pair (s : ℤˣ) (w : RealWeil) (x : ℂ × ℂ) :
    let y := pairScale 1 (twoDimensionalAction (planeCharacter 0) w x)
    (y.1 + ((s : ℤ) : ℂ) * y.2) / 2 = letter s w * ((x.1 + ((s : ℤ) : ℂ) * x.2) / 2) := by
  have hz : planeCharacter 0 w.complexPart = 1 := pow_zero _
  rw [plane_formula, hz]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    cases hw : w.parity <;> simp [letter_apply, hw, pairScale] <;> ring

/-- The torus maps commute after adding the difference of half sums. -/
theorem diagram (hf : IsEllipticLift f) (hη : IsBlockMap η) (hι : IsConnectedLift ι)
    (x : torus m) : η (ι (translate r x)) = f x.val := by
  refine ext ?_ ?_
  · rw [hη.2.1, hι.2.1, hf.1]; rfl
  funext y
  apply (decompose r).injective
  have he := hη.2.2 (ι (translate r x)) ((torusPairs m).symm y)
  simp only [coords, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hι.2.1,
    hι.2.2.1, hι.2.2.2, diag_cancel] at he
  rw [act, he]
  have h (i : Half m) : act χ (f x.val) y i = pairScale (x.val.left i)
      (twoDimensionalAction (planeCharacter (torusRho m i)) x.val.right (y i)) := by
    rw [act, hf.2, LinearEquiv.apply_symm_apply]
  refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) (Prod.ext (funext fun i => ?_) ?_)
  · exact (ordinary_pair r i.val _ _ _).trans (h (some i.val)).symm
  · let c : ℂ := (↑(r none) : ℤ)
    let q := act χ (f x.val) y none
    change letter (r none) x.val.right * (((y none).1 + c * (y none).2) / 2) =
      (q.1 + c * q.2) / 2
    dsimp only [q]
    rw [h none, show x.val.left none = 1 from x.property]
    exact (axis_pair (r none) x.val.right (y none)).symm
  · exact (ordinary_pair r i.val _ _ _).trans (h (some i.val)).symm
  · let c : ℂ := (↑(r none) : ℤ)
    let q := act χ (f x.val) y none
    change letter (-r none) x.val.right * (((y none).1 - c * (y none).2) / 2) =
      (q.1 - c * q.2) / 2
    dsimp only [q]
    rw [h none, show x.val.left none = 1 from x.property]
    simpa only [c,torusRho,stableWeight,Units.val_neg,Int.cast_neg,neg_mul,← sub_eq_add_neg]
      using (axis_pair (-r none) x.val.right (y none)).symm

/-- On the endoscopic side the full preimage of the elliptic torus lift is the
image of the connected torus lift. -/
theorem connected_preimage (hi : RealEllipticInvolutionStatement)
    (hc : ComplexOrthogonalConnectedStatement.{0}) (ht : RealEllipticComponentStatement)
    (hf : IsEllipticLift f) (hη : IsBlockMap η) (hι : IsConnectedLift ι) :
    f.range.comap η = ι.range := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    have hm : x ∈ torus m := by
      rw [← preimage hi hc ht hf hη]
      exact ⟨z,hx.symm⟩
    exact ⟨translate r ⟨x,hm⟩, hη.1 ((diagram hf hη hι _).trans hx)⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (translate_bijective r).2 y
    exact ⟨x.val, (diagram hf hη hι x).symm⟩

/-- The section on the preimage has projections with weights `b` and `b + shift r`. -/
theorem projected (hf : IsEllipticLift f) (hη : IsBlockMap η) (hι : IsConnectedLift ι)
    {b : Half m → ℕ} (hb : b none = 0) (w : RealWeil) :
    η (ι (torusSection (b + shift r) (by simp [shift,hb,stableWeight]) w)) =
      f (ellipticSection b w) := by
  rw [← translate_section r hb]
  exact diagram hf hη hι _

/-- In the regular chamber the connected torus section recovers the normalized
odd parameters with the ordered weights before either half sum was removed. -/
theorem connected_parameter (hf : IsEllipticLift f) (hη : IsBlockMap η) (hι : IsConnectedLift ι)
    {k : Fin m → ℕ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    ι.comp (torusSection (stableWeight k - rho r) rfl) = sourceParameter r k := by
  apply MonoidHom.ext
  intro w
  apply hη.1
  have he := projected hf hη hι (b := stableWeight k - torusRho m) rfl w
  refine Eq.trans ?_ (he.trans (DFunLike.congr_fun (hη.factor (hf.weights ha hp)) w).symm)
  exact congrArg (fun x => η (ι x)) (Subtype.ext
    (congrArg (fun b => ellipticSection b w) (restored ha hp r).symm))

open EllipticCohomology EllipticCompound
open EllipticWeil (normalClass)

variable {Y : Type*} [CommGroup Y] [TopologicalSpace Y] (π : Y →ₜ* (Fin m → Circle))

/-- On the quotient a common integral weight on the two sides cancels. -/
theorem remove_common (s : PairSigns m) (n l : Multiplicative (Fin m → ℤ)) :
    project π (normalClass m (s,n)⁻¹, pull π (n*l)) =
      project π (normalClass m (s,1)⁻¹, pull π l) := by
  have hu : project π (anti π n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨n,rfl⟩
  rw [← mul_one (project π (_, _)), ← hu, ← map_mul]
  apply congrArg (project π)
  refine Prod.ext ?_ ?_
  · change normalClass m (s,n)⁻¹ * normalClass m (1,n) = normalClass m (s,1)⁻¹
    rw [← map_mul]
    apply congrArg (normalClass m)
    simp
  · change pull π (n*l) * (pull π n)⁻¹ = pull π l
    rw [map_mul]
    ext y : 1
    change pull π n y * pull π l y * (pull π n y)⁻¹ = pull π l y
    rw [mul_comm (pull π n y), mul_inv_cancel_right]

/-- For the two weights in `projected`, the compound class only depends on the
sign element and the difference of the half sums. -/
theorem compound (r : PairSigns m) (b : Half m → ℕ) :
    EllipticCompound.parameter π r b (pull π (frequency r (b + shift r)).2) =
      project π (normalClass m (r,1)⁻¹, pull π (frequency r (shift r)).2) := by
  have h : (frequency r (b + shift r)).2 = (frequency r b).2 * (frequency r (shift r)).2 := by
    apply Multiplicative.toAdd.injective
    funext i
    exact Nat.cast_add _ _
  rw [h]
  exact remove_common π r _ _

end EllipticProjection

end Langlands.Endoscopy.Real
