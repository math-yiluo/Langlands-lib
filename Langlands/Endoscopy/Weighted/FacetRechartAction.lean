import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.GroupScheme.Torus.FiniteMatrixRowWeightCocharacter
import Langlands.Endoscopy.Weighted.FacetTransportProof
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.GroupScheme.SplitExistence.LieMatrix

/-! # Comparing normalizer actions in two geometric charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Rechart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Facet.affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

/-- A scalar with specified degree and nonzero leading coefficient. -/
def Term (P : TameGrading B) (x : K) (s : ℚ) (a : (AlgebraicClosure k)ˣ) : Prop :=
  ∃ c : P.graded.piece s, P.graded.reduce s c = a ∧ c.val.val = x

/-- The two scalars have the same degree and nonzero leading coefficient. -/
def Matches (P : TameGrading B) (Q : TameGrading B') (x : K) (y : K') : Prop :=
  ∃ (s : ℚ) (a : (AlgebraicClosure k)ˣ), Term P x s a ∧ Term Q y s a

variable {x z : SeparableClosure F} {y t : SeparableClosure L}
  {s s' : ℚ} {a b : (AlgebraicClosure k)ˣ}

theorem Term.mul (hx : Term P x s a) (hz : Term P z s' b) : Term P (x * z) (s + s') (a * b) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hz
  exact ⟨_, (LiftGrade.reduce_mul P rfl c d).trans (by rw [hc, hd, Units.val_mul]), rfl⟩

theorem Term.inv (hx : Term P x s a) : Term P x⁻¹ (-s) a⁻¹ := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hv : P.graded.val c.val = ↑s := by
    refine le_antisymm (not_lt.mp fun h => ?_) ((P.graded.mem_piece _ _).mp c.property)
    exact a.ne_zero (hc.symm.trans ((P.graded.ker_reduce _ _).mpr h))
  have hn : c.val ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hv
    exact WithTop.coe_ne_top hv.symm
  let d : P.graded.piece (-s) := ⟨c.val⁻¹, by
    rw [P.graded.mem_piece, AddValuation.map_inv, hv,
      WithTop.LinearOrderedAddCommGroup.coe_neg]⟩
  refine ⟨d, ?_, rfl⟩
  have e := LiftGrade.reduce_mul P (add_neg_cancel s) c d
  have eq : (⟨c.val * d.val, LiftGrade.mul_mem_piece P (add_neg_cancel s) c.property d.property⟩ :
      P.graded.piece 0) = ⟨1, LiftGrade.one_mem_piece P⟩ := Subtype.ext (mul_inv_cancel₀ hn)
  rw [eq, LiftGrade.reduce_one, hc] at e
  apply mul_left_cancel₀ a.ne_zero
  rw [← e, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem Matches.one : Matches P Q 1 1 :=
  ⟨0, 1, ⟨_, LiftGrade.reduce_one P, rfl⟩, ⟨_, LiftGrade.reduce_one Q, rfl⟩⟩

theorem Matches.sign (ε : ℤˣ) : Matches P Q ((ε : ℤ) : K) ((ε : ℤ) : K') := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using (Matches.one (P := P) (Q := Q))
  · refine ⟨0, -1, ⟨-⟨1, LiftGrade.one_mem_piece P⟩, ?_, ?_⟩,
      ⟨-⟨1, LiftGrade.one_mem_piece Q⟩, ?_, ?_⟩⟩ <;> simp [LiftGrade.reduce_one]

theorem Matches.of_graded {c : B.tameField} {d : B'.tameField} (hx : x ≠ 0)
    (ex : x = c.val) (ey : y = d.val) (hcd : SameGradedTerm P.graded Q.graded c d) :
    Matches P Q x y := by
  have hc : c ≠ 0 := fun e => hx (ex.trans (by rw [e]; rfl))
  obtain ⟨s, u, f, g, hf, hg, ef, eg⟩ := exists_graded_pair hc hcd 1
  exact ⟨s, u, ⟨f, hf, by simpa [ex] using ef⟩, ⟨g, hg, by simpa [ey] using eg⟩⟩

theorem Matches.mul (h : Matches P Q x y) (h' : Matches P Q z t) : Matches P Q (x * z) (y * t) := by
  obtain ⟨_, _, hx, hy⟩ := h
  obtain ⟨_, _, hz, ht⟩ := h'
  exact ⟨_, _, hx.mul hz, hy.mul ht⟩

theorem Matches.inv (h : Matches P Q x y) : Matches P Q x⁻¹ y⁻¹ := by
  obtain ⟨_, _, hx, hy⟩ := h
  exact ⟨_, _, hx.inv, hy.inv⟩

theorem Matches.zpow (h : Matches P Q x y) (n : ℤ) : Matches P Q (x ^ n) (y ^ n) := by
  have hp (m : ℕ) : Matches P Q (x ^ m) (y ^ m) := by
    induction m with
    | zero => simpa using (Matches.one (P := P) (Q := Q))
    | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa only [zpow_natCast] using hp m
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; exact (hp m).inv

/-- Conjugation on the torus and its differential, in chart coordinates. -/
structure Acts (C : Chart R P) (n : Points K C.G) (w : D.X ≃ₗ[ℤ] D.X) : Prop where
  torus (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ h', n * C.point h * n⁻¹ = C.point h' ∧ ∀ χ : D.X,
      Lie.characterValue (C.L.weight (w χ)) h' = Lie.characterValue (C.L.weight χ) h
  tangent (X : ToralPoint D K) : adjoint C.G K n (C.expand (X, 0)) = C.expand (weylPoint w X, 0)

/-- The root-line multipliers agree to leading order, with common permutation
induced by the given character action. -/
structure Paired (C : Chart R P) (E : Chart R Q) (n : Points K C.G) (m : Points K' E.G)
    (w : D.X ≃ₗ[ℤ] D.X) : Prop where
  left : Acts C n w
  right : Acts E m w
  roots (a : R) : ∃ b : R, w (D.datum.root a) = D.datum.root b ∧
    ∃ (x : K) (y : K'), Matches P Q x y ∧ adjoint C.G K n (C.root a) = x • C.root b ∧
      adjoint E.G K' m (E.root a) = y • E.root b

variable {C : Chart R P} {E : Chart R Q}
  {n n' : Points (SeparableClosure F) C.G} {m m' : Points (SeparableClosure L) E.G}
  {w v : D.X ≃ₗ[ℤ] D.X}

theorem Acts.one : Acts C 1 1 where
  torus h := ⟨h, by simp, fun _ => rfl⟩
  tangent X := by simp

theorem Acts.mul (hn : Acts C n w) (hn' : Acts C n' v) : Acts C (n * n') (w * v) where
  torus h := by
    obtain ⟨b, hb, fb⟩ := hn'.torus h
    obtain ⟨c, hc, fc⟩ := hn.torus b
    refine ⟨c, ?_, fun χ => (fc (v χ)).trans (fb χ)⟩
    rw [← hc, ← hb]; group
  tangent X := by rw [map_mul, Module.End.mul_apply, hn'.tangent, hn.tangent, weylPoint_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem value_add {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (χ ψ : characterLattice T) (s : Lie.AffinePoints T.toGrp K) :
    Lie.characterValue (χ + ψ) s = Lie.characterValue χ s * Lie.characterValue ψ s := by
  unfold Lie.characterValue
  rw [← map_mul]
  exact congrArg _ (comp_groupHom_add s χ ψ)

theorem Acts.inv (hn : Acts C n w) : Acts C n⁻¹ w⁻¹ where
  torus h := by
    let φ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj C.p.torus) →+
        Additive Kˣ :=
      { toFun := fun ψ => Additive.ofMul (Lie.characterValue (C.L.weight (w (C.L.weight.symm ψ))) h)
        map_zero' := by rw [map_zero, map_zero, map_zero, Lie.characterValue_zero]; rfl
        map_add' := fun ψ ψ' => by rw [map_add, map_add, map_add, value_add]; rfl }
    obtain ⟨a, ha⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus φ
    have va (χ : D.X) : Lie.characterValue (C.L.weight χ) a = Lie.characterValue (C.L.weight (w χ)) h := by
      rw [ha]
      change Lie.characterValue (C.L.weight (w (C.L.weight.symm (C.L.weight χ)))) h = _
      rw [LinearEquiv.symm_apply_apply]
    obtain ⟨b, hb, vb⟩ := hn.torus a
    have eq : b = h := by
      apply EquivariantCharacterValueDescent.eq_of_characterValue_eq C.p.isSplitTorus
      intro ψ
      obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
      obtain ⟨χ', rfl⟩ := w.surjective χ
      exact (vb χ').trans (va χ')
    refine ⟨a, ?_, fun χ => ?_⟩
    · rw [← eq, ← hb]; group
    · change Lie.characterValue (C.L.weight (w.symm χ)) a = _
      rw [va, LinearEquiv.apply_symm_apply]
  tangent X := by
    have e := hn.tangent (weylPoint w⁻¹ X)
    rw [← weylPoint_mul, mul_inv_cancel, weylPoint_one] at e
    rw [← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem Paired.one : Paired C E 1 1 1 where
  left := Acts.one
  right := Acts.one
  roots a := ⟨a, rfl, 1, 1, Matches.one, by simp, by simp⟩

theorem Paired.mul (hn : Paired C E n m w) (hn' : Paired C E n' m' v) :
    Paired C E (n * n') (m * m') (w * v) where
  left := hn.left.mul hn'.left
  right := hn.right.mul hn'.right
  roots a := by
    obtain ⟨b, hb, x, y, hxy, hx, hy⟩ := hn'.roots a
    obtain ⟨c, hc, z, t, hzt, hz, ht⟩ := hn.roots b
    refine ⟨c, by rw [LinearEquiv.mul_apply, hb, hc], x * z, y * t, hxy.mul hzt, ?_, ?_⟩
    · rw [map_mul, Module.End.mul_apply, hx, map_smul, hz, smul_smul]
    · rw [map_mul, Module.End.mul_apply, hy, map_smul, ht, smul_smul]

theorem Paired.index (hn : Paired C E n m w) :
    ∃ e : R ≃ R, ∀ a : R, w (D.datum.root a) = D.datum.root (e a) := by
  choose b hb using fun a => (hn.roots a).imp fun _ h => h.1
  have hi : Function.Injective b := fun a a' h => Subtype.ext (D.datum.root.injective
    (w.injective ((hb a).trans ((congrArg (fun i : R => D.datum.root i) h).trans (hb a').symm))))
  exact ⟨Equiv.ofBijective b (Finite.injective_iff_bijective.mp hi), hb⟩

private theorem inv_line {a b : R} (hx : ∃ s u, Term P x s u)
    (he : adjoint C.G K n (C.root a) = x • C.root b) :
    adjoint C.G K n⁻¹ (C.root b) = x⁻¹ • C.root a := by
  obtain ⟨s, u, c, hc, rfl⟩ := hx
  have hne : c.val.val ≠ 0 := by
    intro hz
    have hz' : c = 0 := Subtype.ext (Subtype.ext hz)
    rw [hz', map_zero] at hc
    exact u.ne_zero hc.symm
  rw [← inv_smul_smul₀ hne (C.root b), ← he, map_smul, ← Module.End.mul_apply,
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem Paired.inv (hn : Paired C E n m w) : Paired C E n⁻¹ m⁻¹ w⁻¹ where
  left := hn.left.inv
  right := hn.right.inv
  roots b := by
    obtain ⟨e, he⟩ := hn.index
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨b', hb', x, y, ⟨s, u, hx, hy⟩, h₁, h₂⟩ := hn.roots a
    have eq : b' = e a := Subtype.ext (D.datum.root.injective (hb'.symm.trans (he a)))
    subst b'
    refine ⟨a, ?_, x⁻¹, y⁻¹, ⟨_, _, hx.inv, hy.inv⟩,
      inv_line ⟨s, u, hx⟩ h₁, inv_line ⟨s, u, hy⟩ h₂⟩
    rw [← he, ← LinearEquiv.mul_apply, inv_mul_cancel]; rfl

section Restrict
variable {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R} {j : M.G ⟶ C.G} {j' : M'.G ⟶ E.G}
  {p : Points (SeparableClosure F) M.G} {q : Points (SeparableClosure L) M'.G}

theorem Acts.restrict (hj : C.Restricts M h j) (hn : Acts C (p ≫ j.hom.hom) w) :
    Acts M p w where
  torus b := by
    obtain ⟨a, ea, va⟩ := hj.exists_lift b
    obtain ⟨a', ea', va'⟩ := hn.torus a
    obtain ⟨b', eb', vb'⟩ := hj.torus a'
    refine ⟨b', hj.comp_injective ?_, fun χ => ?_⟩
    · change (p * M.point b * p⁻¹) ≫ j.hom.hom = M.point b' ≫ j.hom.hom
      rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ea, eb', ea']
    · rw [vb', va', va]
  tangent X := by
    apply hj.subsystem.injective
    rw [SplitExistence.targetMapLinear_adjoint, hj.expand, hj.expand, insertRoots_zero, hn.tangent]

private theorem restrict_line (hj : C.Restricts M h j) {a b : S}
    (hx : adjoint C.G K (p ≫ j.hom.hom) (C.root (Set.inclusion h a)) = x • C.root (Set.inclusion h b)) :
    adjoint M.G K p (M.root a) = x • M.root b := by
  apply hj.subsystem.injective
  rw [SplitExistence.targetMapLinear_adjoint, hj.map_root, map_smul, hj.map_root, hx]

/-- The reflection in a surviving root preserves the smaller root set. -/
theorem Paired.restrict (hj : C.Restricts M h j) (hj' : E.Restricts M' h j') (a : S)
    (hn : Paired C E (p ≫ j.hom.hom) (q ≫ j'.hom.hom) (D.datum.reflection a)) :
    Paired M M' p q (D.datum.reflection a) where
  left := hn.left.restrict hj
  right := hn.right.restrict hj'
  roots b := by
    obtain ⟨i, rfl⟩ := M.L.index.surjective a
    obtain ⟨l, rfl⟩ := M.L.index.surjective b
    let c := M.L.index (M.p.toSplitPinning.rootDatum.reflectionPerm i l)
    have hc : D.datum.reflection (M.L.index i) (D.datum.root (M.L.index l)) = D.datum.root c := by
      apply M.L.weight.injective
      rw [← M.L.conjugate_apply, M.L.reflection, M.L.root]
      exact ((M.L.root _).trans (RootPairing.root_reflectionPerm _ i l)).symm
    obtain ⟨d, hd, x, y, hxy, hx, hy⟩ := hn.roots (Set.inclusion h (M.L.index l))
    have eq : d = Set.inclusion h c := Subtype.ext (D.datum.root.injective (hd.symm.trans hc))
    subst d
    exact ⟨c, hc, x, y, hxy, restrict_line hj hx, restrict_line hj' hy⟩

end Restrict

section Torus
variable (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
  (h' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp (SeparableClosure L))

theorem Acts.point : Acts C (C.point h) 1 where
  torus b := by
    refine ⟨b, ?_, fun _ => rfl⟩
    suffices C.point h * C.point b = C.point b * C.point h by rw [this, mul_inv_cancel_right]
    simp only [Chart.point, mul_assoc, inv_mul_cancel_left]
    apply congrArg (C.g * ·)
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm h b]
  tangent X := by
    rw [C.adjoint_point_expand, weylPoint_one]
    simp
    rfl

private theorem point_root (a : R) : adjoint C.G K (C.point h) (C.root a) =
    (Lie.characterValue (C.L.weight (D.datum.root a)) h : K) • C.root a := by
  have hw := mem_weightSpace.mp (C.mem a) K h
  have hid : lieKernelMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G)
      (Algebra.ofId (CommRingCat.of K) K) (C.raw a) = C.raw a :=
    congrArg Additive.ofMul (lieKernelMap_id _ _)
  rw [hid] at hw
  rw [Chart.root, ← Module.End.mul_apply, ← map_mul, Chart.point, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply, ← Lie.kernelBaseChangeLinearEquiv_adjoint, hw, map_smul, map_smul]

theorem Paired.point (hh : ∀ χ : D.X, Matches P Q (Lie.characterValue (C.L.weight χ) h : K)
    (Lie.characterValue (E.L.weight χ) h' : K')) : Paired C E (C.point h) (E.point h') 1 where
  left := Acts.point h
  right := Acts.point h'
  roots a := ⟨a, rfl, _, _, hh (D.datum.root a), point_root h a, point_root h' a⟩

private theorem value_coroot (C : Chart R P) (i : C.p.toSplitPinning.rootIndex) (c : Kˣ) (χ : D.X) :
    (Lie.characterValue (C.L.weight χ) (cartanCoroot C.p.toSplitPinning i c) : K) =
      c.val ^ D.datum.toLinearMap χ (D.datum.coroot (C.L.index i)) := by
  let e := Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)
  change (Lie.characterValue (C.L.weight χ) (e.symm c ≫ (CommGroupScheme.groupHom
    (C.p.toSplitPinning.rootDatum.coroot i)).hom.hom) : K) = _
  rw [Lie.characterValue_cocharacter _ _ (CommAlgCat.of K K), ← C.p.toSplitPinning.isRootDatum.1,
    C.L.pairing, Units.val_zpow_eq_zpow_val]
  exact congrArg (fun v : Kˣ => v.val ^ D.datum.toLinearMap χ (D.datum.coroot (C.L.index i)))
    (e.apply_symm_apply c)

theorem Paired.coroot (i : C.p.toSplitPinning.rootIndex) (i' : E.p.toSplitPinning.rootIndex)
    (hi : C.L.index i = E.L.index i') {c : Kˣ} {d : K'ˣ} (hcd : Matches P Q c.val d.val) :
    Paired C E (C.point (cartanCoroot C.p.toSplitPinning i c))
      (E.point (cartanCoroot E.p.toSplitPinning i' d)) 1 := by
  apply Paired.point
  intro χ
  rw [value_coroot, value_coroot, hi]
  exact hcd.zpow _

end Torus
end Langlands.Endoscopy.Weighted.Facet.Rechart
