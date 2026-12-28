import Langlands.Endoscopy.Rigid.Global.ReductiveFamily

/-! # The sum obstruction on families of simply connected quotients -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory Galois GroupScheme.AlgebraicFundamentalGroup

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {W : LocalExtensions F} (hW : W.IsCanonical) {X : ReductiveObject F}
  (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)

/-- The pointed direct sum on the top right of the diagram of Theorem 3.8.1. -/
def RestrictedH1sc (W : LocalExtensions F) (X : ReductiveObject F) :=
  {x : ∀ v : Place F, LocalH1sc W X v // {v | x v ≠ localBasepoint W X v}.Finite}

/-- The product of the local bijections, restricted to families with finite support. -/
def reductiveSumEquiv : DirectSum (Place F) (LocalReductiveLattice h) ≃ RestrictedH1sc W X where
  toFun y := ⟨fun v => localReductiveEquiv hW v h (y v), by
    refine (DFinsupp.finite_support y).subset fun v hv he => hv ?_
    exact (congrArg (localReductiveEquiv hW v h) he).trans (localReductiveEquiv_zero hW v h)⟩
  invFun x := DFinsupp.mk' (fun v => (localReductiveEquiv hW v h).symm (x.val v))
    (Trunc.mk ⟨x.property.toFinset.val, fun v => by
      classical
      by_cases hv : x.val v = localBasepoint W X v
      · exact .inr ((localReductiveEquiv hW v h).symm_apply_eq.mpr
          (hv.trans (localReductiveEquiv_zero hW v h).symm))
      · exact .inl (Finset.mem_val.mpr (x.property.mem_toFinset.mpr hv))⟩)
  left_inv y := DirectSum.ext fun v => (localReductiveEquiv hW v h).symm_apply_apply (y v)
  right_inv x := Subtype.ext (funext fun v => (localReductiveEquiv hW v h).apply_symm_apply (x.val v))

theorem reductiveSumEquiv_symm_apply (x : RestrictedH1sc W X) (v : Place F) :
    (reductiveSumEquiv hW h).symm x v = (localReductiveEquiv hW v h).symm (x.val v) := rfl

/-- Read local coordinates and apply the sum of the bottom row. -/
def scObstruction (x : RestrictedH1sc W X) : ↥(Submodule.torsion ℤ (YbarPlusRed h)) :=
  reductiveSum ιF h a ((reductiveSumEquiv hW h).symm x)

/-- Exactness at the direct sum of local cocharacter groups. -/
def ReductiveExact : Prop :=
  ∀ x : DirectSum (Place F) (LocalReductiveLattice h),
    reductiveSum ιF h a x = 0 ↔ ∃ y : ReductivePlusTor ιF h, reductiveLocalizations ιF h a y = x

theorem reductiveExact_of_cocharacter (hex : CocharacterExactStatement.{u,u})
    {B : Tower F} (hB : B.Admissible ιF) : ReductiveExact ιF h a :=
  reductiveSum_eq_zero_iff ιF h a hex hB

variable {ιF} {E : PExtension ιF} (I : ReductiveFamily E)

/-- The top arrow in coordinates. -/
def ReductiveFamily.total (x : H1sc E X.z (X.π ≫ X.d)) : RestrictedH1sc W X :=
  reductiveSumEquiv hW h (reductiveLocalizations ιF h a ((I X h).symm x))

theorem ReductiveFamily.obstruction_total (x : H1sc E X.z (X.π ≫ X.d)) :
    scObstruction ιF hW h a (I.total hW h a x) = 0 := by
  rw [scObstruction, total, Equiv.symm_apply_apply, reductiveSum_localizations]

theorem ReductiveFamily.obstruction_eq_zero_iff (hex : ReductiveExact ιF h a)
    (x : RestrictedH1sc W X) :
    scObstruction ιF hW h a x = 0 ↔ ∃ y, I.total hW h a y = x := by
  rw [scObstruction, hex]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨I X h z, by rw [total, Equiv.symm_apply_apply, hz, Equiv.apply_symm_apply]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(I X h).symm y, ((reductiveSumEquiv hW h).symm_apply_apply _).symm⟩

variable {I} (hi : I.Localizes) (L : ∀ v, LocalizingMap v E (W v))

include hi in
theorem ReductiveFamily.Localizes.total_apply (x : H1sc E X.z (X.π ≫ X.d)) (v : Place F) :
    (I.total hW h a x).val v = reductiveLocalization X h (L v) x := by
  have e := hi W hW v (L v) X h a ((I X h).symm x)
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

include hi hW in
theorem ReductiveFamily.Localizes.finite_support (x : H1sc E X.z (X.π ≫ X.d)) :
    {v | reductiveLocalization X h (L v) x ≠ localBasepoint W X v}.Finite := by
  obtain ⟨b⟩ := compatibleChoices_nonempty h.reductive h.reductive_bar X.q
  exact (I.total hW h b x).property.subset fun v hv he =>
    hv ((hi.total_apply hW h b L x v).symm.trans he)

include hi in
theorem ReductiveFamily.Localizes.image_iff (hex : ReductiveExact ιF h a) (x : RestrictedH1sc W X) :
    scObstruction ιF hW h a x = 0 ↔
      ∃ y : H1sc E X.z (X.π ≫ X.d), ∀ v, reductiveLocalization X h (L v) y = x.val v := by
  rw [I.obstruction_eq_zero_iff hW h a hex]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, fun v => (hi.total_apply hW h a L y v).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext (funext fun v => (hi.total_apply hW h a L y v).trans (hy v))⟩

end Langlands.Endoscopy.Rigid.Global
