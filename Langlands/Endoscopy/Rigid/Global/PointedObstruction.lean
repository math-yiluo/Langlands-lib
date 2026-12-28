import Langlands.Endoscopy.Rigid.Global.ReductiveDualityStatement

/-! # The sum obstruction before passage to the simply connected quotient

Kaletha, *Global rigid inner forms*, Corollary 3.8.2. The finite-place
projection is injective, so only the infinite fibers need simultaneous lifting.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory Galois GroupScheme.AlgebraicFundamentalGroup
open NumberField IsDedekindDomain
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (W : LocalExtensions F) (X : ReductiveObject F) (v : Place F)

/-- Local rigid classes of the completed pair, before any simply connected quotient. -/
abbrev LocalRigidClasses := Rigid.SchemeRigidH1 (W v) (atCompletion v X.z)

/-- The class of the trivial local cocycle. -/
def localTrivial : LocalRigidClasses W X v :=
  Rigid.RigidH1.mk (W v) (trivialRigidCocycle (W v) _ _)

/-- Projection to the local quotient by twists of the simply connected cover. -/
def localProjection : LocalRigidClasses W X v → LocalH1sc W X v :=
  AbelianizedH1.mk (W v) (completedReductivePair X v).z
    ((completedReductivePair X v).π ≫ (completedReductivePair X v).d)

theorem localProjection_trivial :
    localProjection W X v (localTrivial W X v) = localBasepoint W X v := rfl

/-- Families in the pointed sum of local rigid cohomology sets. -/
def RestrictedRigidH1 :=
  {x : ∀ v : Place F, LocalRigidClasses W X v // {v | x v ≠ localTrivial W X v}.Finite}

variable {W X} (hW : W.IsCanonical) (h : X.IsValid (AlgebraicClosure F))
  (a : CompatibleChoices X.q)

/-- The first arrow in the obstruction map of Corollary 3.8.2. -/
def RestrictedRigidH1.project (x : RestrictedRigidH1 W X) : RestrictedH1sc W X :=
  ⟨fun v => localProjection W X v (x.val v), x.property.subset fun v hv he =>
    hv ((congrArg (localProjection W X v) he).trans (localProjection_trivial W X v))⟩

/-- The obstruction in the torsion of the global augmentation quotient. -/
def pointedObstruction (x : RestrictedRigidH1 W X) : ↥(Submodule.torsion ℤ (YbarPlusRed h)) :=
  scObstruction ιF hW h a x.project

variable (W) in
include h in
theorem localProjection_injective_finite (w : HeightOneSpectrum (𝓞 F)) :
    Function.Injective (localProjection W X (.inr w)) := by
  let V : ValuativeRel (Completion (.inr w : Place F)) :=
    Langlands.Global.FiniteCompletion.valuativeRel w
  let T : TopologicalSpace (Completion (.inr w : Place F)) :=
    inferInstanceAs (TopologicalSpace (w.adicCompletion F))
  let N : IsNonarchimedeanLocalField (Completion (.inr w : Place F)) :=
    Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w
  exact abelianizedBijective.1 (Completion (.inr w : Place F))
    (AlgebraicClosure (Completion (.inr w : Place F)))
    (W (.inr w)) (completedReductivePair X (.inr w)) (completedReductivePair_valid X (.inr w) h)

variable {ιF} {E : PExtension ιF} {I : ReductiveFamily E} (hi : I.Localizes)
  (L : ∀ v, LocalizingMap v E (W v))

include hi hW h in
/-- Finite support of localization on the original pointed sets. -/
theorem ReductiveFamily.Localizes.pointed_finite_support (x : SchemeRigidH1 X.z E) :
    {v | schemeLocalization X.z (L v) x ≠ localTrivial W X v}.Finite := by
  have hs := hi.finite_support hW h L (H1sc.mk E X.z (X.π ≫ X.d) x)
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → Place F)).union hs).subset ?_
  rintro (w | w) hw
  · exact .inl ⟨w, rfl⟩
  · exact .inr fun he => hw (localProjection_injective_finite W h w he)

/-- Localization into the pointed sum, with finite support supplied by the square. -/
def ReductiveFamily.Localizes.pointedTotal (x : SchemeRigidH1 X.z E) : RestrictedRigidH1 W X :=
  ⟨fun v => schemeLocalization X.z (L v) x, hi.pointed_finite_support hW h L x⟩

theorem ReductiveFamily.Localizes.pointedTotal_project (x : SchemeRigidH1 X.z E) :
    (hi.pointedTotal hW h L x).project = I.total hW h a (H1sc.mk E X.z (X.π ≫ X.d) x) :=
  Subtype.ext (funext fun v => (hi.total_apply hW h a L (H1sc.mk E X.z (X.π ≫ X.d) x) v).symm)

theorem ReductiveFamily.Localizes.pointedObstruction_zero (x : SchemeRigidH1 X.z E) :
    pointedObstruction ιF hW h a (hi.pointedTotal hW h L x) = 0 := by
  rw [pointedObstruction, hi.pointedTotal_project hW h a L, I.obstruction_total]

/-- Simultaneous lifting in the infinite fibers above a fixed global quotient class. -/
def InfiniteFiberLifting (X : ReductiveObject F) (L : ∀ v, LocalizingMap v E (W v)) : Prop :=
  ∀ (x : SchemeRigidH1 X.z E) (y : ∀ w : InfinitePlace F, LocalRigidClasses W X (.inl w)),
    (∀ w, localProjection W X (.inl w) (schemeLocalization X.z (L (.inl w)) x) =
      localProjection W X (.inl w) (y w)) →
    ∃ z : SchemeRigidH1 X.z E, H1sc.mk E X.z (X.π ≫ X.d) z = H1sc.mk E X.z (X.π ≫ X.d) x ∧
      ∀ w, schemeLocalization X.z (L (.inl w)) z = y w

include hi in
/-- The only extra input for the converse beyond the quotient diagram is the
simultaneous lifting of infinite fibers. -/
theorem ReductiveFamily.Localizes.pointed_image_iff (hex : ReductiveExact ιF h a)
    (hlift : InfiniteFiberLifting X L) (y : RestrictedRigidH1 W X) :
    pointedObstruction ιF hW h a y = 0 ↔
      ∃ x : SchemeRigidH1 X.z E, ∀ v, schemeLocalization X.z (L v) x = y.val v := by
  rw [pointedObstruction, hi.image_iff hW h a L hex]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := H1sc.mk_surjective E X.z (X.π ≫ X.d) c
    obtain ⟨z, hz, hz'⟩ := hlift x (fun w => y.val (.inl w)) (fun w => hc (.inl w))
    refine ⟨z, ?_⟩
    rintro (w | w)
    · exact hz' w
    · apply localProjection_injective_finite W h w
      exact (congrArg (reductiveLocalization X h (L (.inr w))) hz).trans (hc (.inr w))
  · rintro ⟨x, hx⟩
    exact ⟨H1sc.mk E X.z (X.π ≫ X.d) x, fun v => congrArg (localProjection W X v) (hx v)⟩

end Langlands.Endoscopy.Rigid.Global
