import Langlands.Stabilization.Descent.DescentChild
import Langlands.Stabilization.Descent.DescentRootPlacesProof
import Langlands.Stabilization.Descent.ParameterPlacesProof
import Langlands.Stabilization.Descent.ParameterSupport
import Langlands.Stabilization.Descent.LevelComparisonProof
import Langlands.Stabilization.Descent.AdjointClassesProof
import Langlands.Stabilization.Descent.ExceptionalParametersProof
import Langlands.Stabilization.TwistedElliptic.StableConjugacyProof
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.Representation.Exponents.GeometricLemmaExponentTransfer

/-! # The level and the connected centralizer of the prescribed lift -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentChild

open Global GroupScheme GeometricCoefficients StableParameters StableCorrespondence
open TwistedElliptic DescentRefinement Endoscopy.SimultaneousTransfer

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

section Places

variable {E : Expansion.{u} F V} {j : E.family.J} (G : Geometry E j)
  (p : Pair E.C) (q : Pair (E.B (.inl j)))

theorem fixed (hc : E.C.central p.mu = ⊤) (ht : (E.P.norm E.i j).torus q.mu = p.mu) :
    ∀ w, (E.B (.inl j)).act w q.mu = q.mu := by
  intro w
  apply (E.P.endoscopic E.i j).2.1
  refine ((E.P.norm E.i j).weylAct w q.mu).symm.trans ?_
  rw [ht]
  apply (E.H E.i).fixed
  rw [hc]
  exact Subgroup.mem_top _

include G in
theorem level (hc : E.C.central p.mu = ⊤) (hp : (E.R E.i).GoodLevel p.classOf)
    (ho : ∀ σ, q.omega σ = 1) (ht : (E.P.norm E.i j).torus q.mu = p.mu) :
    (E.R (E.child (.inl j)).val).GoodLevel q.classOf := by
  have hn : (E.P.norm E.i j).onStab q.classOf = p.classOf :=
    ((E.P.norm E.i j).onPair q).same_class_at_centre p hc ht
  have hg := (descentRootPlaces E.P E.R G.outside G.roots).2
    System.Parameters.parameterPlaces E.i j q.classOf (hn.symm ▸ hp.1)
  apply (G.outside.criterion _ _ hg).mpr
  intro v h
  constructor
  · apply ((G.outside.compatible E.i j v h).tests _).1.mpr
    rw [← G.outside.localize, hn]
    exact ((G.outside.criterion _ _ hp.1).mp hp v h).1
  · let R := E.R (E.child (.inl j)).val
    refine ⟨(R.restriction v).onPair q, rfl, fun σ _ => ?_⟩
    dsimp only [Change.onPair]
    rw [ho, map_one, (R.isRestriction v).2 σ, one_mul]
    exact Subgroup.one_mem _

end Places

section Reading

variable {A : Input F V} {P : A.Parameters}

theorem Readout.value (C : Readout P) (e₀ : P.source.E) (t : P.source.T) (e : P.source.E)
    (h : P.source.present 1 e₀ = P.source.present t e) :
    C.torus t * C.origin e = C.origin e₀ := by
  obtain ⟨z, s, rfl, rfl⟩ := (P.source.fibres _ _ _ _).mp h
  simp only [C.inner, MulAut.one_apply, div_self', one_mul, mul_one, ← C.translate, smul_inv_smul]

theorem Readout.point (C : Readout P) (q : Pair P.source) (a : A.Point)
    (ha : P.chi ⟨_, Set.mem_range_self a⟩ = q.classOf)
    (hf : ∀ w, P.source.act w q.mu = q.mu) (e₀ : P.source.E)
    (he : q.mu = P.source.present 1 e₀) : geometricPoint a.val = C.origin e₀ := by
  obtain ⟨b, r, t, e, g, hb, hr, ht, hg⟩ := C.read ⟨_, Set.mem_range_self a⟩
  have hm := r.mu_of_class_eq q hf (hr.trans ha)
  rw [C.value e₀ t e (he.symm.trans (hm.symm.trans ht.symm))] at hg
  have hb' : geometricPoint b.val = C.origin e₀ := by
    rw [endpoint, mul_assoc, inv_mul_eq_iff_eq_mul, ← C.pinned] at hg
    exact mul_right_cancel hg
  have ha' : a ∈ A.X.space.orbit b := by
    rw [hb]
    exact (stableConjugacy A.X.group.reductive A.X.twist).1.refl a.val
  obtain ⟨x, hx, _⟩ := ha'
  change endpoint A.X.twist b.val x = geometricPoint a.val at hx
  rw [← hx, endpoint, hb', mul_assoc, C.pinned, inv_mul_cancel_left]

end Reading

section Centralizer

variable {k : Type} [Field k] [CharZero k] {B : GroupScheme (Spec (CommRingCat.of k))}

theorem adjoint_eq_id (hB : IsConnectedReductive B) (θ : B ≅ B) (a : rationalPoints B)
    (hc : ∀ x, endpoint θ a x = geometricPoint a) : (adjointAt θ a).hom = 𝟙 B := by
  have := hB.isAffineHom
  have := hB.smooth
  apply Grp.hom_ext
  apply Endoscopy.Rigid.hom_ext_of_affinePoints (AlgebraicClosure k)
  intro x
  have hx := (StableIndexCount.mem_geomFull_iff hB θ a x).mpr (hc x)
  change x ∈ (SubgroupFunctor.range (Centralizer.full hB θ a).hom).carrier _ at hx
  rw [(Centralizer.full hB θ a).represents.2, mem_endomorphismFixedSubgroup] at hx
  exact hx.trans (Category.comp_id x).symm

theorem connected_full (hB : IsConnectedReductive B) (θ : B ≅ B) (a : rationalPoints B)
    (ha : (adjointAt θ a).hom = 𝟙 B) :
    IsIso (identityComponentι _ ≫ (Centralizer.full hB θ a).hom) := by
  let U := Centralizer.full hB θ a
  have hU : (⊤ : SubgroupFunctor B).IsRepresentedBy U.hom := by
    rw [← (endomorphismFixedSubgroup_eq_top_iff _).mpr ha]
    exact U.represents
  have h := hU.isoOfIsRepresentedBy_hom_comp (SubgroupFunctor.top_isRepresentedBy_id B)
  rw [Category.comp_id] at h
  have : IsIso U.hom := h ▸ (inferInstance : IsIso (hU.isoOfIsRepresentedBy
    (SubgroupFunctor.top_isRepresentedBy_id B)).hom)
  have := hB.connectedSpace
  let g := IdentityComponent.factor U.group (inv U.hom)
  have hg : g ≫ identityComponentι U.group = inv U.hom :=
    IdentityComponent.factor_identityComponentι _ _
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply IdentityComponent.hom_ext_of_isOpenImmersion (identityComponentι U.group)
    rw [Category.assoc, Category.assoc, hg, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← Category.assoc, hg, IsIso.inv_hom_id]

end Centralizer

section Model

variable {A B : Input F V} {a : A.Point}

theorem elliptic (M : Input.CentralizerModel A B a) (ha : (adjointAt A.X.twist a.val).hom = 𝟙 A.G) :
    M.Elliptic := by
  have := connected_full A.X.group.reductive A.X.twist a.val ha
  have : IsIso M.inclusion := by unfold Input.CentralizerModel.inclusion; infer_instance
  obtain ⟨T, i, hi⟩ := (splitComponentStatement F B.G B.X.group.reductive).1
  exact ⟨T, i, hi, hi.comp_iso (asIso M.inclusion)⟩

end Model

theorem central {E : Expansion.{u} F V} {j : E.family.J} (G : Geometry E j)
    (p : Pair E.C) (q : Pair (E.B (.inl j))) (hc : E.C.central p.mu = ⊤)
    (hq : FixedOrigin (E.B (.inl j)) q.mu) (ht : (E.P.norm E.i j).torus q.mu = p.mu)
    (a : (E.S.input (E.child (.inl j)).val).Point)
    (ha : (E.P.data (E.child (.inl j)).val).chi ⟨_, Set.mem_range_self a⟩ = q.classOf) :
    (adjointAt (E.S.input (E.child (.inl j)).val).X.twist a.val).hom = 𝟙 _ := by
  obtain ⟨e, he⟩ := hq.1
  have he' := G.chart.point q a ha (fixed p q hc ht) e he
  apply adjoint_eq_id (E.S.input (E.child (.inl j)).val).X.group.reductive
  intro g
  rw [endpoint, he', mul_assoc, G.chart.pinned, inv_mul_cancel_left]

theorem eligibility : EligibilityStatement.{u} := by
  intro F _ _ V E j G p q hc hp hq ho ht
  let D := E.D (E.child (.inl j)) q.classOf
  exact ⟨elliptic D.model (central G p q hc hq ht D.epsilon D.parameter),
    level G p q hc hp ho ht⟩

section Transport

open Global.AdelicGroupPoints GroupScheme.GaloisPointComparison NumberField IsDedekindDomain

/-- A stable orbit at a point with trivial adjoint action is a singleton. -/
theorem unique_point {k : Type} [Field k] [CharZero k] (B : Space k) (a b : B.Point)
    (ha : (adjointAt B.twist a.val).hom = 𝟙 B.group) (hb : B.orbit a = B.orbit b) : a = b := by
  have h : b ∈ B.orbit a := by
    rw [hb]
    exact (stableConjugacy B.reductive B.twist).1.refl b.val
  obtain ⟨x,hx,_⟩ := h
  have := B.reductive.isAffineHom
  have := isAffine_of_isAffineHom B.group.X.hom
  apply Subtype.ext
  apply StableIndexCount.geometricPoint_injective
  rw [← hx]
  symm
  apply (StableIndexCount.mem_geomFull_iff B.reductive _ _ _).mp
  change x ∈ (SubgroupFunctor.range (Centralizer.full B.reductive B.twist a.val).hom).carrier _
  rw [(Centralizer.full B.reductive B.twist a.val).represents.2, mem_endomorphismFixedSubgroup, ha]
  exact Category.comp_id x

variable {A : Input F V} {P : A.Parameters} {R : P.Outside}

theorem diagonal_base (a : A.Point) (v : Global.FinitePlace F) :
    A.coord (.inr v) (baseChangeBasePoint (Spec.algebraMap F (FiniteCompletion F v)) A.G a.val) =
      A.diagonal a (.inr v) := by
  let f := CommAlgCat.ofHom (Algebra.ofId F (AdeleRing (𝓞 F) F))
  let g := CommAlgCat.ofHom (adeleProjection F (.inr v))
  let h : CommAlgCat.of F F ⟶ placeCompletion F (.inr v) :=
    CommAlgCat.ofHom (Algebra.ofId F (FiniteCompletion F v))
  have he : f ≫ g = h := by ext
  change _ = A.G.affinePointMap g (A.G.affinePointMap f (rationalCoeffEquiv F A.G a.val))
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, he]
  apply Over.OverMorphism.ext
  rw [affinePointMap_apply, Over.comp_left, rationalCoeffEquiv_left]
  exact (baseChangeBasePointsEquiv_left (Spec.algebraMap F (FiniteCompletion F v)) A.G _).trans
    (baseChangeBasePoint_fst _ _ _)

theorem diagonal_central (a : A.Point) (v : Global.FinitePlace F)
    (b : (atCompletion A.X.space (.inr v)).Point)
    (hb : A.coord (.inr v) b.val = A.diagonal a (.inr v))
    (ha : (adjointAt A.X.twist a.val).hom = 𝟙 A.G) :
    (adjointAt (atCompletion A.X.space (.inr v)).twist b.val).hom = 𝟙 _ := by
  let bc := GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F v))
  have hb' := (A.coord (.inr v)).injective (hb.trans (diagonal_base a v).symm)
  rw [hb']
  change (adjointAt (bc.mapIso A.X.twist) _).hom = 𝟙 _
  trans bc.map (adjointAt A.X.twist a.val).hom
  · rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Functor.map_comp,
      baseChange_innerIso_hom]
    rfl
  · rw [ha, bc.map_id]

/-- The actual representative at all omitted places, also after an admissible
change of the specified level. -/
theorem diagonal_at (a : A.Point) (x : P.Param) (hp : P.chi ⟨_, Set.mem_range_self a⟩ = x)
    (ha : (adjointAt A.X.twist a.val).hom = 𝟙 A.G) (hr : R.RationalPlaces)
    (hl : R.GoodLevel x) (U : ∀ v : Global.FinitePlace F, (Sum.inr v : Place F) ∉ V →
      Set (rationalPoints (atCompletion A.X.space (.inr v)).group))
    (hu : ∀ v h, AdjointConjugate (atCompletion A.X.space (.inr v)) (A.levelSet v h) (U v h))
    (v : Global.FinitePlace F) (h : (Sum.inr v : Place F) ∉ V) :
    ∃ b : (atCompletion A.X.space (.inr v)).Point,
      A.coord (.inr v) b.val = A.diagonal a (.inr v) ∧ b.val ∈ A.levelSet v h ∧
      b.val ∈ U v h ∧ R.chi v ⟨_, Set.mem_range_self b⟩ = (R.restriction v).onStab x := by
  obtain ⟨b, hb, hx⟩ := hr a v h
  rw [hp] at hx
  have uniq : ∀ c : (atCompletion A.X.space (.inr v)).Point,
      R.chi v ⟨_, Set.mem_range_self c⟩ = (R.restriction v).onStab x → b = c := by
    intro c hc
    apply unique_point _ _ _ (diagonal_central a v b hb ha)
    exact congrArg Subtype.val ((R.chi v).injective (hx.trans hc.symm))
  obtain ⟨c, hc, hc'⟩ := hl.2 v h
  obtain ⟨d, hd, hd'⟩ := ((adjointClasses.2 F V A P R x U hu).mp hl).2 v h
  exact ⟨b, hb, uniq c hc' ▸ hc, uniq d hd' ▸ hd, hx⟩

end Transport

end Langlands.Stabilization.Descent.DescentChild
