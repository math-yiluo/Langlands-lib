import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.Rigid.InvariantQuotientDescent
import Langlands.Endoscopy.Rigid.TorusKernelDivision
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof

/-! # The quotient torus and relative cocycle at fixed diagrams -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {C : GroupScheme (Spec (CommRingCat.of F))}
  {T T' U V : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ C} {j : T'.toGrp ⟶ C} {l : T ⟶ U} {r : T' ⟶ U}

/-- The two factors jointly detect homomorphisms out of the invariant quotient torus. -/
theorem IsInvariantQuotient.hom_ext [CharZero F] [IsSepClosure F K]
    (hq : IsInvariantQuotient F K i j l r) (hV : IsTorus V.toGrp) {f g : U ⟶ V}
    (hl : l ≫ f = l ≫ g) (hr : r ≫ f = r ≫ g) : f = g := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : IsAffine U.X.left := SplittingAssembly.isAffine_of_isTorus U.toGrp hq.isTorus
  have : IsAffine V.X.left := SplittingAssembly.isAffine_of_isTorus V.toGrp hV
  have : IsAffineHom U.X.hom := inferInstance
  have : IsAffineHom V.X.hom := inferInstance
  have : Smooth U.X.hom := hq.isTorus.smooth
  change Additive.ofMul f.toMul = Additive.ofMul g.toMul
  apply congrArg Additive.ofMul
  apply Grp.hom_ext
  apply Rigid.hom_ext_of_affinePoints K
  intro z
  change affinePointsTarget _ (CommGroupScheme.groupHom f) (CommAlgCat.of F K) z =
    affinePointsTarget _ (CommGroupScheme.groupHom g) (CommAlgCat.of F K) z
  obtain ⟨x, y, rfl⟩ := hq.onto z
  rw [map_mul, map_mul, ← affinePointsTarget_comp, ← affinePointsTarget_comp,
    ← affinePointsTarget_comp, ← affinePointsTarget_comp]
  change affinePointsTarget _ (CommGroupScheme.groupHom (l ≫ f)) _ x *
    affinePointsTarget _ (CommGroupScheme.groupHom (r ≫ f)) _ y =
      affinePointsTarget _ (CommGroupScheme.groupHom (l ≫ g)) _ x *
      affinePointsTarget _ (CommGroupScheme.groupHom (r ≫ g)) _ y
  rw [hl, hr]

/-- Any two presentations with the same inclusions into the cover have a common quotient,
via an isomorphism that intertwines the two maps from each factor. -/
theorem IsInvariantQuotient.exists_iso [CharZero F] [IsSepClosure F K]
    (hq : IsInvariantQuotient F K i j l r) {l' : T ⟶ V} {r' : T' ⟶ V}
    (hq' : IsInvariantQuotient F K i j l' r') (hT : IsTorus T.toGrp) (hT' : IsTorus T'.toGrp) :
    ∃ e : U ≅ V, l ≫ e.hom = l' ∧ r ≫ e.hom = r' := by
  obtain ⟨f, hfl, hfr⟩ := Rigid.exists_hom_of_isInvariantQuotient hq hT hT' hq'.isTorus l' r'
    (fun x y => (hq'.kernel x y).2)
  obtain ⟨g, hgl, hgr⟩ := Rigid.exists_hom_of_isInvariantQuotient hq' hT hT' hq.isTorus l r
    (fun x y => (hq.kernel x y).2)
  refine ⟨⟨f, g, ?_, ?_⟩, hfl, hfr⟩
  · exact hq.hom_ext hq.isTorus (by rw [← Category.assoc, hfl, hgl, Category.comp_id])
      (by rw [← Category.assoc, hfr, hgr, Category.comp_id])
  · exact hq'.hom_ext hq'.isTorus (by rw [← Category.assoc, hgl, hfl, Category.comp_id])
      (by rw [← Category.assoc, hgr, hfr, Category.comp_id])

/-- The comparison isomorphism of two presentations of the quotient by the same
antidiagonal centre. Its forward map is characterized by `isoOfSameInclusions_fac`. -/
def IsInvariantQuotient.isoOfSameInclusions [CharZero F] [IsSepClosure F K]
    (hq : IsInvariantQuotient F K i j l r) {l' : T ⟶ V} {r' : T' ⟶ V}
    (hq' : IsInvariantQuotient F K i j l' r') (hT : IsTorus T.toGrp) (hT' : IsTorus T'.toGrp) :
    U ≅ V := Classical.choose (hq.exists_iso hq' hT hT')

/-- The comparison isomorphism intertwines the two quotient maps from each factor. -/
theorem IsInvariantQuotient.isoOfSameInclusions_fac [CharZero F] [IsSepClosure F K]
    (hq : IsInvariantQuotient F K i j l r) {l' : T ⟶ V} {r' : T' ⟶ V}
    (hq' : IsInvariantQuotient F K i j l' r') (hT : IsTorus T.toGrp) (hT' : IsTorus T'.toGrp) :
    l ≫ (hq.isoOfSameInclusions hq' hT hT').hom = l' ∧
      r ≫ (hq.isoOfSameInclusions hq' hT hT').hom = r' :=
  Classical.choose_spec (hq.exists_iso hq' hT hT')

end Langlands.Endoscopy.TransferFactor

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open LocalDuality TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y y' : Weighted.RationalLie.Space H}
  {x x' : Weighted.RationalLie.Space G}
  {d : C.Diagram y x} {d' : C.Diagram y' x'}
  {U V : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : d.choice.scTorus ⟶ U} {r : d'.choice.scTorus ⟶ U}
  {l' : d.choice.scTorus ⟶ V} {r' : d'.choice.scTorus ⟶ V}
  {z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints U.toGrp (CommAlgCat.of F K))}
  {z' : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsSepClosure F K] [LocallyOfFiniteType G.X.hom] in
/-- For fixed diagram lifts, the quotient comparison carries the relative cocycle pointwise. -/
theorem RelativeCocycle.map_eq (f : U ⟶ V) (hl : l ≫ f = l') (hr : r ≫ f = r')
    (h : RelativeCocycle d d' l r z) (h' : RelativeCocycle d d' l' r' z') (σ : K ≃ₐ[F] K) :
    affinePointsTarget U.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) (z.val σ) =
      z'.val σ := by
  obtain ⟨t, t', ht⟩ := h
  obtain ⟨a, a', ha⟩ := h'
  obtain ⟨h₁, h₂, h₃⟩ := ht σ
  obtain ⟨h₁', h₂', h₃'⟩ := ha σ
  have eq₁ := scTorusPoints_injective F K d.choice (h₁.trans h₁'.symm)
  have eq₂ := scTorusPoints_injective F K d'.choice (h₂.trans h₂'.symm)
  rw [h₃, h₃', ← eq₁, ← eq₂, map_mul, map_inv, ← affinePointsTarget_comp,
    ← affinePointsTarget_comp]
  change (affinePointsTarget _ (CommGroupScheme.groupHom (l ≫ f)) _ (t σ))⁻¹ *
    affinePointsTarget _ (CommGroupScheme.groupHom (r ≫ f)) _ (t' σ) = _
  rw [hl, hr]

/-- The same comparison identifies the locally constant cohomology classes. -/
theorem RelativeCocycle.map_class_eq (f : U ⟶ V) (hl : l ≫ f = l') (hr : r ≫ f = r')
    (h : RelativeCocycle d d' l r z) (h' : RelativeCocycle d d' l' r' z')
    (hz : IsLocallyConstant z.val) (hz' : IsLocallyConstant z'.val) :
    torusH1Map F K f (lcClass z hz) = lcClass z' hz' := by
  rw [torusH1Map_lcClass_eq_mapCocycle]
  have e : mapCocycle _ (affinePointsTarget_smul f) z = z' :=
    Subtype.ext (funext (h.map_eq f hl hr h'))
  cases e
  rfl

end Langlands.Endoscopy.LieTrace.OrdinaryContext
