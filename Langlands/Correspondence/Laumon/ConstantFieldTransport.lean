import Langlands.Correspondence.Laumon.GenericRankUpperStarIso
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import WeilConjectures.WeilSheaf.ConstantFieldIrreducible

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Smooth

set_option backward.isDefEq.respectTransparency false in
/-- If `c ≫ g` is smooth of relative dimension `n` and `g` is formally unramified and locally of
finite type, then `c` is smooth of relative dimension `n`: `c` is the graph
`X ⟶ X ×_Z Y`, an open immersion as a base change of the diagonal of `g`, followed by the
projection `X ×_Z Y ⟶ Y`, a base change of `c ≫ g`. -/
theorem smoothOfRelativeDimension_of_comp_of_formallyUnramified {X Y Z : Scheme.{u}}
    (c : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) [SmoothOfRelativeDimension n (c ≫ g)]
    [FormallyUnramified g] [LocallyOfFiniteType g] :
    SmoothOfRelativeDimension n c := by
  have : IsOpenImmersion (pullback.lift (𝟙 X) c (by simp) : X ⟶ pullback (c ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback c g) inferInstance
  have h : pullback.lift (𝟙 X) c (by simp) ≫ pullback.snd (c ≫ g) g = c := pullback.lift_snd _ _ _
  rw [← h, ← zero_add n]
  infer_instance

end Smooth

section CarrierIso

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Two Weil sheaves with isomorphic underlying sheaves have geometric stalks of the same
dimension at every closed point: both are computed as stalks of the underlying sheaves at one
geometric point over it. -/
theorem finrank_stalk_eq_of_carrierIso {F G : WeilSheaf k ℓ X}
    (e : F.obj.carrier ≅ G.obj.carrier) (x : X.finitePoints) :
    Module.finrank (PadicAlgCl ℓ) (F.stalk x).carrier =
      Module.finrank (PadicAlgCl ℓ) (G.stalk x).carrier := by
  have hs := (X ↘ Spec (.of k)).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base x
  rw [finrank_stalk_eq_finrank_stalkObj F x _ hs, finrank_stalk_eq_finrank_stalkObj G x _ hs]
  exact (WeilCoefficients.linearEquivOfIso ((Sheaf.Γ _ _).mapIso
    ((_)^*[_].mapIso ((ProEtale.AdicSheaf.forget _).mapIso e)))).finrank_eq

end CarrierIso

section ConstantField

variable {k₀ k' : Type u} [Field k₀] [Field k'] [Finite k₀] [Finite k'] [Algebra k₀ k']
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] [Fact (ringChar k' ≠ l)]
  {V : Scheme.{u}} [V.Over (Spec (.of k₀))] [V.Over (Spec (.of k'))]
  (hc : (V ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    V ↘ Spec (.of k₀))
  {m : ℕ} (hm : Module.finrank k₀ k' = m + 1)

set_option backward.isDefEq.respectTransparency false in
/-- Taking the first piece of the geometric fibre does not change the dimensions of the geometric
stalks at closed points: the stalk of the first piece at a geometric point `s'` of
`V ×_{k'} k̄'` is the stalk of the sheaf at the image of `s'` in `V ×_{k₀} k̄`, a geometric point
over the same closed point. -/
theorem finrank_stalk_constantFieldFunctor (M : WeilSheaf k₀ l V) (x : V.finitePoints) :
    Module.finrank (PadicAlgCl l)
        (((WeilSheaf.constantFieldFunctor hc hm).obj M).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (M.stalk x).carrier := by
  have : Algebra.IsAlgebraic k₀ k' := Algebra.IsAlgebraic.of_finite k₀ k'
  let s' := (V ↘ Spec (.of k')).geometricFiberPointOfFinitePoint x
  have hs' := (V ↘ Spec (.of k')).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base x
  let φ : Spec (.of (AlgebraicClosure k₀)) ≅ Spec (.of (AlgebraicClosure k')) :=
    Scheme.Spec.mapIso (algebraicClosureAlgEquiv k₀ k').toRingEquiv.toCommRingCatIso.op
  rw [finrank_stalk_eq_finrank_stalkObj _ x s' hs',
    finrank_stalk_eq_finrank_stalkObj M x (φ.hom ≫ s' ≫ ProEtaleWeilSheaf.pieceMap hc 0) ?_]
  · change geometricStalkDimension ((ProEtaleWeilSheaf.pieceMap hc 0)^*ᵃ[l].obj M.obj.carrier) s' =
      geometricStalkDimension M.obj.carrier (φ.hom ≫ s' ≫ ProEtaleWeilSheaf.pieceMap hc 0)
    rw [geometricStalkDimension_upperStar, geometricStalkDimension_iso_comp]
  · rw [Category.assoc, Category.assoc, ProEtaleWeilSheaf.pieceMap_comp_geometricFiberProj,
      Scheme.Hom.comp_base, TopCat.comp_app]
    convert hs'
    exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- The first piece of a lisse Weil sheaf is lisse: its underlying sheaf is the pullback of the
underlying sheaf along `AlgebraicGeometry.ProEtaleWeilSheaf.pieceMap`. -/
theorem isLisse_constantFieldFunctor {M : WeilSheaf k₀ l V} (hM : M.IsLisse) :
    ((WeilSheaf.constantFieldFunctor hc hm).obj M).IsLisse :=
  IsAdicLisseSheaf.upperStar (ProEtaleWeilSheaf.pieceMap hc 0) hM

end ConstantField

section Transport

variable {k₀ k' : Type u} [Field k₀] [Field k'] [Finite k₀] [Finite k'] [Algebra k₀ k']
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] [Fact (ringChar k' ≠ l)]
  {U V : Scheme.{u}} [U.Over (Spec (.of k₀))] [U.Over (Spec (.of k'))]
  [V.Over (Spec (.of k₀))] [V.Over (Spec (.of k'))]
  (hcU : (U ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    U ↘ Spec (.of k₀))
  (hcV : (V ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    V ↘ Spec (.of k₀))
  {m : ℕ} (hm : Module.finrank k₀ k' = m + 1)
  (φ : U ⟶ V) [φ.IsOver (Spec (.of k₀))] [φ.IsOver (Spec (.of k'))]

set_option backward.isDefEq.respectTransparency false in
/-- The first pieces of the geometric fibres commute with the base changes of a morphism
`φ : U ⟶ V` over `k'`: both composites `Ū' ⟶ V̄₀` lie over `φ` and over `τ⁻¹ : k̄ ≅ k̄'`. -/
theorem pieceMap_comp_geometricFiberMap :
    ProEtaleWeilSheaf.pieceMap (m := m) hcU 0 ≫
        Scheme.Hom.geometricFiberMap φ (comp_over φ (Spec (.of k₀))) =
      Scheme.Hom.geometricFiberMap φ (comp_over φ (Spec (.of k'))) ≫
        ProEtaleWeilSheaf.pieceMap (m := m) hcV 0 := by
  have : Algebra.IsAlgebraic k₀ k' := Algebra.IsAlgebraic.of_finite k₀ k'
  apply Scheme.Hom.geometricFiber_hom_ext
  · simp only [Category.assoc, ProEtaleWeilSheaf.pieceMap_comp_geometricFiberProj,
      Scheme.Hom.geometricFiberMap_comp_geometricFiberProj]
    rw [← Category.assoc, ProEtaleWeilSheaf.pieceMap_comp_geometricFiberProj]
  · simp [ProEtaleWeilSheaf.pieceMap]

set_option backward.isDefEq.respectTransparency false in
/-- The first pieces of the geometric fibres of `U` and `V` form a cartesian square with the base
changes of a morphism `φ : U ⟶ V` over `k'`: the outer square, obtained by composing with the
projections to `U` and `V`, and the lower square are the cartesian base change squares of `φ`
over `k'` and over `k₀`. -/
theorem isPullback_pieceMap_geometricFiberMap :
    IsPullback (Scheme.Hom.geometricFiberMap φ (comp_over φ (Spec (.of k'))))
      (ProEtaleWeilSheaf.pieceMap (m := m) hcU 0) (ProEtaleWeilSheaf.pieceMap (m := m) hcV 0)
      (Scheme.Hom.geometricFiberMap φ (comp_over φ (Spec (.of k₀)))) := by
  refine IsPullback.of_bot ?_ (pieceMap_comp_geometricFiberMap hcU hcV φ).symm
    (Scheme.Hom.isPullback_geometricFiberMap φ (comp_over φ _))
  rw [ProEtaleWeilSheaf.pieceMap_comp_geometricFiberProj,
    ProEtaleWeilSheaf.pieceMap_comp_geometricFiberProj]
  exact Scheme.Hom.isPullback_geometricFiberMap φ (comp_over φ _)

/-- The first piece commutes with pullbacks: the underlying sheaf of the first piece of `φ^* N`
is that of the pullback along `φ` of the first piece of `N`, both being pullbacks of the
underlying sheaf of `N` along the two equal composites of
`AlgebraicGeometry.ProEtaleWeilSheaf.pieceMap` and the base changes of `φ`. -/
def constantFieldFunctorUpperStarCarrierIso (N : WeilSheaf k₀ l V) :
    ((WeilSheaf.constantFieldFunctor hcU hm).obj ((WeilSheaf.upperStar φ).obj N)).obj.carrier ≅
      ((WeilSheaf.upperStar φ).obj ((WeilSheaf.constantFieldFunctor hcV hm).obj N)).obj.carrier :=
  (adicUpperStarComp l _ _).symm.app N.obj.carrier ≪≫
    (adicUpperStarCongr l (pieceMap_comp_geometricFiberMap hcU hcV φ)).app N.obj.carrier ≪≫
    (adicUpperStarComp l _ _).app N.obj.carrier

variable [IsOpenImmersion φ] [QuasiCompact φ]
  [LocallyOfFiniteType (V ↘ Spec (.of k₀))] [LocallyOfFiniteType (V ↘ Spec (.of k'))]

/-- The first piece commutes with the pushforward along an open immersion `φ`: the underlying
sheaf of the first piece of `φ_* M` is that of the pushforward of the first piece of `M`, by
weakly étale base change (`AlgebraicGeometry.ProEtale.adicBaseChangeMap`) along the cartesian
square `AlgebraicGeometry.ProEtaleWeilSheaf.pieceMap` of
`Langlands.Henniart.Laumon.isPullback_pieceMap_geometricFiberMap`. -/
def constantFieldFunctorDirectImageCarrierIso (M : WeilSheaf k₀ l U) :
    ((WeilSheaf.constantFieldFunctor hcV hm).obj ((WeilSheaf.directImage φ).obj M)).obj.carrier ≅
      ((WeilSheaf.directImage φ).obj ((WeilSheaf.constantFieldFunctor hcU hm).obj M)).obj.carrier :=
  have := ProEtale.isIso_adicBaseChangeMap_of_isPullback l
    (isPullback_pieceMap_geometricFiberMap hcU hcV (m := m) φ)
  (asIso (ProEtale.adicBaseChangeMap l
    (isPullback_pieceMap_geometricFiberMap hcU hcV (m := m) φ).toCommSq)).app M.obj.carrier

include hcV in
/-- The first piece of `φ_* M` and the pushforward of the first piece of `M` have geometric
stalks of the same dimension at every closed point of `V`, namely that of the geometric stalk of
`φ_* M`. -/
theorem finrank_stalk_directImage_constantFieldFunctor (M : WeilSheaf k₀ l U) (x : V.finitePoints) :
    Module.finrank (PadicAlgCl l) (((WeilSheaf.directImage φ).obj
        ((WeilSheaf.constantFieldFunctor hcU hm).obj M)).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (((WeilSheaf.directImage φ).obj M).stalk x).carrier := by
  rw [← finrank_stalk_constantFieldFunctor hcV hm ((WeilSheaf.directImage φ).obj M) x]
  exact (finrank_stalk_eq_of_carrierIso
    (constantFieldFunctorDirectImageCarrierIso hcU hcV hm φ M) x).symm

end Transport

section Lisse

variable {k₀ k' : Type u} [Field k₀] [Field k'] [Finite k₀] [Finite k'] [Algebra k₀ k']
  {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] [Fact (ringChar k' ≠ l)]
  {U V W : Scheme.{u}} [U.Over (Spec (.of k₀))] [U.Over (Spec (.of k'))]
  [V.Over (Spec (.of k₀))] [V.Over (Spec (.of k'))] [W.Over (Spec (.of k₀))]
  [W.Over (Spec (.of k'))]
  (hcU : (U ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    U ↘ Spec (.of k₀))
  (hcV : (V ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    V ↘ Spec (.of k₀))
  (hcW : (W ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k')) =
    W ↘ Spec (.of k₀))
  {m : ℕ} (hm : Module.finrank k₀ k' = m + 1)

/-- A Weil sheaf relative to `k₀` is lisse if its first piece, a Weil sheaf relative to `k'`, is
lisse (`AlgebraicGeometry.ProEtaleWeilSheaf.isAdicLisseSheaf_of_constantFieldFunctor`). -/
theorem isLisse_of_isLisse_constantFieldFunctor {M : WeilSheaf k₀ l V}
    (h : ((WeilSheaf.constantFieldFunctor hcV hm).obj M).IsLisse) : M.IsLisse :=
  ProEtaleWeilSheaf.isAdicLisseSheaf_of_constantFieldFunctor l hcV hm h

include hcV hcW in
/-- Let `φ : U ⟶ V` be a quasi-compact open immersion and `ψ : W ⟶ V` a morphism, over `k'` and
over `k₀`. If the restriction along `ψ` of the pushforward along `φ` of the first piece of a Weil
sheaf `M` on `U` is lisse, then so is the restriction along `ψ` of the pushforward of `M`: the
first piece of `ψ^* φ_* M` has the underlying sheaf of `ψ^* φ_* (first piece of M)`. -/
theorem isLisse_upperStar_directImage_of_constantFieldFunctor (φ : U ⟶ V) [IsOpenImmersion φ]
    [QuasiCompact φ] [φ.IsOver (Spec (.of k₀))] [φ.IsOver (Spec (.of k'))]
    [LocallyOfFiniteType (V ↘ Spec (.of k₀))] [LocallyOfFiniteType (V ↘ Spec (.of k'))]
    (ψ : W ⟶ V) [ψ.IsOver (Spec (.of k₀))] [ψ.IsOver (Spec (.of k'))] (M : WeilSheaf k₀ l U)
    (h : ((WeilSheaf.upperStar ψ).obj ((WeilSheaf.directImage φ).obj
      ((WeilSheaf.constantFieldFunctor hcU hm).obj M))).IsLisse) :
    ((WeilSheaf.upperStar ψ).obj ((WeilSheaf.directImage φ).obj M)).IsLisse :=
  isLisse_of_isLisse_constantFieldFunctor hcW hm
    (IsAdicLisseSheaf.of_iso
      ((Scheme.Hom.geometricFiberMap ψ (comp_over ψ (Spec (.of k'))))^*ᵃ[l].mapIso
          (constantFieldFunctorDirectImageCarrierIso hcU hcV hm φ M).symm ≪≫
        (constantFieldFunctorUpperStarCarrierIso hcW hcV hm ψ _).symm) h)

end Lisse

end Langlands.Henniart.Laumon
