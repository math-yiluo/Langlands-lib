import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.SupportUpperStar
import WeilConjectures.WeilSheaf.TraceFunctionOps
import WeilConjectures.WeilSheaf.CondensedModelGeometricFiberPullback
import WeilConjectures.WeilSheaf.BaseChangeField.Geometric

/-!
# Stalk dimensions under a finite extension of the base field

For a scheme `X` over a finite field `k` and a bounded constructible complex `L` on `X`, the
stalk dimension `dim (𝓗ⁱL)_z̄` at a closed point `z` (`stalkDimension` of the module
`EulerPoincare`) is defined through the Weil realization of `L`. This module proves that it is the
dimension of the stalk of the `i`-th cohomology sheaf `curveCohomologySheaf ℓ X L i` at any
geometric point over `z` (`stalkDimension_eq_geometricStalkDimension`). Two consequences follow:

- stalk dimensions are unchanged by pullback along a morphism of schemes over `k`
  (`stalkDimension_upperStar`);
- they are unchanged when a scheme over a finite extension `k₁` of `k` is regarded as a scheme
  over `k` (`stalkDimension_restrictBase`).

Together: for a morphism `g : X₁ ⟶ X` over `Spec k₁ ⟶ Spec k`, the stalk dimensions of `g^*L`
at a closed point `z₁`, computed over `k₁`, are those of `L` at `g(z₁)`, computed over `k`
(`stalkDimension_schemeUpperStar`, `stalkRank_schemeUpperStar`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor AlgebraicGeometry.ProEtale

-- Two global instances of weil-conjectures are not the ones its six operations are stated with:
-- the monoidal structure `sfbRegularAbMonoidal` on abelian sheaves and the derived category
-- instance `CompletedCoefficientPushforward.hasDerived`.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section StalkEquiv

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- An isomorphism of Weil sheaves induces linear isomorphisms of the geometric stalks. -/
def stalkLinearEquivOfIso {F G : WeilSheaf k ℓ X} (e : F ≅ G) (z : X.finitePoints) :
    (F.stalk z).carrier ≃ₗ[PadicAlgCl ℓ] (G.stalk z).carrier :=
  WeilCoefficients.linearEquivOfIso
    ((Sheaf.Γ _ _).mapIso ((_)^*[_].mapIso ((ProEtale.AdicSheaf.forget _).mapIso
      ((Endofunctor.IsoAlgebra.forget _).mapIso ((ObjectProperty.ι _).mapIso e)))))

end StalkEquiv

section GeometricStalk

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The dimension of the stalk `H_t = Γ(Spec Ω, t^* H)` of an `ℓ`-adic sheaf `H` on `X` at a
point `t : Spec Ω ⟶ X` with values in a field. -/
def geometricStalkDimension {X : Scheme.{u}} (H : ProEtale.AdicSheaf ℓ X) {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ X) : ℕ :=
  Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
    ((Sheaf.Γ _ _).obj ((t)^*[WeilCoefficients.{u} ℓ].obj H.X)))

/-- Reparametrizing a point by an isomorphism `Spec Ω' ≅ Spec Ω` does not change the stalk
dimension. -/
theorem geometricStalkDimension_iso_comp {X : Scheme.{u}} (H : ProEtale.AdicSheaf ℓ X)
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] (φ : Spec (.of Ω') ≅ Spec (.of Ω))
    (t : Spec (.of Ω) ⟶ X) :
    geometricStalkDimension H (φ.hom ≫ t) = geometricStalkDimension H t :=
  (WeilCoefficients.linearEquivOfIso
    ((Sheaf.Γ _ _).mapIso ((ProEtale.upperStarComp _ φ.hom t).app H.X) ≪≫
      (ProEtale.globalSectionsUpperStarIso _ φ).app _)).finrank_eq

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}}
  [X.Over (Spec (.of k))]

/-- The geometric stalk of a Weil sheaf at a closed point `x` has the dimension of its stalk at
any geometric point `s` of the geometric fibre over `x`: the two geometric points differ by a
power of the geometric Frobenius, up to reparametrization. -/
theorem finrank_stalk_eq_finrank_stalkObj (F : WeilSheaf k ℓ X) (x : X.finitePoints)
    (s : Spec (.of (AlgebraicClosure k)) ⟶ (X ↘ Spec (.of k)).geometricFiber)
    (hs : (s ≫ (X ↘ Spec (.of k)).geometricFiberProj).base
      (IsLocalRing.closedPoint (AlgebraicClosure k)) = x.1) :
    Module.finrank (PadicAlgCl ℓ) (F.stalk x).carrier =
      Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj (F.stalkObj s)) := by
  have hx := (X ↘ Spec (.of k)).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base x
  obtain ⟨g, j, -, hg, -⟩ :=
    (X ↘ Spec (.of k)).exists_iso_comp_eq_comp_geometricGaloisFrobenius_pow s
      ((X ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x) (hs.trans hx.symm)
      (by rw [hs]; exact x.2)
  let e : F.stalkObj ((X ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x) ≅ F.stalkObj s :=
    (F.stalkObjFrobeniusPowIso j _).symm ≪≫ eqToIso (congrArg F.stalkObj hg.symm) ≪≫
      (Sheaf.Γ _ _).mapIso ((ProEtale.upperStarComp _ g.hom s).app F.obj.carrier.X) ≪≫
        (ProEtale.globalSectionsUpperStarIso _ g).app _
  exact (WeilCoefficients.linearEquivOfIso e).finrank_eq

set_option backward.isDefEq.respectTransparency false in
/-- The geometric stalk of the pullback `φ^* F` of a Weil sheaf at a closed point `y` has the
dimension of the geometric stalk of `F` at `φ(y)`: the two are stalks at the same geometric
point. -/
theorem finrank_stalk_upperStar {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (φ : Y ⟶ X)
    [φ.IsOver (Spec (.of k))] (F : WeilSheaf k ℓ X) (y : Y.finitePoints) (x : X.finitePoints)
    (hxy : φ.base y.1 = x.1) :
    Module.finrank (PadicAlgCl ℓ) (((WeilSheaf.upperStar φ).obj F).stalk y).carrier =
      Module.finrank (PadicAlgCl ℓ) (F.stalk x).carrier := by
  let sy := (Y ↘ Spec (.of k)).geometricFiberPointOfFinitePoint y
  have hsy := (Y ↘ Spec (.of k)).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base y
  let e := @asIso _ _ _ _ _ (WeilSheaf.isIso_stalkObjHomOfUpperStar φ
    ((WeilSheaf.upperStar φ).obj F) (𝟙 _) sy)
  rw [finrank_stalk_eq_finrank_stalkObj _ y sy hsy,
    ← (WeilCoefficients.linearEquivOfIso e).finrank_eq,
    finrank_stalk_eq_finrank_stalkObj F x
      (sy ≫ Scheme.Hom.geometricFiberMap φ (comp_over φ (Spec (CommRingCat.of k)))) (by
      rw [Category.assoc, Scheme.Hom.geometricFiberMap_comp_geometricFiberProj, ← Category.assoc,
        Scheme.Hom.comp_apply, hsy, hxy])]

end GeometricStalk

section Realization

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The `i`-th cohomology sheaf of the Weil realization of `L` is the pullback to the geometric
fibre of the `i`-th cohomology sheaf of `L`, with its canonical Weil structure. -/
def homologySheafWeilRealizationIso (L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj L)).obj ≅
      (ProEtaleWeilSheaf.geometricFiberPullback k ℓ X.left).obj
        (curveCohomologySheaf ℓ X.left L i) := by
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  letI : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  let G := geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj.{u} ℓ) (X.left ↘ Spec (.of k))
  let E := adicSheafEquivCondensedMod ℓ X.left
  exact (ProEtaleWeilSheaf.toCondensed k ℓ X.left).preimageIso
    ((ProEtaleWeilSheaf.homologyFunctorCompToCondensedIso k ℓ X.left i).app _ ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        (WeilComplex.finiteBaseNativeDescentComparison.app L) ≪≫
      (G.mapDerivedCategoryHomologyFunctorIso i).symm.app L.obj ≪≫
      G.mapIso (E.counitIso.app _).symm ≪≫
      (ProEtaleWeilSheaf.geometricFiberPullbackCompToCondensedIso k ℓ X.left).symm.app _)

/-- The stalk dimension `dim (𝓗ⁱK)_z̄` of a complex at a closed point `z` is the dimension of the
stalk of its `i`-th cohomology sheaf at any geometric point `s` of the geometric fibre over `z`. -/
theorem stalkDimension_eq_geometricStalkDimension
    (L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (z : X.left.finitePoints)
    (s : Spec (.of (AlgebraicClosure k)) ⟶ X.hom.geometricFiber)
    (hs : (s ≫ X.hom.geometricFiberProj).base (IsLocalRing.closedPoint (AlgebraicClosure k)) =
      z.1) :
    stalkDimension k ℓ X L i z =
      geometricStalkDimension (curveCohomologySheaf ℓ X.left L i)
        (s ≫ X.hom.geometricFiberProj) := by
  let F := (WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj L)
  have h₁ := finrank_stalk_eq_finrank_stalkObj F z s hs
  let e : F.stalkObj s ≅ (Sheaf.Γ _ _).obj ((s ≫ X.hom.geometricFiberProj)^*[
      WeilCoefficients.{u} ℓ].obj (curveCohomologySheaf ℓ X.left L i).X) :=
    (Sheaf.Γ _ _).mapIso ((s)^*[_].mapIso ((ProEtale.AdicSheaf.forget _).mapIso
      ((Endofunctor.IsoAlgebra.forget _).mapIso (homologySheafWeilRealizationIso k ℓ X L i))) ≪≫
        ((ProEtale.upperStarComp _ s X.hom.geometricFiberProj).app _).symm)
  exact h₁.trans (WeilCoefficients.linearEquivOfIso e).finrank_eq

/-- Isomorphic complexes have the same stalk dimensions. -/
theorem stalkDimension_congr {K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧} (e : K ≅ K')
    (i : ℤ) (z : X.left.finitePoints) :
    stalkDimension k ℓ X K i z = stalkDimension k ℓ X K' i z :=
  (stalkLinearEquivOfIso
    ((WeilComplex.homologySheaf i).mapIso ((weilRealization k ℓ X).mapIso e)) z).finrank_eq

/-- Isomorphic complexes have the same signed stalk ranks. -/
theorem stalkRank_congr {K K' : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧} (e : K ≅ K')
    (z : X.left.finitePoints) : stalkRank k ℓ X K z = stalkRank k ℓ X K' z := by
  simp only [stalkRank, stalkDimension_congr k ℓ X e]

end Realization

section RestrictBase

variable (k : Type u) [Field k] (k₁ : Type u) [Field k₁] [Algebra k k₁]

/-- A scheme `V` over `k₁` regarded as a scheme over `k`, through `Spec k₁ ⟶ Spec k`. -/
def restrictBase (V : Over (Spec (.of k₁))) : Over (Spec (.of k)) :=
  Over.mk (V.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)))

variable (V : Over (Spec (.of k₁)))

instance [Module.Finite k k₁] [LocallyOfFiniteType V.hom] :
    LocallyOfFiniteType (restrictBase k k₁ V).hom := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change (algebraMap k k₁).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  exact inferInstanceAs (LocallyOfFiniteType (V.hom ≫ _))

instance [QuasiCompact V.hom] : QuasiCompact (restrictBase k k₁ V).hom :=
  inferInstanceAs (QuasiCompact (V.hom ≫ _))

instance [IsSeparated V.hom] : IsSeparated (restrictBase k k₁ V).hom :=
  inferInstanceAs (IsSeparated (V.hom ≫ _))

variable [Fintype k] [Fintype k₁] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar k₁ ≠ ℓ)] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

/-- The stalk dimensions of a complex on a scheme `V` over a finite extension `k₁` of `k` do not
depend on whether `V` is regarded over `k₁` or over `k`: a geometric point over `k₁` is, after
identifying the algebraic closures of `k₁` and `k` over `k`, a geometric point over `k`. -/
theorem stalkDimension_restrictBase (L : Dᵇc(V.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ)
    (v : V.left.finitePoints) :
    stalkDimension k ℓ (restrictBase k k₁ V) L i v = stalkDimension k₁ ℓ V L i v := by
  let s' := V.hom.geometricFiberPointOfFinitePoint v
  have hs' := V.hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base v
  let τ := algebraicClosureAlgEquiv k k₁
  let φ : Spec (.of (AlgebraicClosure k)) ≅ Spec (.of (AlgebraicClosure k₁)) :=
    Scheme.Spec.mapIso τ.toRingEquiv.toCommRingCatIso.op
  have hφ : φ.hom = Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) := rfl
  let t := φ.hom ≫ s' ≫ V.hom.geometricFiberProj
  have hs'₁ : s' ≫ V.hom.geometricFiberToAlgebraicClosure = 𝟙 _ := by
    simp only [s', Scheme.Hom.geometricFiberPointOfFinitePoint,
      Scheme.Hom.geometricFiberPoint_comp_geometricFiberToAlgebraicClosure]
  have h : t ≫ (restrictBase k k₁ V).hom = 𝟙 _ ≫ (Scheme.specAlgebraicClosure k).hom := by
    change φ.hom ≫ s' ≫ V.hom.geometricFiberProj ≫ V.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k₁)) = _
    rw [V.hom.geometricFiber_condition_assoc, reassoc_of% hs'₁, Category.id_comp, hφ]
    simp only [Scheme.specAlgebraicClosure, Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply]
    exact τ.commutes x
  let s : Spec (.of (AlgebraicClosure k)) ⟶ (restrictBase k k₁ V).hom.geometricFiber :=
    pullback.lift t (𝟙 _) h
  have hst : s ≫ (restrictBase k k₁ V).hom.geometricFiberProj = φ.hom ≫ s' ≫
      V.hom.geometricFiberProj :=
    pullback.lift_fst _ _ _
  have hs : (s ≫ (restrictBase k k₁ V).hom.geometricFiberProj).base
      (IsLocalRing.closedPoint (AlgebraicClosure k)) = v.1 := by
    have hp : ∀ p : Spec (.of (AlgebraicClosure k₁)), (s' ≫ V.hom.geometricFiberProj) p = v.1 :=
      fun p ↦ by
        rw [Subsingleton.elim p (IsLocalRing.closedPoint (AlgebraicClosure k₁))]
        exact hs'
    rw [hst]
    exact hp (φ.hom (IsLocalRing.closedPoint (AlgebraicClosure k)))
  rw [stalkDimension_eq_geometricStalkDimension k ℓ (restrictBase k k₁ V) L i v s hs,
    stalkDimension_eq_geometricStalkDimension k₁ ℓ V L i v s' hs', hst]
  exact geometricStalkDimension_iso_comp _ φ _

end RestrictBase

section UpperStar

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The stalk dimensions of the pullback `f^*L` along a morphism `f : Y ⟶ X` of schemes over `k`
at a closed point `y` are those of `L` at `f(y)`: `(𝓗ⁱ f^*L)_ȳ = (f^* 𝓗ⁱL)_ȳ = (𝓗ⁱL)_{f(ȳ)}`. -/
theorem stalkDimension_upperStar (f : Y ⟶ X) (L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (i : ℤ) (y : Y.left.finitePoints) (x : X.left.finitePoints) (hxy : f.left.base y.1 = x.1) :
    stalkDimension k ℓ Y
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj L) i y =
      stalkDimension k ℓ X L i x := by
  let W := (weilRealization k ℓ X).obj L
  exact (stalkLinearEquivOfIso ((WeilComplex.homologySheaf i).mapIso
    ((weilRealizationUpperStarIso ℓ f).app L) ≪≫
      WeilComplex.homologySheafUpperStarIso f.left i W) y).finrank_eq.trans
    (finrank_stalk_upperStar f.left ((WeilComplex.homologySheaf i).obj W) y x hxy)

end UpperStar

section BaseChange

variable (k : Type u) [Field k] [Fintype k] (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {X₁ : Over (Spec (.of k₁))} [LocallyOfFiniteType X₁.hom] [QuasiCompact X₁.hom]
  [IsSeparated X₁.hom]

/-- **Stalk dimensions under a finite extension of the base field.** For a finite extension
`k₁` of `k`, a scheme `X₁` over `k₁` with a morphism `g : X₁ ⟶ X` over `Spec k₁ ⟶ Spec k`
(for instance the projection of the base change `X₁ = X ⊗_k k₁`), and a closed point `z₁` of
`X₁` over the closed point `z` of `X`, the stalk dimensions of the pullback `g^*L` at `z₁`
computed over `k₁` are those of `L` at `z` computed over `k`. -/
theorem stalkDimension_schemeUpperStar (g : X₁.left ⟶ X.left)
    (hg : g ≫ X.hom = X₁.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)))
    (L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (z₁ : X₁.left.finitePoints)
    (z : X.left.finitePoints) (hz : g.base z₁.1 = z.1) :
    stalkDimension k₁ ℓ X₁ ((schemeUpperStar ℓ g).obj L) i z₁ = stalkDimension k ℓ X L i z := by
  rw [← stalkDimension_restrictBase k k₁ X₁ ℓ]
  exact stalkDimension_upperStar ℓ (Over.homMk g hg : restrictBase k k₁ X₁ ⟶ X) L i z₁ z hz

/-- The signed stalk ranks under a finite extension of the base field
(`stalkDimension_schemeUpperStar`): `r_{z₁}(g^*L) = r_z(L)`. -/
theorem stalkRank_schemeUpperStar (g : X₁.left ⟶ X.left)
    (hg : g ≫ X.hom = X₁.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)))
    (L : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (z₁ : X₁.left.finitePoints)
    (z : X.left.finitePoints) (hz : g.base z₁.1 = z.1) :
    stalkRank k₁ ℓ X₁ ((schemeUpperStar ℓ g).obj L) z₁ = stalkRank k ℓ X L z := by
  simp only [stalkRank, stalkDimension_schemeUpperStar k k₁ ℓ g hg L _ z₁ z hz]

end BaseChange

end Langlands.Henniart.Laumon
