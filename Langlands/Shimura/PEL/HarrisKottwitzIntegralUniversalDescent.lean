import Langlands.AlgebraicGeometry.ConnectedCoproductFactorization
import Langlands.Shimura.PEL.HarrisKottwitzIntegralQuotientRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzTameLeveledDescent

/-! # Descent of the coarse universal class to the normal-level quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.Shimura.PEL
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    (r : IntegralRepresentation Dat P hAway compatibility U)
    (hle : U.subgroup ≤ W.subgroup) [(U.subgroup.subgroupOf W.subgroup).Normal]
    (hW : TameLevelSufficientlySmall D p W)
    (Q : (r.residualDeckAction hle hW).EffectiveQuotient)
    [IsLocallyNoetherian Q.scheme]

open PrimeLocalBases (component componentInclusion componentMap_componentInclusion)
open WithAwayLevel (connectedClassTowerPullback connectedClassTowerPullback_comp
  classTowerPullback classTowerPullback_app_eq)

local notation "Tests" => PrimeLocalBases K p
local notation "F" => integralLevelFunctor Dat P hAway compatibility W
local notation "B" => r.quotientBase hle hW Q
local notation "π" => r.quotientProjection hle hW Q
private abbrev connectedClass (X : Tests) [ConnectedSpace X.obj.left] :=
  (WithAwayLevel.connectedClassTower (Dat := Dat) (P := P) (s := X.obj.hom)
    (hAway := hAway) (compatibility := compatibility)).obj W
local notation "CC" X:arg => connectedClass (Dat := Dat) (P := P) (hAway := hAway)
  (compatibility := compatibility) (W := W) X
local notation "cpull" f:arg => NatTrans.app (connectedClassTowerPullback Dat P hAway compatibility f) W

local instance quotientComponentConnected (d : _root_.ConnectedComponents (B).obj.left) :
    ConnectedSpace (component (B) d).obj.left :=
  componentSchemeConnected Q.scheme d

local instance quotientComponentLocallyNoetherian (d : _root_.ConnectedComponents (B).obj.left) :
    IsLocallyNoetherian (component (B) d).obj.left :=
  componentSchemeLocallyNoetherian Q.scheme d

include hW in
private theorem connectedPull_injective {X Y : Tests} [ConnectedSpace X.obj.left]
    [ConnectedSpace Y.obj.left] (f : Y ⟶ X) [Etale f.hom.left] [Surjective f.hom.left] :
    Function.Injective (cpull f) := by
  intro u v huv
  induction u using Quotient.inductionOn with
  | h x =>
    induction v using Quotient.inductionOn with
    | h y =>
      have he : Quotient.mk _ (x.pullbackOver f.hom.left (Over.w f.hom)) =
          Quotient.mk _ (y.pullbackOver f.hom.left (Over.w f.hom)) := huv
      obtain ⟨e⟩ := Quotient.exact he
      exact Quotient.sound ⟨WithAwayLevel.Iso.descend (Over.w f.hom) hW e⟩

omit [IsTotallyComplex K] in
private theorem exists_componentCover {X Y : Tests} (f : Y ⟶ X)
    [IsFinite f.hom.left] [Etale f.hom.left] [Surjective f.hom.left]
    (d : _root_.ConnectedComponents X.obj.left) :
    ∃ (c : _root_.ConnectedComponents Y.obj.left) (hcd : componentMap f.hom.left c = d),
      let g := PrimeLocalBases.componentHomTo f c d hcd
      IsFinite g.hom.left ∧ Etale g.hom.left ∧ Surjective g.hom.left := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨w, hw⟩ := f.hom.left.surjective z
  let c : _root_.ConnectedComponents Y.obj.left := .mk w
  let d : _root_.ConnectedComponents X.obj.left := .mk z
  have hcd : componentMap f.hom.left c = d :=
    (componentMap_mk f.hom.left w).trans (congrArg ConnectedComponents.mk hw)
  let g := PrimeLocalBases.componentHomTo f c d hcd
  have hg : g.hom.left ≫ componentι X.obj.left d = componentι Y.obj.left c ≫ f.hom.left :=
    componentHomTo_ι f.hom.left c d hcd
  have : IsClosedImmersion (componentι X.obj.left d) :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι, componentOpen_mk]
      exact isClosed_connectedComponent)
  have : IsClosedImmersion (componentι Y.obj.left c) :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι, componentOpen_mk]
      exact isClosed_connectedComponent)
  have hf : IsFinite g.hom.left := by
    have : IsFinite (g.hom.left ≫ componentι X.obj.left d) := by rw [hg]; infer_instance
    exact IsFinite.of_comp g.hom.left (componentι X.obj.left d)
  have he : Etale g.hom.left := by
    have : Etale (g.hom.left ≫ componentι X.obj.left d) := by rw [hg]; infer_instance
    exact Etale.of_comp g.hom.left (componentι X.obj.left d)
  let : IsFinite g.hom.left := hf
  let : Etale g.hom.left := he
  have hcl : IsClopen (Set.range g.hom.left) :=
    ⟨g.hom.left.isClosedMap.isClosed_range, g.hom.left.isOpenMap.isOpen_range⟩
  exact ⟨c, hcd, hf, he, ⟨Set.range_eq_univ.mp (hcl.eq_univ (Set.range_nonempty g.hom.left))⟩⟩

omit [IsLocallyNoetherian Q.scheme] in
/-- On a connected test, two points with the same quotient image differ by a deck
translation, and their coarse classes agree. -/
theorem coarsePointClass_eq_of_image_eq {T : Tests} [ConnectedSpace T.obj.left]
    (a b : T ⟶ r.scheme) (hab : a.hom.left ≫ Q.map = b.hom.left ≫ Q.map) :
    r.coarsePointClass hle a = r.coarsePointClass hle b := by
  let A := r.residualDeckAction hle hW
  let z : T.obj.left ⟶ A.relationScheme := Q.isPullback.lift a.hom.left b.hom.left hab
  have ha : z ≫ A.target = a.hom.left := Q.isPullback.lift_fst _ _ _
  have hb : z ≫ A.source = b.hom.left := Q.isPullback.lift_snd _ _ _
  obtain ⟨g, f, hz⟩ := connectedHom_factor_coproduct (fun _ : TameResidualGroup U W => r.scheme.obj.left) z
  have hf : f = b.hom.left := by
    rw [← hz, Category.assoc, FiniteFreeSchemeAction.ι_source, Category.comp_id] at hb
    exact hb
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have hd : b ≫ r.normalDeckMap hle g⁻¹ = a := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    rw [← hz, Category.assoc, FiniteFreeSchemeAction.ι_target, hf] at ha
    exact (congrArg (b.hom.left ≫ ·) (r.residualDeckAction_mk hle hW g)).symm.trans ha
  rw [← hd]
  exact r.normalDeckMap_forget_class hle g⁻¹ b

private theorem pull_component_class {X T : Tests} [ConnectedSpace T.obj.left]
    {c : _root_.ConnectedComponents X.obj.left} (a : T ⟶ component X c)
    (v : (F).obj (op X)) (d : _root_.ConnectedComponents T.obj.left) :
    (classTowerPullback Dat P hAway compatibility (a ≫ componentInclusion X c)).app W v d =
      (cpull (componentInclusion T d)) ((cpull a) (v c)) := by
  let i := componentInclusion X c
  let j := componentInclusion T d
  have hcd : componentMap (a ≫ i).hom.left d = c :=
    (componentMap_comp a.hom.left i.hom.left d).trans
      (componentMap_componentInclusion X c (componentMap a.hom.left d))
  have he : PrimeLocalBases.componentHomTo (a ≫ i) d c hcd = j ≫ a := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (componentHomTo_unique (a ≫ i).hom.left d c hcd (j ≫ a).hom.left
      (Category.assoc j.hom.left a.hom.left i.hom.left)).symm
  rw [classTowerPullback_app_eq Dat P hAway compatibility _ W v d c hcd, he,
    ← connectedClassTowerPullback_comp Dat P hAway compatibility a j]
  rfl

private theorem connectedPull_eq_of_quotient_image_eq {T : Tests} [ConnectedSpace T.obj.left]
    {c d : _root_.ConnectedComponents r.scheme.obj.left} (a : T ⟶ component r.scheme c)
    (b : T ⟶ component r.scheme d)
    (hab : (a ≫ componentInclusion r.scheme c) ≫ π = (b ≫ componentInclusion r.scheme d) ≫ π) :
    (cpull a) (r.coarsePointClass hle (𝟙 r.scheme) c) =
      (cpull b) (r.coarsePointClass hle (𝟙 r.scheme) d) := by
  let d₀ := ConnectedComponents.mk (Classical.arbitrary T.obj.left)
  let j := componentInclusion T d₀
  let : IsIso j.hom.left := by
    change IsIso (componentι T.obj.left d₀)
    rw [← componentInclusionIso_hom]
    infer_instance
  apply connectedPull_injective hW j
  have he := r.coarsePointClass_eq_of_image_eq hle hW Q
    (a ≫ componentInclusion r.scheme c) (b ≫ componentInclusion r.scheme d)
    (congrArg (fun f : T ⟶ B => f.hom.left) hab)
  have he' := congrFun he d₀
  have hc := r.coarsePointClass_comp hle (a ≫ componentInclusion r.scheme c) (𝟙 r.scheme)
  have hd := r.coarsePointClass_comp hle (b ≫ componentInclusion r.scheme d) (𝟙 r.scheme)
  rw [Category.comp_id] at hc hd
  rw [hc, hd] at he'
  let u := r.coarsePointClass hle (𝟙 r.scheme)
  change (classTowerPullback Dat P hAway compatibility (a ≫ componentInclusion r.scheme c)).app W u d₀ =
    (classTowerPullback Dat P hAway compatibility (b ≫ componentInclusion r.scheme d)).app W u d₀ at he'
  rw [pull_component_class a u d₀, pull_component_class b u d₀] at he'
  exact he'

omit [IsTotallyComplex K] in
private theorem component_square {X Y : Tests} (f : Y ⟶ X)
    {c : _root_.ConnectedComponents Y.obj.left} {d : _root_.ConnectedComponents X.obj.left}
    (hcd : componentMap f.hom.left c = d) :
    PrimeLocalBases.componentHomTo f c d hcd ≫ componentInclusion X d =
      componentInclusion Y c ≫ f := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact componentHomTo_ι f.hom.left c d hcd

private theorem connectedPull_comp_apply {X Y Z : Tests} [ConnectedSpace X.obj.left]
    [ConnectedSpace Y.obj.left] [ConnectedSpace Z.obj.left] (f : Y ⟶ X) (g : Z ⟶ Y)
    (z : CC X) : (cpull (g ≫ f)) z = (cpull g) ((cpull f) z) := by
  rw [← connectedClassTowerPullback_comp Dat P hAway compatibility f g]
  rfl

variable (hstable : ∀ g ∈ U.subgroup, ∀ v : Global.PrimeToFiniteAdeles p ⊗[ℚ] A,
  tameRegular (D := D) (p := p) g v ∈ Dat.awayReferenceLattice ↔ v ∈ Dat.awayReferenceLattice)

include hstable in
private theorem exists_descendedComponent {d : _root_.ConnectedComponents (B).obj.left}
    {c : _root_.ConnectedComponents r.scheme.obj.left}
    (hcd : componentMap (π).hom.left c = d)
    [IsFinite (PrimeLocalBases.componentHomTo (π) c d hcd).hom.left]
    [Etale (PrimeLocalBases.componentHomTo (π) c d hcd).hom.left]
    [Surjective (PrimeLocalBases.componentHomTo (π) c d hcd).hom.left] :
    ∃ z : CC (component (B) d), (cpull (PrimeLocalBases.componentHomTo (π) c d hcd)) z =
      r.coarsePointClass hle (𝟙 r.scheme) c := by
  let g := PrimeLocalBases.componentHomTo (π) c d hcd
  let u := r.coarsePointClass hle (𝟙 r.scheme) c
  let x := Quotient.out u
  have hx : Quotient.mk _ x = u := Quotient.out_eq u
  have hcov : x.ConnectedOverlapCompatible (Over.w g.hom) := by
    intro T _ _ a b hab
    let C₀ := component r.scheme c
    let V₀ : Tests := ⟨Over.mk (a ≫ C₀.obj.hom), inferInstanceAs (IsLocallyNoetherian T)⟩
    let : ConnectedSpace V₀.obj.left := inferInstanceAs (ConnectedSpace T)
    let a₀ : V₀ ⟶ C₀ := ObjectProperty.homMk (Over.homMk a rfl)
    let b₀ : V₀ ⟶ C₀ := ObjectProperty.homMk (Over.homMk b (by
      change b ≫ C₀.obj.hom = a ≫ C₀.obj.hom
      rw [← Over.w g.hom, ← Category.assoc, ← Category.assoc, hab]))
    have h₀ : a₀ ≫ g = b₀ ≫ g := by
      apply ObjectProperty.hom_ext
      exact Over.OverMorphism.ext hab
    have h₁ : (a₀ ≫ componentInclusion r.scheme c) ≫ π =
        (b₀ ≫ componentInclusion r.scheme c) ≫ π := by
      rw [Category.assoc, Category.assoc, ← component_square (π) hcd,
        ← Category.assoc, ← Category.assoc, h₀]
    have hh := r.connectedPull_eq_of_quotient_image_eq hle hW Q a₀ b₀ h₁
    change (cpull a₀) u = (cpull b₀) u at hh
    rw [← hx] at hh
    exact Quotient.exact hh
  obtain ⟨M⟩ := nonempty_tameInvariantModel x (U := U) hstable
  obtain ⟨pol⟩ := M.nonempty_rayPolarization
  obtain ⟨y, hy⟩ := M.exists_leveledDescent (Over.w g.hom) hcov hW pol
  exact ⟨Quotient.mk _ y, (Quotient.sound hy).trans hx⟩

include hstable in
/-- The coarse class of the fine universal point descends to the normal-level quotient.
One connected cover per quotient component gives a class there, and comparison on
the common finite étale pullback verifies its agreement with every fine component. -/
theorem exists_descendedUniversalClass :
    ∃ z : (F).obj (op (B)), (F).map (π).op z = r.coarsePointClass hle (𝟙 r.scheme) := by
  classical
  let : IsFinite (π).hom.left := Q.finite
  let : Etale (π).hom.left := Q.etale
  let : Surjective (π).hom.left := Q.surjective
  have each (d : _root_.ConnectedComponents (B).obj.left) :
      ∃ (c : _root_.ConnectedComponents r.scheme.obj.left)
        (hcd : componentMap (π).hom.left c = d) (z : CC (component (B) d)),
        let g := PrimeLocalBases.componentHomTo (π) c d hcd
        IsFinite g.hom.left ∧ Etale g.hom.left ∧ Surjective g.hom.left ∧
          (cpull g) z = r.coarsePointClass hle (𝟙 r.scheme) c := by
    obtain ⟨c, hcd, hf, he, hs⟩ := exists_componentCover (π) d
    let g := PrimeLocalBases.componentHomTo (π) c d hcd
    let : IsFinite g.hom.left := hf
    let : Etale g.hom.left := he
    let : Surjective g.hom.left := hs
    obtain ⟨z, hz⟩ := r.exists_descendedComponent hle hW Q hstable hcd
    exact ⟨c, hcd, z, hf, he, hs, hz⟩
  choose c hc z hf he hs hz using each
  refine ⟨z, ?_⟩
  funext c₀
  let d := componentMap (π).hom.left c₀
  let g := PrimeLocalBases.componentHomTo (π) (c d) d (hc d)
  let g₀ := PrimeLocalBases.componentHomTo (π) c₀ d rfl
  let : IsFinite g.hom.left := hf d
  let : Etale g.hom.left := he d
  let : Surjective g.hom.left := hs d
  let b₀ := pullback.snd g.hom.left g₀.hom.left
  let a₀ := pullback.fst g.hom.left g₀.hom.left
  let C₀ := component r.scheme c₀
  let C₁ := component r.scheme (c d)
  let T : Tests := ⟨Over.mk (b₀ ≫ C₀.obj.hom), LocallyOfFiniteType.isLocallyNoetherian b₀⟩
  let b : T ⟶ C₀ := ObjectProperty.homMk (Over.homMk b₀ rfl)
  let a : T ⟶ C₁ := ObjectProperty.homMk (Over.homMk a₀ (by
    change a₀ ≫ C₁.obj.hom = b₀ ≫ C₀.obj.hom
    rw [← Over.w g.hom, ← Over.w g₀.hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (component (B) d).obj.hom) pullback.condition))
  have hab : a ≫ g = b ≫ g₀ := by
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext pullback.condition
  let : IsFinite b.hom.left := inferInstanceAs (IsFinite (pullback.snd g.hom.left g₀.hom.left))
  let : Etale b.hom.left := inferInstanceAs (Etale (pullback.snd g.hom.left g₀.hom.left))
  let : Surjective b.hom.left := inferInstanceAs (Surjective (pullback.snd g.hom.left g₀.hom.left))
  let c₀' := _root_.ConnectedComponents.mk (Classical.arbitrary C₀.obj.left)
  obtain ⟨t, htc, _, het, hst⟩ := exists_componentCover b c₀'
  let b' := PrimeLocalBases.componentHomTo b t c₀' htc
  let : ConnectedSpace (component T t).obj.left := PrimeLocalBases.componentConnected T t
  let j := componentInclusion T t
  let b₁ := j ≫ b
  let a₁ := j ≫ a
  have hb₁ : b' ≫ componentInclusion C₀ c₀' = b₁ := component_square b htc
  let : IsIso (componentInclusion C₀ c₀').hom.left := by
    change IsIso (componentι C₀.obj.left c₀')
    rw [← componentInclusionIso_hom]
    infer_instance
  let : Etale b'.hom.left := het
  let : Surjective b'.hom.left := hst
  let : Etale b₁.hom.left := by
    rw [← hb₁]
    change Etale (b'.hom.left ≫ (componentInclusion C₀ c₀').hom.left)
    infer_instance
  let : Surjective b₁.hom.left := by
    rw [← hb₁]
    change Surjective (b'.hom.left ≫ (componentInclusion C₀ c₀').hom.left)
    infer_instance
  have hsq : a₁ ≫ g = b₁ ≫ g₀ := by simp only [a₁, b₁, Category.assoc, hab]
  have himg : (a₁ ≫ componentInclusion r.scheme (c d)) ≫ π =
      (b₁ ≫ componentInclusion r.scheme c₀) ≫ π := by
    have h₁ := component_square (π) (hc d)
    have h₂ := component_square (π) (show componentMap (π).hom.left c₀ = d from rfl)
    calc
      _ = (a₁ ≫ g) ≫ componentInclusion (B) d := by
        simpa only [Category.assoc] using congrArg (fun f => a₁ ≫ f) h₁.symm
      _ = (b₁ ≫ g₀) ≫ componentInclusion (B) d :=
        congrArg (fun f => f ≫ componentInclusion (B) d) hsq
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun f => b₁ ≫ f) h₂
  change (classTowerPullback Dat P hAway compatibility (π)).app W z c₀ = _
  rw [classTowerPullback_app_eq Dat P hAway compatibility (π) W z c₀ d rfl]
  change (cpull g₀) (z d) = _
  apply connectedPull_injective hW b₁
  calc
    (cpull b₁) ((cpull g₀) (z d)) = (cpull (b₁ ≫ g₀)) (z d) :=
      (connectedPull_comp_apply g₀ b₁ (z d)).symm
    _ = (cpull (a₁ ≫ g)) (z d) := by rw [hsq]
    _ = (cpull a₁) ((cpull g) (z d)) := connectedPull_comp_apply g a₁ (z d)
    _ = (cpull a₁) (r.coarsePointClass hle (𝟙 r.scheme) (c d)) :=
      congrArg (cpull a₁) (hz d)
    _ = (cpull b₁) (r.coarsePointClass hle (𝟙 r.scheme) c₀) :=
      r.connectedPull_eq_of_quotient_image_eq hle hW Q a₁ b₁ himg

#print axioms connectedPull_injective
#print axioms exists_componentCover
#print axioms coarsePointClass_eq_of_image_eq
#print axioms pull_component_class
#print axioms connectedPull_eq_of_quotient_image_eq
#print axioms component_square
#print axioms connectedPull_comp_apply
#print axioms exists_descendedComponent
#print axioms exists_descendedUniversalClass

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
