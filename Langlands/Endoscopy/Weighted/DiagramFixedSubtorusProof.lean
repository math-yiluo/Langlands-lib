import Langlands.Endoscopy.Weighted.DiagramFixedSubtorus
import Langlands.Endoscopy.Weighted.IntegralFixedProof
import Langlands.Endoscopy.Weighted.PrimeToFixedProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.IntegralModel.SchematicClosure
import Langlands.GroupScheme.IntegralModel.GenericCommutativity
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality
import Langlands.GroupScheme.Torus.CommutativeReductive
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Torus.RelativeMultiplicativeTypeCentralizerReductive
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.ReductiveSolvableTorus
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.TorusSplitPartTransfer
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.FiniteOrderFixedComponentReduction
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.Endoscopy.Weighted.DiagramCentralizerModelsProof
import Langlands.Endoscopy.Weighted.DiagramEpsilonTorusProof
import Batteries.Tactic.OpenPrivate

/-! # Proof: the neutral fixed torus in an unramified diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois.Separable
open FixedLeviCentralizerProof CentralizerModelReduction

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DiagramFixedSubtorusProof

section Field

variable {k : Type u} [Field k]

/-- An automorphism intertwined with one of order dividing `m` through a monomorphism has
order dividing `m`. -/
theorem aut_pow_eq_one {S G : GroupScheme (Spec (CommRingCat.of k))} (s : S ⟶ G)
    [Mono s.hom.hom] {α : Aut G} {β : Aut S} (h : s ≫ α.asIso.hom = β.asIso.hom ≫ s)
    {m : ℕ} (hm : α ^ m = 1) : β ^ m = 1 := by
  have hpow := aut_pow_comm s β α h m
  rw [hm] at hpow
  apply Aut.ext
  apply Iso.ext
  apply cancel_mono_hom s
  rw [← hpow]
  change s ≫ 𝟙 G = 𝟙 S ≫ s
  rw [Category.comp_id, Category.id_comp]

/-- A homomorphism fixed by an endomorphism has its image in the fixed subgroup functor. -/
theorem range_le_endomorphismFixedSubgroup {S : Scheme.{u}} {G K : GroupScheme S}
    (e : G ⟶ G) (g : K ⟶ G) (hg : g ≫ e = g) :
    SubgroupFunctor.range g ≤ endomorphismFixedSubgroup e := by
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  change (y ≫ g.hom.hom) ≫ e.hom.hom = y ≫ g.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, hg]

/-- Let `w : W ⟶ S` be the neutral fixed group of `β` in a torus `S ⟶ G` that is
intertwined with `α`, and let `a : W ⟶ D` be a factorization through the neutral fixed
group of `α`. If `S` represents the centralizer of `W` in `G`, then `a` is a maximal
torus of `D`. -/
theorem isMaximalTorus_lift {G D : GroupScheme (Spec (CommRingCat.of k))}
    {S W : CommGroupScheme (Spec (CommRingCat.of k))} {α : Aut G} {β : Aut S.toGrp}
    {i : D ⟶ G} (hi : IsConnectedFixed α i) (hicl : IsClosedSubgroup i)
    {s : S.toGrp ⟶ G} (hs : IsClosedSubgroup s) (hsβ : s ≫ α.asIso.hom = β.asIso.hom ≫ s)
    {w : W.toGrp ⟶ S.toGrp} (hw : IsConnectedFixed β w) (hwcl : IsClosedSubgroup w)
    (hW : IsTorus W.toGrp) {a : W.toGrp ⟶ D} (ha : a ≫ i = w ≫ s)
    (hc : (torusCentralizer (w ≫ s)).IsRepresentedBy s) : IsMaximalTorus a := by
  have : Mono s.hom.hom := hs.mono_overHom
  have : Mono w.hom.hom := hwcl.mono_overHom
  have : Mono i.hom.hom := hicl.mono_overHom
  refine ⟨hW, IsClosedSubgroup.of_comp hicl (ha ▸ hwcl.comp hs), fun T' i' f hT' hi' hf => ?_⟩
  have : Mono i'.hom.hom := hi'.mono_overHom
  have : ConnectedSpace T'.toGrp.X.left := hT'.connectedSpace
  have hle : SubgroupFunctor.range (i' ≫ i) ≤ torusCentralizer (w ≫ s) :=
    range_le_torusCentralizer_of_factor (w ≫ s) (i' ≫ i) f (by rw [← Category.assoc, hf, ha])
  let g := hc.liftOfLE (i' ≫ i) hle
  have hg : g ≫ s = i' ≫ i := hc.liftOfLE_comp _ _
  have hgβ : g ≫ β.asIso.hom = g := by
    apply cancel_mono_hom s
    rw [Category.assoc, ← hsβ, ← Category.assoc, hg, Category.assoc,
      comp_hom_eq_of_isConnectedFixed hi]
  obtain ⟨h, hh⟩ := exists_lift_of_isConnectedFixed hw g hgβ
  refine ⟨⟨h, ?_, ?_⟩⟩
  · apply cancel_mono_hom w
    apply cancel_mono_hom s
    simp only [Category.assoc, Category.id_comp, reassoc_of% hh, hg]
    rw [← Category.assoc, hf, ha]
  · apply cancel_mono_hom i'
    apply cancel_mono_hom i
    simp only [Category.assoc, Category.id_comp, reassoc_of% hf]
    rw [ha, ← Category.assoc, hh, hg]

end Field

/-- If the torus `S ⟶ G` has a regular direction fixed by `β`, then `S` represents the
centralizer in `G` of the neutral fixed group `W` of `β`. -/
theorem centralizer_isRepresentedBy {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {S W : CommGroupScheme (Spec (CommRingCat.of F))}
    (s : S.toGrp ⟶ G) [Mono s.hom.hom] (β : Aut S.toGrp) (w : W.toGrp ⟶ S.toGrp)
    (hw : IsConnectedFixed β w) (hdir : HasFixedRegularDirection s β) :
    (torusCentralizer (w ≫ s)).IsRepresentedBy s := by
  obtain ⟨ν, hνfix, hνrep⟩ := hdir
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F (SeparableClosure F)
  obtain ⟨-, C, fC, j, hrep, hj, hjf⟩ := hw
  have : IsOpenImmersion j.hom.hom.left := hj
  have hrepK := hrep.baseChange (algebraBaseMap F (SeparableClosure F))
  rw [FiniteOrderFixedComponent.endomorphismFixedSubgroup_baseChange] at hrepK
  let ν₁ := hrepK.liftOfLE (CommGroupScheme.groupHom ν)
    (range_le_endomorphismFixedSubgroup _ _ hνfix)
  have hν₁ : ν₁ ≫ (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map fC =
      CommGroupScheme.groupHom ν :=
    hrepK.liftOfLE_comp _ _
  have : IsOpenImmersion
      ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map j).hom.hom.left :=
    isOpenImmersion_baseChange_map _ j
  have : ConnectedSpace (Gm (Spec (CommRingCat.of (SeparableClosure F)))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  obtain ⟨ν', hν'⟩ := exists_lift_of_isOpenImmersion
    ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map j) ν₁
  have hν'w : ν' ≫ (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map w =
      CommGroupScheme.groupHom ν := by
    rw [← hjf, Functor.map_comp, ← Category.assoc, hν', hν₁]
  refine ⟨inferInstance, le_antisymm (range_le_torusCentralizer_of_factor (w ≫ s) s w rfl) ?_⟩
  rw [← SubgroupFunctor.baseChange_le_range_iff (algebraBaseMap F (SeparableClosure F)) s,
    ← torusCentralizer_baseChange, ← SubgroupFunctor.range_baseChangeHom, hνrep.2]
  refine torusCentralizer_le_of_factor
    (A := (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj W) _ _ ν' ?_
  rw [Functor.map_comp, ← Category.assoc, hν'w]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The inverse of an invertible model morphism extending an automorphism extends the
inverse automorphism. -/
def homInv {G : GroupScheme (Spec (CommRingCat.of F))} {M : LocalFieldIntegralModel F G}
    {α : Aut G} (f : M.Hom M α.asIso.hom) [IsIso f.hom] : M.Hom M α.asIso.inv where
  hom := inv f.hom
  generic_comm := by
    rw [Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, f.generic_comm,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An automorphism of a closed submodel's generic group intertwined with an automorphism
extending to the ambient model extends to an automorphism of the submodel. -/
theorem exists_isIso_hom {G S : GroupScheme (Spec (CommRingCat.of F))} {s : S ⟶ G}
    {P : LocalFieldIntegralModel F S} {M : LocalFieldIntegralModel F G}
    (e : P.Hom M s) (he : IsClosedSubgroup e.hom) {α : Aut G} {β : Aut S}
    (h : s ≫ α.asIso.hom = β.asIso.hom ≫ s) (f : M.Hom M α.asIso.hom) (hf : IsIso f.hom) :
    ∃ g : P.Hom P β.asIso.hom, IsIso g.hom := by
  have : IsClosedImmersion e.hom.hom.hom.left := he
  have hinv : s ≫ α.asIso.inv = β.asIso.inv ≫ s := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  obtain ⟨g⟩ := exists_hom_of_isClosedImmersion e β.asIso.hom (h ▸ e.comp f)
  obtain ⟨g'⟩ := exists_hom_of_isClosedImmersion e β.asIso.inv (hinv ▸ e.comp (homInv f))
  exact ⟨g, (IntegralModel.Iso.ofHoms (f := β.asIso) g g').iso.isIso_hom⟩

open private Langlands.Endoscopy.Weighted.DiagramCentralizerModels.intersected Langlands.Endoscopy.Weighted.DiagramCentralizerModels.closed_lift from
  Langlands.Endoscopy.Weighted.DiagramCentralizerModelsProof

open private Langlands.Endoscopy.Weighted.DiagramEpsilonTorus.split_unramified from
  Langlands.Endoscopy.Weighted.DiagramEpsilonTorusProof

/-- A closed map of models gives both intersection identities. -/
theorem intersected [CharZero F] {D G : GroupScheme (Spec (CommRingCat.of F))} {i : D ⟶ G}
    {N : LocalFieldIntegralModel F D} {M : LocalFieldIntegralModel F G}
    (hN : IsReductive N.group) (e : N.Hom M i) (he : IsClosedSubgroup e.hom) :
    IsIntersectedModel i N M :=
  Langlands.Endoscopy.Weighted.DiagramCentralizerModels.intersected hN e he

/-- Factor a closed map into the ambient model through a closed submodel when the
factorization is given on the generic fibre. -/
theorem closed_lift {D G L : GroupScheme (Spec (CommRingCat.of F))}
    {i : D ⟶ G} {f : L ⟶ D} {g : L ⟶ G} {N : LocalFieldIntegralModel F L}
    {R : LocalFieldIntegralModel F D} {M : LocalFieldIntegralModel F G}
    (a : R.Hom M i) (ha : IsClosedSubgroup a.hom)
    (b : N.Hom M g) (hb : IsClosedSubgroup b.hom) (hf : f ≫ i = g) :
    ∃ c : N.Hom R f, IsClosedSubgroup c.hom :=
  Langlands.Endoscopy.Weighted.DiagramCentralizerModels.closed_lift a ha b hb hf

/-- A commutative group with a reductive model splits over the maximal unramified
extension. -/
theorem split_unramified {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group) :
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj T.toGrp) :=
  Langlands.Endoscopy.Weighted.DiagramEpsilonTorus.split_unramified Q hQ

end DiagramFixedSubtorusProof

open DiagramFixedSubtorusProof in
/-- Proof of `DiagramFixedSubtorusStatement`. -/
theorem diagramFixedSubtorus : DiagramFixedSubtorusStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM hWG α hα hαM D i N hi hN S s P β hs hP hsβ hdir
  obtain ⟨m, hm, hcop, hαm⟩ := hα
  obtain ⟨fα, hfα⟩ := hαM
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hS : IsConnectedReductive S.toGrp := hs.1.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  have : Mono s.hom.hom := hs.2.1.mono_overHom
  have hβm : β ^ m = 1 := aut_pow_eq_one s hsβ hαm
  have hWS : WaldspurgerGroupBound F S.toGrp :=
    waldspurgerGroupBound_of_isClosedSubgroup s hs.2.1 hWG
  obtain ⟨eP, heP⟩ := hP.2.1
  obtain ⟨g, hg⟩ := exists_isIso_hom eP heP hsβ fα hfα
  have hicl : IsClosedSubgroup i := ((primeToFixed F G hG hWG α m hm hcop hαm).2 D i hi).1
  -- The neutral fixed group of `β` is a torus.
  obtain ⟨W, w, hw, hwcl, hWt⟩ : ∃ (W : CommGroupScheme (Spec (CommRingCat.of F)))
      (w : W.toGrp ⟶ S.toGrp), IsConnectedFixed β w ∧ IsClosedSubgroup w ∧ IsTorus W.toGrp := by
    obtain ⟨⟨W₀, w, hw⟩, hcl⟩ := primeToFixed F S.toGrp hS hWS β m hm hcop hβm
    obtain ⟨hwcl, hW₀, -⟩ := hcl W₀ w hw
    have : Mono w.hom.hom := hwcl.mono_overHom
    have : IsCommMonObj S.toGrp.X := S.comm
    have : IsCommMonObj W₀.X := isCommMonObj_of_mono w
    exact ⟨{ toGrp := W₀, comm := inferInstance }, w, hw, hwcl,
      hW₀.isTorus_of_isSolvableGroupScheme (isSolvableGroupScheme_of_isCommMonObj _)⟩
  have : ConnectedSpace W.toGrp.X.left := hw.1
  -- It lies in the neutral fixed group of `α`.
  have hfix : (w ≫ s) ≫ α.asIso.hom = w ≫ s := by
    rw [Category.assoc, hsβ, ← Category.assoc, comp_hom_eq_of_isConnectedFixed hw]
  obtain ⟨a, ha⟩ := exists_lift_of_isConnectedFixed hi (w ≫ s) hfix
  have hc := centralizer_isRepresentedBy s β w hw hdir
  -- The integral models.
  obtain ⟨⟨Q, eQ, hQ, heQ, -⟩, -⟩ :=
    integralFixed F S.toGrp hS P hP.1 hWS β m hm hcop hβm ⟨g, hg⟩ W.toGrp w hw
  obtain ⟨eN, heN⟩ := hN.2.1
  have heG : IsClosedSubgroup (eQ.comp eP).hom := heQ.comp heP
  obtain ⟨c, hc'⟩ := closed_lift eN heN (eQ.comp eP) heG ha
  exact ⟨{
    W := W
    w := w
    a := a
    fixed := hw
    square := ha
    maximal := isMaximalTorus_lift hi hicl hs.2.1 hsβ hw hwcl hWt ha hc
    centralizer := hc
    Q := Q
    modelS := intersected hQ eQ heQ
    modelD := intersected hQ c hc'
    modelG := intersected hQ (eQ.comp eP) heG
    unr := split_unramified Q hQ }⟩

end Langlands.Endoscopy.Weighted
