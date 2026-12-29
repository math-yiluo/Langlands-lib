import Langlands.Endoscopy.Nonstandard.LaurentModel
import Langlands.Endoscopy.Nonstandard.FullLeviTransferProof
import Langlands.Endoscopy.Nonstandard.FullLeviLocal
import Langlands.Ngo.Endoscopy.InductionProof
import Langlands.Ngo.PointedOrbitProof

/-! # A full Levi family with specified geometric and integral coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo RootInduction LocalModel
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme StarActionFiniteStage SplitExistence.ChevalleyData
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LaurentModel

/-- The two ways to take the frame isomorphism after a change of structure group. -/
private theorem restrict_chart {X : Scheme} {Γ Δ : Type} [Group Γ] [Group Δ]
    {Y : GroupScheme X} {P : EtaleRightTorsor X Γ} {Q : EtaleRightTorsor X Δ}
    {φ : Γ →* Δ} {a : Δ →* Aut Y} (B : TwistedGroup Q a) (c : P.ChangeOfGroup Q φ)
    {T : Over X} (q : P.F.obj (op T)) :
    (B.restrict c).chartIso q = B.chartIso (c.map.app (op T) q) := by
  apply Iso.ext
  apply Grp.hom_ext
  let S := ((GroupScheme.baseChange T.hom).obj Y).X
  have h : c.map.app (op ((Over.map T.hom).obj S)) (TwistedSpace.frameOver P q S) =
      TwistedSpace.frameOver Q (c.map.app (op T) q) S := by
    exact c.map.naturality_apply (Over.homMk S.hom rfl : (Over.map T.hom).obj S ⟶ T).op q
  rw [← Category.id_comp ((B.restrict c).chartIso q).hom.hom.hom,
    ← Category.id_comp (B.chartIso _).hom.hom.hom, TwistedGroup.chartIso_apply,
    TwistedGroup.chartIso_apply]
  exact congrArg (fun e => (B.pullback T.hom).chart (T := S) e (𝟙 S)) h

open private Langlands.Endoscopy.Weighted.LocalModel.frameChar from Langlands.Endoscopy.Weighted.LocalModelFrame
open private Langlands.Endoscopy.Weighted.LocalModel.frameChar_transport from Langlands.Endoscopy.Weighted.LocalModelFrame
open private Langlands.Endoscopy.Weighted.LocalModel.three_squares from Langlands.Endoscopy.Weighted.LocalModelFrame

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type} [Group Γ] [Finite Γ] {D : BasedDatum.{0,0,0}}
  {k : Type} [Field k] [Algebra k ↥𝒪[F]]
  {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Γ}

local notation "K" => SeparableClosure F
local notation "f₀" => Spec.algebraMap k 𝒪[F]
local notation "g₀" => Spec.algebraMap 𝒪[F] F
local notation "u₀" => algebraBaseMap F K
local notation "b₀" => (u₀ ≫ g₀)

/-- Read the root datum in the generic frame while retaining the group and
character comparisons that realize the given action. -/
private theorem ambient_of_twist (π : UnramifiedQuotient F Γ)
    (φ : Γ →* basedAutomorphisms D.datum D.base)
    (q : P.F.obj (op (Over.mk b₀)))
    (hq : ∀ τ, P.F.map (galoisOver τ).op q = P.act q (LocallyConstant.const _ (π.proj τ)))
    {Q : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    (c : P.ChangeOfGroup Q φ) (B : TwistedGroup Q (torusAction D f₀)) (H : PinnedForm D f₀ Q)
    (j : B.bundle ⟶ H.bundle) [IsAffineHom B.bundle.X.hom] [IsAffineHom H.bundle.X.hom]
    [IsAffineHom ((GroupScheme.baseChange g₀).obj H.bundle).X.hom]
    (hH : IsReductive H.bundle)
    (hj : ∀ {T : Over (Spec (CommRingCat.of ↥𝒪[F]))} (e : Q.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f₀).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom = H.chart e
        (x ≫ ((GroupScheme.baseChange f₀).map (splitPinning D k).inclusion).hom.hom)) :
    let σ := (basedAutomorphisms D.datum D.base).subtype.comp φ
    ∃ A : Ambient F π σ, Nonempty (PinnedFrame k σ q A.model
      ((CommGroupScheme.baseChange g₀).obj A.T)
      ((GroupScheme.baseChange g₀).map A.j ≫ A.model.genericIso.hom) A.weight) := by
  let σ := (basedAutomorphisms D.datum D.base).subtype.comp φ
  let r := c.map.app (op (Over.mk b₀)) q
  have hr (τ : K ≃ₐ[F] K) : Q.F.map (galoisOver τ).op r =
      Q.act r (LocallyConstant.const _ (φ (π.proj τ))) := by
    unfold r
    rw [← NatTrans.naturality_apply, hq, c.map_act]
    rfl
  let p := splitPinning D k
  let z := splitDatumEquiv D k
  let T := twistedTorus B
  let TF := (CommGroupScheme.baseChange g₀).obj T
  let TK := (CommGroupScheme.baseChange u₀).obj TF
  let jF := (GroupScheme.baseChange g₀).map j
  let jK := (GroupScheme.baseChange u₀).map jF
  let t₁ := towerIsoOf f₀ b₀ (Tk (X := D.X) k) (b₀ ≫ f₀) rfl
  let t₂ := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange b₀).obj
    ((CommGroupScheme.baseChange f₀).obj (Tk (X := D.X) k)))
    (U := (CommGroupScheme.baseChange b₀).obj T) (B.chartIso r)
  let t₃ := towerIsoOf g₀ u₀ T b₀ rfl
  let t := t₁ ≪≫ t₂ ≪≫ t₃
  let v₁ := groupTowerIsoOf f₀ b₀ (b₀ ≫ f₀) rfl (splitGroup D k)
  let v₂ := H.chartIso r
  let v₃ := groupTowerIsoOf g₀ u₀ b₀ rfl H.bundle
  let v := v₁ ≪≫ v₂ ≪≫ v₃
  have sq : (GroupScheme.baseChange (b₀ ≫ f₀)).map p.inclusion ≫ v.hom =
      CommGroupScheme.groupHom t.hom ≫ jK := by
    have h₁ := towerIsoOf_square f₀ b₀ p.torus (b₀ ≫ f₀) rfl p.inclusion
    have h₂ : (B.chartIso r).hom ≫ (GroupScheme.baseChange b₀).map j =
        (GroupScheme.baseChange b₀).map ((GroupScheme.baseChange f₀).map p.inclusion) ≫ v₂.hom :=
      chartIso_comp_torusMap B H j hj r
    have h₃ := towerIsoOf_square g₀ u₀ T b₀ rfl j
    exact Langlands.Endoscopy.Weighted.LocalModel.three_squares h₁ h₂ h₃
  obtain ⟨hs, hm, R, hR, hred, w, hw, hp, he⟩ := field_chart p (b₀ ≫ f₀) t v jK sq z
  have hc (x : D.X) : w x = characterLattice.congr t₃
      (Langlands.Endoscopy.Weighted.LocalModel.frameChar f₀ B b₀ r x) := by
    have hx : z.weightEquiv.symm x = charOf k x := z.weightEquiv.symm_apply_eq.mpr
      ((basedChevGroup k D.datum D.base).splitPinningEquiv_weightMap_charOf x).symm
    rw [he, hx, ← towerCharacterOf_baseChange f₀ b₀ (b₀ ≫ f₀) rfl p.torus]
    change ((t₃.inv ≫ t₂.inv) ≫ t₁.inv) ≫ t₁.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
    rfl
  have hact (τ : K ≃ₐ[F] K) (x : D.X) :
      characterLattice.galoisRepresentation F K TF τ (w x) = w ((σ (π.proj τ)).weightEquiv x) := by
    let a := galoisBaseMap F K τ
    have ha : a ≫ u₀ = u₀ := galoisBaseMap_over F K τ
    have hb : a ≫ b₀ = b₀ := by rw [← Category.assoc, ha]
    rw [hc, hc, characterLattice.galoisRepresentation_apply,
      transport_congr_towerIsoOf g₀ u₀ T b₀ rfl a ha hb,
      Langlands.Endoscopy.Weighted.LocalModel.frameChar_transport f₀ B b₀ a hb r (φ (π.proj τ)) (hr τ)]
    rfl
  obtain ⟨s⟩ := PointedOrbit.nonempty_frame Q
    (algebraBaseMap 𝓀[F] (SeparableClosure 𝓀[F]) ≫ Spec.algebraMap ↥𝒪[F] 𝓀[F])
  have hmax := frame_special f₀ B H j hj (SeparableClosure 𝓀[F]) s
  have : Smooth H.bundle.X.hom := hH.smooth
  have hG := hH.isConnectedReductive_algebraMap F
  have : Smooth ((GroupScheme.baseChange g₀).obj H.bundle).X.hom := hG.smooth
  have : IsAffineHom TF.toGrp.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback B.bundle.X.hom g₀) inferInstance
  let A : Ambient F π σ := {
    G := (GroupScheme.baseChange g₀).obj H.bundle
    reductive := hG
    model := integralModel H.bundle
    smooth := integralModel_isSmooth H.bundle
    special := hH.isConnectedReductive_algebraMap 𝓀[F]
    T := T
    j := j
    isTorus := isTorus_twist B
    closed := isClosedSubgroup_torusMap B H j hj
    maximal := hmax
    split := hs
    maximalSplit := by change IsMaximalTorus (T := TK) ((GroupScheme.baseChange u₀).map (jF ≫ 𝟙 _)); rw [Category.comp_id]; exact hm
    rootIndex := p.rootIndex
    rootDatum := R
    isRootDatum := by change IsRootDatumOf (T := TK) ((GroupScheme.baseChange u₀).map (jF ≫ 𝟙 _)) R; rw [Category.comp_id]; exact hR
    reduced := hred
    weight := w
    index := z.indexEquiv
    root := hw
    pairing := hp
    action := hact }
  refine ⟨A, ⟨{ H := splitGroup D k, pin := p, e := z, based := splitDatumEquiv_base D k,
                 β := (splitOuterEquiv D k).toMonoidHom.comp φ, action := ?_,
                 B := H.restrict c, model := Iso.refl _, t := t, inclusion := ?_, weight := he }⟩⟩
  · intro d x
    change z.weightEquiv (z.symm.weightEquiv ((φ d).val.weightEquiv (z.symm.weightEquiv.symm x))) =
      (φ d).val.weightEquiv (z.weightEquiv x)
    rw [show z.symm.weightEquiv = z.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  · change (GroupScheme.baseChange (b₀ ≫ f₀)).map p.inclusion ≫
        (pinnedGenericIso q (integralModel H.bundle) (H.restrict c) (Iso.refl _)).hom =
      CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange u₀).map (jF ≫ 𝟙 _)
    simp only [pinnedGenericIso, Iso.trans_hom, restrict_chart, Functor.mapIso_hom,
      integralModel, Iso.refl_hom, Category.comp_id]
    rw [(GroupScheme.baseChange b₀).map_id, (GroupScheme.baseChange u₀).map_id]
    change _ ≫ v₁.hom ≫ v₂.hom ≫ 𝟙 _ ≫ v₃.hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    exact sq

/-- Induce the prescribed torsor to the automorphism group of the based datum. -/
private theorem ambient (k : Type) [Field k] [Algebra k ↥𝒪[F]]
    (π : UnramifiedQuotient F Γ) (σ : Γ →* D.datum.Aut)
    (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple) (q : P.F.obj (op (Over.mk b₀)))
    (hq : ∀ τ, P.F.map (galoisOver τ).op q = P.act q (LocallyConstant.const _ (π.proj τ))) :
    ∃ A : Ambient F π σ, Nonempty (PinnedFrame k σ q A.model
      ((CommGroupScheme.baseChange g₀).obj A.T)
      ((GroupScheme.baseChange g₀).map A.j ≫ A.model.genericIso.hom) A.weight) := by
  have h (g : Γ) : σ g ∈ basedAutomorphisms D.datum D.base := by
    intro i
    change i ∈ D.simple ↔ (σ g).indexEquiv i ∈ D.simple
    conv_rhs => rw [← hb g]
    refine ⟨fun hi => ⟨i, hi, rfl⟩, ?_⟩
    rintro ⟨j, hj, he⟩
    exact (σ g).indexEquiv.injective he ▸ hj
  let φ := σ.codRestrict (basedAutomorphisms D.datum D.base) h
  obtain ⟨Q, ⟨c⟩⟩ := (EtaleRightTorsor.inductionStatement P φ).1
  obtain ⟨B, H, j, hB, hH, hj⟩ := exists_twistData D (Spec.algebraMap k ↥𝒪[F]) Q
  have := hB
  have := hH.isAffineHom
  have := (hH.isConnectedReductive_algebraMap F).isAffineHom
  exact ambient_of_twist π φ q hq c B H j hH hj

variable {π : UnramifiedQuotient F Γ} {σ : Γ →* D.datum.Aut}

/-- Reindex the based lattice by the given full diagram row. The base vectors
of the pinning can then be normalized without changing the character map. -/
private theorem row {p : ℕ} [Fact p.Prime] [CharP F p]
    (A : Ambient F π σ) (q : P.F.obj (op (Over.mk b₀)))
    (fr : PinnedFrame k σ q A.model ((CommGroupScheme.baseChange g₀).obj A.T)
      ((GroupScheme.baseChange g₀).map A.j ≫ A.model.genericIso.hom) A.weight)
    (hb : ∀ g, (σ g).indexEquiv '' D.simple = D.simple)
    {D' : BasedDatum.{0,0,0}} {σ' : Γ →* D'.datum.Aut} {S : Set D'.I} (hS : S = Set.univ)
    (hw : ¬ p ∣ Nat.card D'.datum.weylGroup) (r : D'.X ≃ₗ[ℤ] D.X) (d : D'.I ≃ D.I)
    (hroot : ∀ a, r (D'.datum.root a) = D.datum.root (d a))
    (hpair : ∀ a x, D'.datum.toLinearMap x (D'.datum.coroot a) =
      D.datum.toLinearMap (r x) (D.datum.coroot (d a)))
    (ha : ∀ g x, r ((σ' g).weightEquiv x) = (σ g).weightEquiv (r x)) :
    ∃ C : LocalLevi π σ' S, IsQuasiSplit C.G ∧ IsQuasiSplit C.M ∧ C.Integral ∧
      (∃ g : C.M = C.G, C.i = eqToHom g) ∧
      Nonempty (PinnedFrame k σ q C.B C.P.torus (C.P.inclusion ≫ C.i)
        (fun x => C.L.weight (r.symm x))) := by
  subst S
  obtain ⟨l, hl, hreg⟩ := (invariantLeviDirections σ Set.univ hb).1
  obtain ⟨ν, hν⟩ := exists_direction_of_weight (π := π) (ρ := σ) A.split A.weight A.action l hl
  let T := (CommGroupScheme.baseChange g₀).obj A.T
  let t : T.toGrp ⟶ A.G := (GroupScheme.baseChange g₀).map A.j ≫ A.model.genericIso.hom
  have ht : IsClosedSubgroup t := (A.closed.baseChange g₀).comp_iso A.model.genericIso
  have hmax : IsMaximalTorus t := IsMaximalTorus.of_baseChange ht A.maximalSplit
  have hr (a : A.rootIndex) :
      A.rootDatum.root' a (cocharacterLattice.baseChange u₀ T ν) ≠ 0 := by
    change A.rootDatum.toLinearMap (A.rootDatum.root a) _ ≠ 0
    rw [A.isRootDatum.1, ← A.root, hν]
    exact hreg _
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  have : Smooth A.G.X.hom := A.reductive.smooth
  have : A.rootDatum.IsReduced := A.reduced
  have hK := connectedReductiveFieldExtensionStatement F K A.G A.reductive
  have hqs := quasiSplit_of_direction t A.isRootDatum ν hr hK A.split A.maximalSplit A.reductive
  let Q₀ := regularPinning t A.isRootDatum ν hr hK A.split A.maximalSplit
  let L : LeviCoordinates Q₀.toSplitPinning D' Set.univ := {
    weight := r.trans A.weight
    index := (A.index.trans d.symm).trans (Equiv.Set.univ D'.I).symm
    root := by
      intro a
      change A.weight (r (D'.datum.root (d.symm (A.index a)))) = A.rootDatum.root a
      rw [hroot, Equiv.apply_symm_apply, A.root]
    pairing := by
      intro a x
      change A.rootDatum.toLinearMap (A.weight (r x)) (A.rootDatum.coroot a) =
        D'.datum.toLinearMap x (D'.datum.coroot (d.symm (A.index a)))
      rw [A.pairing, hpair, Equiv.apply_symm_apply] }
  have hc : RationalKostant.Compatible π σ' Q₀ L := by
    refine ⟨preserves_regularPinning t A.isRootDatum ν hr hK A.split A.maximalSplit, ?_⟩
    intro τ x
    change characterLattice.galoisRepresentation F K T τ (A.weight (r x)) =
      A.weight (r ((σ' (π.proj τ)).weightEquiv x))
    rw [A.action, ha]
  have hg : t = CommGroupScheme.groupHom (Iso.refl T).hom ≫ t ≫ 𝟙 A.G := by
    rw [Category.comp_id]
    exact (Category.id_comp _).symm
  obtain ⟨charts⟩ := LocalParabolics.nonempty_of_integralTorus A.reductive A.special (i := 𝟙 A.G)
    ⟨A.G, 𝟙 _, 𝟙 _, A.reductive.isParabolicSubgroup_id, A.reductive.isRationalLeviSubgroup_id,
      Category.id_comp _⟩ hmax A.j A.isTorus (Iso.refl T) hg
  have : IsAffineHom Q₀.torus.toGrp.X.hom := A.torusAffine
  obtain ⟨v, hv, hprim⟩ := primitivePinning A.model A.smooth hc
    (LinearMap.id : Additive (lieKernel A.G K) →ₗ[K] Additive (lieKernel A.G K))
    Function.injective_id (fun _ _ => rfl)
  let Q : GaloisPinningData F K A.G := {Q₀ with pinning := v}
  have : IsAffineHom Q.torus.toGrp.X.hom := A.torusAffine
  let L' : LeviCoordinates Q.toSplitPinning D' Set.univ :=
    ⟨L.weight, L.index, L.root, L.pairing⟩
  have hcomp : RationalKostant.Compatible π σ' Q L' := ⟨hv, hc.action⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let C : LocalLevi π σ' Set.univ := {
    G := A.G
    M := A.G
    redG := A.reductive
    redM := A.reductive
    B := A.model
    smooth := A.smooth
    special := A.special
    i := 𝟙 A.G
    parabolics := charts
    Q := Q
    P := Q
    A := L'
    L := L'
    torus := Iso.refl Q.torus
    commutes := (Category.comp_id _).trans (Category.id_comp Q.inclusion).symm
    lattice := by
      intro x
      change (CommGroupScheme.baseChange u₀).map (𝟙 Q.torus) ≫ L'.weight x = L'.weight x
      rw [(CommGroupScheme.baseChange u₀).map_id, Category.id_comp]
    closed := by rw [Category.comp_id]; exact Q.isMaximalTorus.2.1
    ambient := hcomp
    levi := hcomp
    weylG := L'.weyl_isUnit hw
    weylM := L'.weyl_isUnit hw }
  refine ⟨C, hqs, hqs, ⟨⟨A.T, A.j, A.isTorus, A.closed, A.maximal, Iso.refl T, hg⟩,
    fun a => hprim a, fun a => ?_⟩, ⟨rfl, rfl⟩, ?_⟩
  · erw [Facet.targetMapLinear_id_apply]
    exact hprim a
  · change Nonempty (PinnedFrame k σ q A.model T (t ≫ 𝟙 A.G) (fun x => A.weight (r (r.symm x))))
    simp only [Category.comp_id, LinearEquiv.apply_symm_apply]
    exact ⟨fr⟩

end LaurentModel

/-- A prescribed unramified frame and diagram can be realized simultaneously,
using the same group as ambient group and Levi. -/
theorem laurentModel : LaurentModelStatement := by
  intro F _ _ _ _ k _ _ D Γ _ _ σ h hb π V _ _ _ e R p _ _ hw P q hq
  obtain ⟨A, ⟨fr⟩⟩ := LaurentModel.ambient k π σ hb q hq
  have rows (i : (trivial h).Row) :
      ∃ C : LocalLevi π (R i).η (R i).T, IsQuasiSplit C.G ∧ IsQuasiSplit C.M ∧ C.Integral ∧
        (∃ g : C.M = C.G, C.i = eqToHom g) ∧
        Nonempty (PinnedFrame k σ q C.B C.P.torus (C.P.inclusion ≫ C.i)
          (fun x => C.L.weight ((R i).restrict.e.symm x))) := by
    have hi : i.val.val = Set.univ := Set.eq_univ_of_univ_subset i.val.property
    let d : (R i).H.I ≃ D.I := (R i).index.trans
      (Equiv.ofBijective (fun x : i.val.val => x.val)
        ⟨Subtype.val_injective, fun a => ⟨⟨a, by rw [hi]; trivial⟩, rfl⟩⟩)
    have hT : (R i).T = Set.univ := Set.eq_univ_of_forall fun a => ((R i).roots a).mpr trivial
    exact LaurentModel.row A q fr hb hT (p := p)
      (fun hd => hw (dvd_trans hd ((trivial h).weyl_dvd R i))) (R i).restrict.e d
      (R i).root (R i).pairing (R i).action
  choose C hG hM hC hid hfr using rows
  have families (i : (trivial h).Row) :
      ∃ U : LocalLieFamily (C i) ((R i).frame e), U.Integral := by
    obtain ⟨hp, he, hf⟩ := (localModelInputs π (R i).η (R i).T ((R i).frame e) p).2 (C i)
    obtain ⟨U, hu, -⟩ := hf.unit (C i) ((R i).frame e) hp he (hC i)
    exact ⟨U, hu⟩
  choose U hu using families
  exact ⟨⟨R, C, U⟩, rfl, fun i => ⟨hu i, hG i, hM i⟩, hid (full h), hfr (full h)⟩

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
