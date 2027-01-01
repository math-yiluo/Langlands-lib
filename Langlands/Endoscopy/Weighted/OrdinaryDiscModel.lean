import Langlands.Endoscopy.Weighted.OrdinaryDiscTorsor
import Langlands.Endoscopy.Weighted.PointedModel
import Langlands.Endoscopy.Nonstandard.LaurentModelProof

/-! # Full Levi models in the outer frame of an ordinary reduction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel.DiscFrame

open Langlands.Ngo Langlands.Ngo.PointedDatum Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite
open Langlands.GroupScheme StarActionFiniteStage SplitExistence.ChevalleyData
open scoped ValuativeRel _root_.CategoryTheory.MonObj

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open private Langlands.Endoscopy.Weighted.LocalModel.frameChar from Langlands.Endoscopy.Weighted.LocalModelFrame
open private Langlands.Endoscopy.Weighted.LocalModel.frameChar_transport from Langlands.Endoscopy.Weighted.LocalModelFrame
open private Langlands.Endoscopy.Weighted.LocalModel.three_squares from Langlands.Endoscopy.Weighted.LocalModelFrame

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type} [Group Γ] [Finite Γ] {D : BasedDatum.{0,0,0}}
  {k : Type} [Field k] [Algebra k ↥𝒪[F]]
  {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
  {π : UnramifiedQuotient F Γ} {φ : Γ →* basedAutomorphisms D.datum D.base}

local notation "K" => SeparableClosure F
local notation "f₀" => Spec.algebraMap k 𝒪[F]
local notation "g₀" => Spec.algebraMap 𝒪[F] F
local notation "u₀" => algebraBaseMap F K
local notation "b₀" => (u₀ ≫ g₀)

set_option quotPrecheck false in
local notation "outD" => (basedAutomorphisms D.datum D.base).subtype

/-- The full Levi model with a prescribed generic outer frame. The integral
model is identified with a pinned twist under the outer torsor itself. -/
structure FramedLevi (k : Type) [Field k] [Algebra k ↥𝒪[F]] (a : DiscFrame π φ P) where
  C : LocalLevi π (ambientAction φ) Set.univ
  quasi : IsQuasiSplit C.G
  levi : IsQuasiSplit C.M
  integral : C.Integral
  full : ∃ g : C.M = C.G, C.i = eqToHom g
  frame : PinnedFrame k outD a.q C.B C.P.torus (C.P.inclusion ≫ C.i) C.L.weight

/-- The outer frame simultaneously gives the action through the finite quotient
and the split coordinates of the pinned model. -/
private theorem outer_ambient (a : DiscFrame π φ P)
    (B : TwistedGroup P (torusAction D f₀)) (H : PinnedForm D f₀ P)
    (j : B.bundle ⟶ H.bundle) [IsAffineHom B.bundle.X.hom] [IsAffineHom H.bundle.X.hom]
    [IsAffineHom ((GroupScheme.baseChange g₀).obj H.bundle).X.hom]
    (hH : IsReductive H.bundle)
    (hj : ∀ {T : Over (Spec (CommRingCat.of ↥𝒪[F]))} (e : P.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f₀).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom = H.chart e
        (x ≫ ((GroupScheme.baseChange f₀).map (splitPinning D k).inclusion).hom.hom)) :
    ∃ A : Ambient F π (ambientAction φ), Nonempty (PinnedFrame k outD a.q A.model
      ((CommGroupScheme.baseChange g₀).obj A.T)
      ((GroupScheme.baseChange g₀).map A.j ≫ A.model.genericIso.hom) A.weight) := by
  let σ := ambientAction φ
  let r := a.q
  have hr := a.galois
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
  have hmax := frame_special f₀ B H j hj a.k a.special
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
                 β := (splitOuterEquiv D k).toMonoidHom, action := ?_,
                 B := H, model := Iso.refl _, t := t, inclusion := ?_, weight := he }⟩⟩
  · intro d x
    change z.weightEquiv (z.symm.weightEquiv (d.val.weightEquiv (z.symm.weightEquiv.symm x))) =
      d.val.weightEquiv (z.weightEquiv x)
    rw [show z.symm.weightEquiv = z.weightEquiv.symm by ext; rfl,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  · change (GroupScheme.baseChange (b₀ ≫ f₀)).map p.inclusion ≫
        (pinnedGenericIso r (integralModel H.bundle) H (Iso.refl _)).hom =
      CommGroupScheme.groupHom t.hom ≫ (GroupScheme.baseChange u₀).map (jF ≫ 𝟙 _)
    simp only [pinnedGenericIso, Iso.trans_hom, Functor.mapIso_hom,
      integralModel, Iso.refl_hom, Category.comp_id]
    rw [(GroupScheme.baseChange b₀).map_id, (GroupScheme.baseChange u₀).map_id]
    change _ ≫ v₁.hom ≫ v₂.hom ≫ 𝟙 _ ≫ v₃.hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    exact sq

/-- Use the full based datum without reindexing. The primitive choice of
simple vectors changes neither the torus nor the frame coordinates. -/
theorem framedLevi (k : Type) [Field k] [Algebra k ↥𝒪[F]] (a : DiscFrame π φ P)
    {p : ℕ} [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup) :
    Nonempty (FramedLevi k a) := by
  obtain ⟨B, H, j, hB, hH, hj⟩ := exists_twistData D (Spec.algebraMap k ↥𝒪[F]) P
  have := hB
  have := hH.isAffineHom
  have := (hH.isConnectedReductive_algebraMap F).isAffineHom
  obtain ⟨A, ⟨fr⟩⟩ := outer_ambient a B H j hH hj
  let σ := ambientAction φ
  obtain ⟨l, hl, hreg⟩ := (full_directions φ).2
  obtain ⟨ν, hν⟩ := exists_direction_of_weight (π := π) (ρ := σ) A.split A.weight A.action l hl
  let T := (CommGroupScheme.baseChange g₀).obj A.T
  let t : T.toGrp ⟶ A.G := (GroupScheme.baseChange g₀).map A.j ≫ A.model.genericIso.hom
  have ht : IsClosedSubgroup t := (A.closed.baseChange g₀).comp_iso A.model.genericIso
  have hmax : IsMaximalTorus t := IsMaximalTorus.of_baseChange ht A.maximalSplit
  have hr (a : A.rootIndex) :
      A.rootDatum.root' a (cocharacterLattice.baseChange u₀ T ν) ≠ 0 := by
    change A.rootDatum.toLinearMap (A.rootDatum.root a) _ ≠ 0
    rw [A.isRootDatum.1, ← A.root, hν]
    exact hreg _ (Set.mem_univ _)
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  have : Smooth A.G.X.hom := A.reductive.smooth
  have : A.rootDatum.IsReduced := A.reduced
  have hK := connectedReductiveFieldExtensionStatement F K A.G A.reductive
  have hqs := quasiSplit_of_direction t A.isRootDatum ν hr hK A.split A.maximalSplit A.reductive
  let Q₀ := regularPinning t A.isRootDatum ν hr hK A.split A.maximalSplit
  let L : LeviCoordinates Q₀.toSplitPinning D Set.univ := {
    weight := A.weight
    index := A.index.trans (Equiv.Set.univ D.I).symm
    root := A.root
    pairing := A.pairing }
  have hc : RationalKostant.Compatible π σ Q₀ L :=
    ⟨preserves_regularPinning t A.isRootDatum ν hr hK A.split A.maximalSplit, A.action⟩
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
  let L' : LeviCoordinates Q.toSplitPinning D Set.univ :=
    ⟨L.weight, L.index, L.root, L.pairing⟩
  have hcomp : RationalKostant.Compatible π σ Q L' := ⟨hv, hc.action⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let C : LocalLevi π σ Set.univ := {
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
  · change PinnedFrame k outD a.q A.model T (t ≫ 𝟙 A.G) A.weight
    rw [Category.comp_id]
    exact fr

end Langlands.Endoscopy.Weighted.LocalModel.DiscFrame
