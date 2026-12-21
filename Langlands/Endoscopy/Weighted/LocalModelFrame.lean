import Langlands.Endoscopy.Weighted.LocalModelField
import Langlands.Endoscopy.Weighted.LocalModelChart
import Langlands.Endoscopy.Weighted.LocalModelTorsor
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction
import Langlands.GroupScheme.Rational.CharacterBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection

/-! # Root data in the generic and special frames of a pinned twist -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo Nonstandard
open Langlands.GroupScheme.SplitExistence.ChevalleyData StarActionFiniteStage
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

local instance affine_frame {X Y : Scheme.{u}} (b : Y ⟶ X) (G : GroupScheme X)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  exact isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback G.X.hom b) inferInstance

section Chart

private theorem three_squares {S : Scheme.{u}} {A B C D E F G H : GroupScheme S}
    {i₀ : A ⟶ E} {i₁ : B ⟶ F} {i₂ : C ⟶ G} {i₃ : D ⟶ H}
    {t₁ : A ⟶ B} {t₂ : B ⟶ C} {t₃ : C ⟶ D}
    {v₁ : E ⟶ F} {v₂ : F ⟶ G} {v₃ : G ⟶ H}
    (h₁ : i₀ ≫ v₁ = t₁ ≫ i₁) (h₂ : t₂ ≫ i₂ = i₁ ≫ v₂)
    (h₃ : i₂ ≫ v₃ = t₃ ≫ i₃) :
    i₀ ≫ v₁ ≫ v₂ ≫ v₃ = (t₁ ≫ t₂ ≫ t₃) ≫ i₃ := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc i₁, ← h₂,
    Category.assoc, h₃, Category.assoc, Category.assoc]

variable {X Y : Scheme.{u}} {D : BasedDatum.{u,u,u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) {P : EtaleRightTorsor X (basedAutomorphisms D.datum D.base)}
    (B : TwistedGroup P (torusAction D f)) (H : PinnedForm D f P) [IsAffineHom H.bundle.X.hom]
    (j : B.bundle ⟶ H.bundle)
    (hj : ∀ {T : Over X} (e : P.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom =
        H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom))
    {L : Type u} [Field L]

private def frameChar {S : Scheme.{u}} (b : S ⟶ X) (e : P.F.obj (op (Over.mk b))) (x : D.X) :
    characterLattice ((CommGroupScheme.baseChange b).obj (twistedTorus B)) :=
  (CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange b).obj
    ((CommGroupScheme.baseChange f).obj (Tk (X := D.X) k)))
    (U := (CommGroupScheme.baseChange b).obj (twistedTorus B)) (B.chartIso e)).inv ≫
    characterLattice.baseChange b _ (characterLattice.baseChange f _ (charOf k x))

private theorem frameChar_transport {S : Scheme.{u}} (b : S ⟶ X) (a : S ⟶ S) (ha : a ≫ b = b)
    (q : P.F.obj (op (Over.mk b))) (d : basedAutomorphisms D.datum D.base)
    (hq : P.F.map (Over.homMk a ha : Over.mk b ⟶ Over.mk b).op q =
      P.act q (LocallyConstant.const _ d)) (x : D.X) :
    characterLattice.transport b a ha (twistedTorus B) (frameChar f B b q x) =
      frameChar f B b q (d.val.weightEquiv x) := by
  let T := (CommGroupScheme.baseChange f).obj (Tk (X := D.X) k)
  let C := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange b).obj T)
    (U := (CommGroupScheme.baseChange b).obj (twistedTorus B)) (B.chartIso q)
  let χ := characterLattice.baseChange f _ (charOf k x)
  have he : characterLattice.transport b a ha (twistedTorus B) (frameChar f B b q x) =
      C.inv ≫ (CommGroupScheme.baseChange b).map
        ((CommGroupScheme.baseChange f).map (splitOuterTorus D k d).asIso.inv) ≫
        characterLattice.transport b a ha T (characterLattice.baseChange b T χ) :=
    congrArg Additive.ofMul (transportCharacter_chart B b a ha q d hq
      (CommGroupScheme.groupHom (characterLattice.baseChange b T χ)))
  rw [he, characterLattice.transport_baseChange, ← characterLattice.baseChange_precomp]
  dsimp only [χ]
  rw [← characterLattice.baseChange_precomp, splitOuterTorus_char]
  rfl

variable (g : Y ⟶ X) (h : Spec (.of L) ⟶ Y) (e : P.F.obj (op (Over.mk (h ≫ g))))
local notation "TL" => Functor.obj (CommGroupScheme.baseChange h)
    (Functor.obj (CommGroupScheme.baseChange g) (twistedTorus B))
local notation "jL" => CategoryTheory.Functor.map (GroupScheme.baseChange h)
    (CategoryTheory.Functor.map (GroupScheme.baseChange g) j)

include hj in
private theorem field_frame :
    IsSplitTorus (TL).toGrp ∧ IsMaximalTorus (T := TL) jL ∧
    ∃ (R : Type u) (_ : Finite R) (Q : RootDatum R (characterLattice TL) (cocharacterLattice TL)),
      IsRootDatumOf (T := TL) jL Q ∧ Q.IsReduced ∧
      ∃ (w : D.X ≃ₗ[ℤ] characterLattice TL) (i : R ≃ D.I),
      (∀ a, w (D.datum.root (i a)) = Q.root a) ∧
      (∀ a x, Q.toLinearMap (w x) (Q.coroot a) = D.datum.toLinearMap x (D.datum.coroot (i a))) ∧
      ∀ x, w x = characterLattice.congr (towerIsoOf g h (twistedTorus B) (h ≫ g) rfl)
        (frameChar f B (h ≫ g) e x) := by
  let p := splitPinning D k
  let z := splitDatumEquiv D k
  let b := h ≫ g
  let t₁ := towerIsoOf f b (Tk (X := D.X) k) (b ≫ f) rfl
  let t₂ := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange b).obj
    ((CommGroupScheme.baseChange f).obj (Tk (X := D.X) k)))
    (U := (CommGroupScheme.baseChange b).obj (twistedTorus B)) (B.chartIso e)
  let t₃ := towerIsoOf g h (twistedTorus B) b rfl
  let t := t₁ ≪≫ t₂ ≪≫ t₃
  let v₁ := groupTowerIsoOf f b (b ≫ f) rfl (splitGroup D k)
  let v₂ := H.chartIso e
  let v₃ := groupTowerIsoOf g h b rfl H.bundle
  let v := v₁ ≪≫ v₂ ≪≫ v₃
  have sq : (GroupScheme.baseChange (b ≫ f)).map p.inclusion ≫ v.hom =
      CommGroupScheme.groupHom t.hom ≫ jL := by
    have h₁ := towerIsoOf_square f b p.torus (b ≫ f) rfl p.inclusion
    have h₂ : (B.chartIso e).hom ≫ (GroupScheme.baseChange b).map j =
        (GroupScheme.baseChange b).map ((GroupScheme.baseChange f).map p.inclusion) ≫ v₂.hom :=
      chartIso_comp_torusMap B H j hj e
    have h₃ := towerIsoOf_square g h (twistedTorus B) b rfl j
    exact three_squares h₁ h₂ h₃
  obtain ⟨hs, hm, Q, hQ, hr, w, hw, hp, he⟩ := field_chart p (b ≫ f) t v jL sq z
  refine ⟨hs, hm, p.rootIndex, inferInstance, Q, hQ, hr, w, z.indexEquiv, hw, hp, ?_⟩
  intro x
  have hx : z.weightEquiv.symm x = charOf k x := z.weightEquiv.symm_apply_eq.mpr
    ((basedChevGroup k D.datum D.base).splitPinningEquiv_weightMap_charOf x).symm
  rw [he, hx, ← towerCharacterOf_baseChange f b (b ≫ f) rfl p.torus]
  change ((t₃.inv ≫ t₂.inv) ≫ t₁.inv) ≫ t₁.hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  rfl

end Chart

section Fibres

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    {D : BasedDatum.{u,u,u}} (π : UnramifiedQuotient F Γ)
    (φ : Γ →* basedAutomorphisms D.datum D.base)
    {k : Type u} [Field k] (f : Spec (CommRingCat.of ↥𝒪[F]) ⟶ Spec (.of k))
    {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) (basedAutomorphisms D.datum D.base)}
    (B : TwistedGroup P (torusAction D f)) (H : PinnedForm D f P) [IsAffineHom H.bundle.X.hom]
    (j : B.bundle ⟶ H.bundle)
    (hj : ∀ {T : Over (Spec (CommRingCat.of ↥𝒪[F]))} (e : P.F.obj (op T))
      (x : T ⟶ ((GroupScheme.baseChange f).obj (Tk (X := D.X) k).toGrp).X),
      B.chart e x ≫ j.hom.hom =
        H.chart e (x ≫ ((GroupScheme.baseChange f).map (splitPinning D k).inclusion).hom.hom))

include hj

/-- A frame after extending the residue field detects maximality on the special fibre. -/
theorem frame_special (k' : Type u) [Field k'] [Algebra 𝓀[F] k']
    (e : P.F.obj (op (Over.mk (algebraBaseMap 𝓀[F] k' ≫ Spec.algebraMap ↥𝒪[F] 𝓀[F])))) :
    IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj
      (twistedTorus B)) ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) := by
  let g := Spec.algebraMap ↥𝒪[F] 𝓀[F]
  have hm := (field_frame f B H j hj g (algebraBaseMap 𝓀[F] k') e).2.1
  exact IsMaximalTorus.of_baseChange (K := k')
    ((isClosedSubgroup_torusMap B H j hj).baseChange g) hm

local notation "K" => SeparableClosure F
local notation "TF" => Functor.obj (CommGroupScheme.baseChange (Spec.algebraMap 𝒪[F] F))
    (twistedTorus B)
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) TF
local notation "jK" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap F K))
    (CategoryTheory.Functor.map (GroupScheme.baseChange (Spec.algebraMap 𝒪[F] F)) j)

/-- The geometric generic frame gives a split maximal torus with the prescribed reduced
root datum. Its character action is the given based action through the unramified quotient. -/
theorem frame_generic
    (q : P.F.obj (op (Over.mk (algebraBaseMap F K ≫ Spec.algebraMap ↥𝒪[F] F))))
    (hq : ∀ σ : K ≃ₐ[F] K, P.F.map (galoisOver σ).op q =
      P.act q (LocallyConstant.const _ (φ (π.proj σ)))) :
    IsSplitTorus (TK).toGrp ∧ IsMaximalTorus (T := TK) jK ∧
    ∃ (R : Type u) (_ : Finite R) (Q : RootDatum R (characterLattice TK) (cocharacterLattice TK)),
      IsRootDatumOf (T := TK) jK Q ∧ Q.IsReduced ∧
      ∃ (w : D.X ≃ₗ[ℤ] characterLattice TK) (i : R ≃ D.I),
      (∀ a, w (D.datum.root (i a)) = Q.root a) ∧
      (∀ a x, Q.toLinearMap (w x) (Q.coroot a) = D.datum.toLinearMap x (D.datum.coroot (i a))) ∧
      ∀ (σ : K ≃ₐ[F] K) x, characterLattice.galoisRepresentation F K TF σ (w x) =
        w ((φ (π.proj σ)).val.weightEquiv x) := by
  let g := Spec.algebraMap ↥𝒪[F] F
  let h := algebraBaseMap F K
  obtain ⟨hs, hm, R, hfin, Q, hQ, hr, w, i, hw, hp, he⟩ := field_frame f B H j hj g h q
  refine ⟨hs, hm, R, hfin, Q, hQ, hr, w, i, hw, hp, ?_⟩
  intro σ x
  let a := galoisBaseMap F K σ
  have ha : a ≫ h = h := galoisBaseMap_over F K σ
  have hc : a ≫ h ≫ g = h ≫ g := by rw [← Category.assoc, ha]
  rw [he, he, characterLattice.galoisRepresentation_apply,
    transport_congr_towerIsoOf g h (twistedTorus B) (h ≫ g) rfl a ha hc,
    frameChar_transport f B (h ≫ g) a hc q (φ (π.proj σ)) (hq σ)]

end Fibres
end Langlands.Endoscopy.Weighted.LocalModel
