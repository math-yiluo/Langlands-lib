import Langlands.Endoscopy.TransferFactor.WeilInnerFormCharZero
import Langlands.GroupScheme.ZExtension

/-! # Transfer by a simultaneous z-extension

Langlands–Shelstad §4.4, pp. 33–34. We write `G` for the quasi-split group,
`G'` for its inner form, and use a subscript `₁` for the auxiliary groups.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L L₁ : Generic.MatrixLGroup W}
  (D : StandardEndoscopicDatum L) (D₁ : StandardEndoscopicDatum L₁)
  (q : W →* (K ≃ₐ[F] K))
  (G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
  (a₁ : AlgebraicFundamentalGroup.Choice F G₁) [IsAffineHom a₁.cover.X.hom]
  [LocallyOfFiniteType a₁.cover.X.hom]

/-- Fixed simultaneous lift of endoscopic data (LS §4.4). The two z-extensions and
the central extension of `H` have common kernel `Z`. The map `e` embeds `ᴸG` in
`ᴸG₁` over `W`, with `D.group` the inverse image of `D₁.group`. On dual tori
it is dual to the projections of pinned tori. Only `D₁.group` is equipped with
the pinned Weil section of the endoscopic group needed for `Δ_III₂`. -/
structure ZTransferData where
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  i : Z.toGrp ⟶ G₁
  i' : Z.toGrp ⟶ G₁'
  iH : Z.toGrp ⟶ H₁
  p : G₁ ⟶ G
  p' : G₁' ⟶ G'
  pH : H₁ ⟶ H
  extG : IsZExtension i p
  extG' : IsZExtension i' p'
  closedH : IsClosedSubgroup iH
  centralH : IsCentral iH
  quotientH : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range iH) pH
  reductiveH : IsConnectedReductive H
  ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)
  ψ₁ : affinePoints G₁' (CommAlgCat.of F K) ≃* affinePoints G₁ (CommAlgCat.of F K)
  geometric : IsBaseChangePointIso F K ψ
  geometric₁ : IsBaseChangePointIso F K ψ₁
  inner₁ : ∃ u, IsInnerTwistCochain F K a₁ ψ₁ u
  projects : ∀ g, ψ (affinePointsTarget G₁' p' (CommAlgCat.of F K) g) =
    affinePointsTarget G₁ p (CommAlgCat.of F K) (ψ₁ g)
  fixesZ : ∀ z, ψ₁ (affinePointsTarget Z.toGrp i' (CommAlgCat.of F K) z) =
    affinePointsTarget Z.toGrp i (CommAlgCat.of F K) z
  dG : GaloisPinningData F K G
  dH : GaloisPinningData F K H
  dG₁ : GaloisPinningData F K G₁
  dH₁ : GaloisPinningData F K H₁
  dsc : GaloisPinningData F K a₁.cover
  ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus
  ℓ₁ : cocharacterLattice dH₁.toSplitPinning.torus →+ cocharacterLattice dG₁.toSplitPinning.torus
  pair : TorusPairingFamily F K W
  art : Subgroup W → W → Kˣ
  jH₁ : PinnedDualTorus dH₁ →* ComplexGL L₁.n
  sG₁ : W → ComplexGL L₁.n
  sH₁ : W → ComplexGL L₁.n
  transfer : IsQuasiSplitTransferData D₁ q a₁ dsc dG₁ dH₁ ℓ₁ pair art jH₁ sG₁ sH₁
  jG : PinnedDualTorus dG →* ComplexGL L.n
  jH : PinnedDualTorus dH →* ComplexGL L.n
  sG : W → ComplexGL L.n
  dualG : ∃ (A : Cover.PinnedDualGroup dG.toSplitPinning.rootDatum dG.toSplitPinning.base L),
    jG = A.torusEmbedding ∧
    Cover.IsPinnedWeilSection (q := { q with continuous_toFun := transfer.continuous })
      (D := A) (s := sG) ∧ IsLGroupSplitting L.group dG q jG A.rootEmbedding sG
  dualH : ∃ (h : IsConnected ((fun g => (g, (1 : W))) ⁻¹'
      (D.group : Set (ComplexGL L.untwisted.n × W))))
      (B : Cover.PinnedDualGroup dH.toSplitPinning.rootDatum dH.toSplitPinning.base
        ⟨L.n, D.group, h⟩),
    jH = B.torusEmbedding ∧ IsEndoscopicGroup D dH q jH B.rootEmbedding
  compatible : IsCompatibleDualTori dG dH jG jH ℓ
  t : dG₁.torus ⟶ dG.torus
  tH : dH₁.torus ⟶ dH.torus
  onG : dG₁.inclusion ≫ p = CommGroupScheme.groupHom t ≫ dG.inclusion
  onH : dH₁.inclusion ≫ pH = CommGroupScheme.groupHom tH ≫ dH.inclusion
  torusSquare : ∀ y, cocharacterMap F K t (ℓ₁ y) = ℓ (cocharacterMap F K tH y)
  commonKernel : ∃ (k : Z ⟶ dG₁.torus) (kH : Z ⟶ dH₁.torus),
    CommGroupScheme.groupHom k ≫ dG₁.inclusion = i ∧
    CommGroupScheme.groupHom kH ≫ dH₁.inclusion = iH ∧
    ∀ y, ℓ₁ (cocharacterMap F K kH y) = cocharacterMap F K k y
  e : L.group →* L₁.group
  continuous : Continuous e
  injective : Function.Injective e
  overWeil : ∀ x, (e x).val.2 = x.val.2
  sectionG : ∀ w (x : L.group), x.val = (sG w, w) → (e x).val = (sG₁ w, w)
  liftsS : ∃ x : L.group, x.val = (D.s, 1) ∧ (e x).val = (D₁.s, 1)
  preimage : ∀ x : L.group, x.val ∈ D.group ↔ (e x).val ∈ D₁.group
  dualTori : ∀ r (x : L.group), x.val = (jH r, 1) →
    (e x).val = (jH₁ (r.comp (cocharacterMap F K tH).toMultiplicative), 1)

namespace ZTransferData

variable {D D₁ q G G' H G₁ G₁' H₁ a₁} (z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁)

/-- The projection of `h` is strongly `G`-regular, witnessed by its strongly
regular image class in the quasi-split form (LS §1.3, §4.2). -/
def IsStronglyGRegular (h : affinePoints H₁ (CommAlgCat.of F F)) : Prop :=
  ∃ g : affinePoints G (CommAlgCat.of F F), IsStronglyRegularPoint F K g ∧
    IsImage z.dG z.dH z.ℓ (MulEquiv.refl _)
      (affinePointsTarget H₁ z.pH (CommAlgCat.of F F) h) g

/-- A lift of `g` in `G₁'(F)` of which `h` is an image (LS §4.4). -/
def IsImageLift (h : affinePoints H₁ (CommAlgCat.of F F))
    (g : affinePoints G' (CommAlgCat.of F F)) (x : affinePoints G₁' (CommAlgCat.of F F)) : Prop :=
  affinePointsTarget G₁' z.p' (CommAlgCat.of F F) x = g ∧
    IsImage z.dG₁ z.dH₁ z.ℓ₁ z.ψ₁ h x

/-- The correspondence between `H₁(F)` and `G'(F)` via `G₁'(F)`. -/
def Matches (h : affinePoints H₁ (CommAlgCat.of F F))
    (g : affinePoints G' (CommAlgCat.of F F)) : Prop :=
  ∃ x, z.IsImageLift h g x

/-- LS §4.4 applied to the relative factor of §3.7. Fix the lifted datum and a
matched reference pair. On the strongly regular domain, use the ordinary relative
value at matching lifts, with `Δ_III₂` computed using `sH₁`. A pair with no
matching lift gives zero. -/
def IsRelativeFactorValue (v : AbsoluteValue F ℝ)
    (h : affinePoints H₁ (CommAlgCat.of F F)) (g : affinePoints G' (CommAlgCat.of F F))
    (h' : affinePoints H₁ (CommAlgCat.of F F)) (g' : affinePoints G' (CommAlgCat.of F F))
    (r : ℂ) : Prop :=
  z.IsStronglyGRegular h ∧ z.IsStronglyGRegular h' ∧
  IsStronglyRegularPoint F K g ∧ IsStronglyRegularPoint F K g' ∧
  ∃ x', z.IsImageLift h' g' x' ∧
    ((∃ x, z.IsImageLift h g x ∧ ∃ u,
      IsInnerFormRelativeFactorValue D₁ q a₁ z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁
        z.sG₁ z.sH₁ v z.ψ₁ u h x h' x' r) ∨
    (¬z.Matches h g ∧ r = 0))

end ZTransferData

end Langlands.Endoscopy.TransferFactor.Weil
