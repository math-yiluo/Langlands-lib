import Langlands.Endoscopy.Global.EllipticData
import Langlands.Stabilization.Coefficient.Ordinary
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof

/-! # The global coefficients `ι(G,G')` of realized elliptic endoscopic data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Stabilization.Coefficient
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Multiplicative

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

section Coordinates

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

/-- The algebraic fundamental group `π₁(G)` is a finitely generated abelian group. -/
theorem fundamentalGroup_finite (hG : IsConnectedReductive G) :
    Module.Finite ℤ (fundamentalGroup F G K hG) := by
  let a := chosenChoice F G hG
  have hs := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
  have : Module.Finite ℤ (a.lattice K) := hs.finite_cocharacterLattice
  exact Module.Finite.of_surjective (a.projection K) (a.corootImage K).mkQ_surjective

/-- The Galois action on `π₁(G)` factors through the Galois group of a finite extension. -/
theorem fundamentalGroupGalois_ker_isOpen (hG : IsConnectedReductive G) :
    IsOpen ((fundamentalGroupGalois F G K hG).ker : Set Gal(K/F)) := by
  let a := chosenChoice F G hG
  obtain ⟨L, hL, hfix⟩ := torusLatticeGaloisContinuity F K a.torus
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1)
  have := hL
  refine Subgroup.isOpen_mono (fun σ hσ => ?_) L.fixingSubgroup_isOpen
  have hσ' := (hfix σ ((IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ)).2
  change a.galoisRepresentation K σ = 1
  apply LinearMap.ext
  intro x
  obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective x
  change a.projection K (cocharacterLattice.galoisRepresentation F K a.torus σ ν) = _
  rw [hσ']
  rfl

/-- Character coordinates on the centre `Z(Ĝ)` of the dual group of a dual model of `G`: an
isomorphism of `Z(Ĝ)` with the group of characters of the algebraic fundamental group
`π₁(G) = X_*(T)/X_*(T_sc)` of the chosen maximal torus `T`. It is normalized by the dual
torus embedding: if `z = ξ̂_T(t)` with `t ∈ Hom(X_*(T), ℂˣ)`, then `z` evaluates on the class
of `ν ∈ X_*(T)` as `t(ν)`. The coordinates are a homeomorphism onto their image for the
topology of pointwise convergence, and conjugation by a lift of `σ` corresponds to the Galois
action of `σ` on `π₁(G)`. -/
structure CentreCoordinates (hG : IsConnectedReductive G) {L : MatrixLGroup Gal(K/F)}
    (dm : DualModel F G L) where
  eval : Data.center L ≃* (Multiplicative (fundamentalGroup F G K hG) →* ℂˣ)
  compatible : ∀ (z : Data.center L) (t : TorusDualPoints (chosenChoice F G hG)),
    dm.embed (chosenChoice F G hG) t = z.val →
      ∀ ν, eval z (ofAdd ((chosenChoice F G hG).projection K ν)) = t (ofAdd ν)
  inducing : Topology.IsInducing (fun z : Data.center L => fun m => eval z (ofAdd m))
  action : ∀ b ∈ L.group, ∀ z : Data.center L, ∃ y : Data.center L,
    y.val = b.1 * z.val * b.1⁻¹ ∧
    ∀ m, eval y (ofAdd (fundamentalGroupGalois F G K hG b.2 m)) = eval z (ofAdd m)

/-- Every dual model of a connected reductive group over a number field admits character
coordinates on the centre of its dual group (Kottwitz, *Stable trace formula: cuspidal
tempered terms*, §1: `X^*(Z(Ĝ)) = π₁(G)`). -/
def CentreCoordinatesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (L : MatrixLGroup Gal(AlgebraicClosure F/F))
    (dm : DualModel F G L), Nonempty (CentreCoordinates hG dm)

variable {hG : IsConnectedReductive G} {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {dm : DualModel F G L}

omit [NumberField F] in
/-- The centre lies in the image of every dual torus embedding. -/
theorem center_le_range_embed (a : Choice F G) {z : ComplexGL L.n} (hz : z ∈ Data.center L) :
    ∃ t, dm.embed a t = z := by
  have hd := (dm.isDual a).2.2.2.1
  have hz' : z ∈ L.dual ⊓ Subgroup.centralizer (L.dual : Set (ComplexGL L.n)) := hz
  obtain ⟨hz1, hz2⟩ := Subgroup.mem_inf.mp hz'
  have hmem : z ∈ L.dual ⊓ Subgroup.centralizer ((dm.embed a).range : Set (ComplexGL L.n)) :=
    Subgroup.mem_inf.mpr ⟨hz1, Subgroup.mem_centralizer_iff.mpr fun h hh =>
      Subgroup.mem_centralizer_iff.mp hz2 h ((dm.isDual a).2.1 hh)⟩
  rw [hd] at hmem
  exact MonoidHom.mem_range.mp hmem

omit [NumberField F] in
/-- Character coordinates are unique: they are determined by the dual torus embedding. -/
theorem CentreCoordinates.eval_eq (c c' : CentreCoordinates hG dm) : c.eval = c'.eval := by
  apply MulEquiv.ext
  intro z
  apply MonoidHom.ext
  intro m
  obtain ⟨t, ht⟩ := center_le_range_embed (dm := dm) (chosenChoice F G hG) z.property
  obtain ⟨ν, hν⟩ := ((chosenChoice F G hG).corootImage K).mkQ_surjective (toAdd m)
  have hm : m = ofAdd ((chosenChoice F G hG).projection K ν) := by
    rw [hν]
    rfl
  rw [hm, c.compatible z t ht ν, c'.compatible z t ht ν]

omit [NumberField F] in
/-- Character coordinates are unique. -/
theorem CentreCoordinates.eq (c c' : CentreCoordinates hG dm) : c = c' := by
  have h := c.eval_eq c'
  cases c
  cases c'
  cases h
  rfl

instance : Subsingleton (CentreCoordinates hG dm) := ⟨CentreCoordinates.eq⟩

/-- The centre model of the Library's global coefficients (`CentreModel`) given by character
coordinates, for a group `B` over a Weil-type group `W` acting on the centre through lifts in
the Galois form. -/
def CentreCoordinates.toCentreModel (c : CentreCoordinates hG dm) {W : Type} [Group W]
    [TopologicalSpace W] (p : W →* Gal(K/F)) (B : Subgroup (ComplexGL L.n × W))
    (Z : Subgroup (ComplexGL L.n)) (hZ : Z = Data.center L)
    (hB : ∀ b ∈ B, ∃ g : ComplexGL L.n, (g, p b.2) ∈ L.group ∧
      ∀ z ∈ Data.center L, b.1 * z * b.1⁻¹ = g * z * g⁻¹) :
    CentreModel p B Z where
  M := fundamentalGroup F G K hG
  fg := fundamentalGroup_finite hG
  ρ := fundamentalGroupGalois F G K hG
  smooth := fundamentalGroupGalois_ker_isOpen hG
  eval := (MulEquiv.subgroupCongr hZ).trans c.eval
  inducing := by
    subst hZ
    exact c.inducing
  action := fun b hb z => by
    subst hZ
    obtain ⟨g, hg, hconj⟩ := hB b hb
    obtain ⟨y, hy, hm⟩ := c.action (g, p b.2) hg z
    exact ⟨y, hy.trans (hconj z.val z.property).symm, hm⟩

end Coordinates

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}

namespace Realization

variable (R : Realization D)

/-- The endoscopic dual centre `Z(Ĝ')` is the centre of the dual group of the realizing
group. -/
theorem centreH_eq : centreH D.datum = Data.center R.galoisL := by
  unfold centreH Data.center
  rw [R.dual_eq]
  rfl

/-- Elements of `𝒢'` act on `Z(Ĝ')` as lifts in the Galois form of the L-group of `G'`. -/
theorem outer_centre : ∀ b : ComplexGL S.L.n × S.W, b ∈ D.datum.group →
    ∃ g : ComplexGL S.L.n, (g, S.projection.toMonoidHom b.2) ∈ R.galoisL.group ∧
      ∀ z : ComplexGL S.L.n, z ∈ Data.center R.galoisL → b.1 * z * b.1⁻¹ = g * z * g⁻¹ := by
  intro b hb
  obtain ⟨g, hg, h, hh, hconj⟩ := R.outer b hb
  refine ⟨g, hg, fun z hz => ?_⟩
  have hzD : z ∈ D.datum.dual := by rw [← R.dual_eq]; exact hz.1
  have hhz : h * z = z * h := by
    have hh' : h ∈ R.galoisL.dual := by rw [R.dual_eq]; exact hh
    exact Subgroup.mem_centralizer_iff.mp hz.2 h hh'
  calc b.1 * z * b.1⁻¹ = g * h * z * (g * h)⁻¹ := hconj z hzD
    _ = g * (h * z) * h⁻¹ * g⁻¹ := by group
    _ = g * z * g⁻¹ := by rw [hhz]; group

/-- The Library's global data (`GlobalData`) of an elliptic datum, realized by the actual
groups: the character module of `Z(Ĝ)` is `π₁(G*)`, that of `Z(Ĝ')` is `π₁(G')`, with their
Galois actions, and the twist is trivial. -/
def globalData (hE : D.datum.IsElliptic)
    (cG : CentreCoordinates S.twist.star.reductive S.dualModel)
    (cH : CentreCoordinates R.group.reductive R.dualModel) : GlobalData F D.datum where
  elliptic := hE
  cocycle := D.cocycle_eq ▸ D.datum.isCocycle
  projection := S.projection.toMonoidHom
  continuous := S.projection.continuous
  dense := S.dense
  G := cG.toCentreModel S.projection.toMonoidHom S.L.untwisted.group
    (Data.center S.L.untwisted.toMatrixLGroup) (center_weilPullback _ _)
    (fun b hb => ⟨b.1, hb, fun _ _ => rfl⟩)
  H := cH.toCentreModel S.projection.toMonoidHom D.datum.group (centreH D.datum) R.centreH_eq
    R.outer_centre
  pull := LinearEquiv.refl ℤ
    (fundamentalGroup F S.twist.star.G (AlgebraicClosure F) S.twist.star.reductive)
  twist z := ⟨z, by
    change z.val = 1 * z.val * 1⁻¹
    group, fun _ => rfl⟩
  θ := LinearEquiv.refl ℤ _
  descends _ := rfl
  semisimple := by
    intro d x _
    simp only [d, LinearEquiv.refl_toLinearMap, LinearMap.sub_apply, LinearMap.id_apply,
      Module.End.one_apply, sub_self]

/-- The coefficient `ι(G,G')` of a realized elliptic datum: the Library's `arthurCoefficient`
(Arthur, *The Endoscopic Classification of Representations*, (3.2.4)) of its global data. -/
def coefficient (hE : D.datum.IsElliptic)
    (cG : CentreCoordinates S.twist.star.reductive S.dualModel)
    (cH : CentreCoordinates R.group.reductive R.dualModel) : ℚ :=
  arthurCoefficient (R.globalData hE cG cH)

/-- The coefficient does not depend on the character coordinates. -/
theorem coefficient_congr (hE hE' : D.datum.IsElliptic)
    (cG cG' : CentreCoordinates S.twist.star.reductive S.dualModel)
    (cH cH' : CentreCoordinates R.group.reductive R.dualModel) :
    R.coefficient hE cG cH = R.coefficient hE' cG' cH' := by
  rw [CentreCoordinates.eq cG cG', CentreCoordinates.eq cH cH']

end Realization

/-- The comparison of Arthur's and Kottwitz's coefficients in the Library
(`ArthurKottwitzCoefficientStatement`), for data with a literally trivial cocycle. -/
theorem coefficients_of_cocycle_eq_one (hAK : ArthurKottwitzCoefficientStatement.{0})
    {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {a : W → ComplexGL L.n}
    (ha : a = 1) {E : EndoscopicDatum L.untwisted a} (A : GlobalData F E)
    (hred : L.IsReductiveModel) (hcart : HasDiagonalCartan E.dual) :
    arthurCoefficient A = kottwitzCoefficient A ∧ 0 < kottwitzCoefficient A := by
  subst ha
  obtain ⟨-, -, -, -, -, -, -, h₁, -, h₂⟩ := hAK A hred hcart
  exact ⟨h₁, h₂⟩

/-- For a realized elliptic datum whose global cocycle is trivial, `ι(G,G')` is the
Kottwitz coefficient `τ(G)τ(G')⁻¹|Out(G')|⁻¹`, and it is positive, provided the dual group of
`G` is reductive in the matrix model and `Ĝ'` has a diagonalizable Cartan subgroup. -/
theorem Realization.coefficient_eq_kottwitz (hAK : ArthurKottwitzCoefficientStatement.{0})
    (R : Realization D) (hE : D.datum.IsElliptic)
    (cG : CentreCoordinates S.twist.star.reductive S.dualModel)
    (cH : CentreCoordinates R.group.reductive R.dualModel) (hcoc : D.cocycle = 1)
    (hred : S.L.IsReductiveModel) (hcart : HasDiagonalCartan D.datum.dual) :
    R.coefficient hE cG cH = kottwitzCoefficient (R.globalData hE cG cH) ∧
      0 < kottwitzCoefficient (R.globalData hE cG cH) :=
  coefficients_of_cocycle_eq_one hAK hcoc (R.globalData hE cG cH) hred hcart

namespace Setting

variable (S)

/-- A representative of a class of `E_ell(G)` with a realization and character coordinates on
the dual centres of `G*` and of the realizing group. -/
structure RealizedRepresentative (c : S.Eell) where
  datum : S.Datum
  property : S.IsEllipticRelevant datum
  class_eq : ClassesWith.mk datum property = c
  realization : Realization datum
  centreG : CentreCoordinates S.twist.star.reductive S.dualModel
  centreH : CentreCoordinates realization.group.reductive realization.dualModel

variable {S}

/-- The coefficient of a realized representative. -/
def RealizedRepresentative.coefficient {c : S.Eell} (x : S.RealizedRepresentative c) : ℚ :=
  x.realization.coefficient x.property.2 x.centreG x.centreH

variable (S)

/-- `ι(G,G')` on `E_ell(G)`: the coefficient of a chosen realized representative (and `0` if
there is none). -/
def iota (c : S.Eell) : ℚ := by
  classical
  exact if h : Nonempty (S.RealizedRepresentative c) then (Classical.choice h).coefficient
    else 0

/-- The coefficient of a realized representative depends only on its class. -/
def CoefficientIndependenceStatement : Prop :=
  ∀ (c : S.Eell) (x y : S.RealizedRepresentative c), x.coefficient = y.coefficient

variable {S}

/-- Every class of `E_ell(G)` has a realized representative, given character coordinates. -/
theorem nonempty_realizedRepresentative (hC : CentreCoordinatesStatement) (c : S.Eell) :
    Nonempty (S.RealizedRepresentative c) := by
  induction c using Quotient.inductionOn with | h a => ?_
  obtain ⟨D, hRel, hEll⟩ := a
  obtain ⟨E, hDE, R, hR⟩ := hRel
  obtain ⟨x, hx⟩ := hDE
  have hE : S.IsEllipticRelevant E :=
    ⟨IsRelevant.of_equivalent ⟨x, hx⟩ ⟨E, ⟨x, hx⟩, R, hR⟩, isElliptic_of_isEquivalence hx hEll⟩
  obtain ⟨cG⟩ := hC F S.twist.star.G S.twist.star.reductive S.galoisL S.dualModel
  obtain ⟨cH⟩ := hC F R.group.G R.group.reductive R.galoisL R.dualModel
  exact ⟨⟨E, hE, Quotient.sound (S.setoid.iseqv.symm ⟨x, hx⟩), R, cG, cH⟩⟩

/-- Under independence of representatives, `ι(G,G')` is the coefficient of any realized
representative of the class. -/
theorem iota_eq (h : S.CoefficientIndependenceStatement) {c : S.Eell}
    (x : S.RealizedRepresentative c) : S.iota c = x.coefficient := by
  classical
  unfold iota
  rw [dite_eq_left ⟨x⟩]
  exact h c _ _

/-- Two realized representatives with the same datum and realization have the same
coefficient: the character coordinates are unique. -/
theorem RealizedRepresentative.coefficient_eq_of_eq {c : S.Eell}
    (x y : S.RealizedRepresentative c) (hd : x.datum = y.datum)
    (hr : HEq x.realization y.realization) : x.coefficient = y.coefficient := by
  obtain ⟨D, hD, hc, R, cG, cH⟩ := x
  obtain ⟨D', hD', hc', R', cG', cH'⟩ := y
  cases hd
  cases hr
  exact R.coefficient_congr _ _ _ _ _ _

/-- The Kottwitz form of `ι(G,G')` on a class with a realized representative whose global
cocycle is trivial. -/
theorem iota_eq_kottwitz (h : S.CoefficientIndependenceStatement)
    (hAK : ArthurKottwitzCoefficientStatement.{0}) {c : S.Eell}
    (x : S.RealizedRepresentative c) (hcoc : x.datum.cocycle = 1)
    (hred : S.L.IsReductiveModel) (hcart : HasDiagonalCartan x.datum.datum.dual) :
    S.iota c = kottwitzCoefficient
        (x.realization.globalData x.property.2 x.centreG x.centreH) ∧
      0 < kottwitzCoefficient (x.realization.globalData x.property.2 x.centreG x.centreH) := by
  rw [iota_eq h x]
  exact x.realization.coefficient_eq_kottwitz hAK x.property.2 x.centreG x.centreH hcoc hred
    hcart

end Setting

end Langlands.Endoscopy.Global
