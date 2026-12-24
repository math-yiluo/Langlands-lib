import Langlands.Endoscopy.Rigid.Global.GerbeComparison
import Langlands.Endoscopy.Rigid.Global.Localization

/-! # Transport of rigid cohomology between representatives

Kaletha, *Global rigid inner forms*, §3.6. Pullback along a comparison
isomorphism commutes with restriction, inflation and localization.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois TwistedConjugacy StableOrbit

universe u w w'

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {ξ : BandH2 ι} {E D B : PExtension ι}
  {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G] {Z : Subgroup G}

namespace PExtension.Iso

variable (e : Iso E D)

/-- Precompose the cocycle with an isomorphism of global extensions. -/
def pullCocycle (z : RigidCocycle D G Z) : RigidCocycle E G Z :=
  ⟨⟨fun x => z.val.val (e.map x), fun x y => by
      change z.val.val (e.map (x * y)) = z.val.val (e.map x) * E.proj x • z.val.val (e.map y)
      rw [map_mul, z.val.property, D.smul_def, e.proj_map]⟩,
    z.property.1.comp_continuous e.map.continuous, fun p => by
      change z.val.val (e.map (E.incl p)) ∈ Z
      rw [e.map_incl]
      exact z.property.2 p⟩

theorem pullCocycle_apply (z : RigidCocycle D G Z) (x : E.carrier) :
    (e.pullCocycle z).val.val x = z.val.val (e.map x) := rfl

theorem restrict_pullCocycle (z : RigidCocycle D G Z) :
    restrictCocycle E (e.pullCocycle z) = restrictCocycle D z := by
  ext p
  rw [restrictCocycle_apply, pullCocycle_apply, e.map_incl, restrictCocycle_apply]

/-- Pullback on cohomology classes. -/
def pull : RigidH1 D G Z → RigidH1 E G Z :=
  Quotient.lift (fun z => RigidH1.mk E (e.pullCocycle z)) fun z z' h => by
    obtain ⟨a, ha⟩ := h
    refine Quotient.sound ⟨a, fun x => ?_⟩
    rw [pullCocycle_apply, ha, pullCocycle_apply, D.smul_def, E.smul_def, e.proj_map]

theorem pull_mk (z : RigidCocycle D G Z) :
    e.pull (RigidH1.mk D z) = RigidH1.mk E (e.pullCocycle z) := rfl

theorem pull_one : e.pull (1 : RigidH1 D G Z) = 1 := rfl

theorem pull_map {G' : Type w'} [Group G'] [MulDistribMulAction Gal(AlgebraicClosure F/F) G']
    {Z' : Subgroup G'} (f : G →* G') (hf : ∀ (σ : Gal(AlgebraicClosure F/F)) g, f (σ • g) = σ • f g)
    (hfZ : ∀ g ∈ Z, f g ∈ Z') (x : RigidH1 D G Z) :
    e.pull (RigidH1.map D f hf hfZ x) = RigidH1.map E f hf hfZ (e.pull x) := by
  induction x using Quotient.inductionOn with
  | _ z => rfl

theorem pull_trans (f : Iso D B) (x : RigidH1 B G Z) :
    (e.trans f).pull x = e.pull (f.pull x) := by
  induction x using Quotient.inductionOn with
  | _ z => rfl

theorem pull_symm (x : RigidH1 D G Z) : e.symm.pull (e.pull x) = x := by
  induction x using Quotient.inductionOn with
  | _ z =>
    apply congrArg (RigidH1.mk D)
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change z.val.val (e.map (e.map.symm y)) = z.val.val y
    rw [e.map.apply_symm_apply]

/-- The equivalence on rigid cohomology obtained by pullback. -/
def pullEquiv (Z : Subgroup G) : RigidH1 D G Z ≃ RigidH1 E G Z where
  toFun := e.pull
  invFun := e.symm.pull
  left_inv := e.pull_symm
  right_inv := e.symm.pull_symm

theorem pull_inflation (x : LocallyConstantH1 Gal(AlgebraicClosure F/F) G) :
    e.pull (inflation (Z := Z) D x) = inflation E x := by
  apply congrArg (RigidH1.mk E)
  apply Subtype.ext
  apply Subtype.ext
  funext y
  exact congrArg (Classical.choose x.property).val (e.proj_map y)

theorem restriction_pull (hZ : Z ≤ Subgroup.center G) (x : RigidH1 D G Z) :
    restriction E hZ (e.pull x) = restriction D hZ x := by
  induction x using Quotient.inductionOn with
  | _ z => exact Subtype.ext (e.restrict_pullCocycle z)

/-- The change on cocycles is a coboundary by the value of the cocycle on
one fixed band element, simultaneously for all cocycles. -/
theorem pullCocycle_congr (f : Iso E D) (hE : E.Represents ξ) (hv : GlobalBandH1Vanishes ι)
    (Z : Subgroup G) :
    ∃ p, ∀ (z : RigidCocycle D G Z) (x : E.carrier),
      (f.pullCocycle z).val.val x = (restrictCocycle D z p)⁻¹ * (e.pullCocycle z).val.val x *
        E.proj x • restrictCocycle D z p := by
  obtain ⟨p, hp⟩ := e.conjugate f hE hv
  refine ⟨p, fun z x => ?_⟩
  have hi : z.val.val (D.incl p)⁻¹ = (restrictCocycle D z p)⁻¹ := by
    rw [← map_inv, ← restrictCocycle_apply, map_inv]
  rw [pullCocycle_apply, pullCocycle_apply, hp, z.val.property, z.val.property,
    D.smul_def, D.smul_def, map_mul D.proj, map_inv D.proj, D.proj_incl, inv_one, one_smul,
    one_mul, e.proj_map, hi, restrictCocycle_apply]

theorem pullEquiv_congr (f : Iso E D) (hE : E.Represents ξ) (hv : GlobalBandH1Vanishes ι)
    (Z : Subgroup G) : e.pullEquiv Z = f.pullEquiv Z := by
  obtain ⟨p, hp⟩ := e.pullCocycle_congr f hE hv Z
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ z => exact Quotient.sound ⟨restrictCocycle D z p, hp z⟩

variable {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  (L : LocalizingMap v E W)

/-- Postcompose a localizing map with a comparison of global extensions. -/
def pushLocalizingMap : LocalizingMap v D W where
  map := ⟨e.map.toMulEquiv.toMonoidHom.comp L.map.toMonoidHom, e.map.continuous.comp L.map.continuous⟩
  proj_map w := (e.proj_map _).trans (L.proj_map w)
  map_incl x := (congrArg e.map (L.map_incl x)).trans (e.map_incl _)

variable {H : Type w'} [Group H]
  [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H]
  {Z' : Subgroup H} (a : CoefficientMap ι v Z Z')

theorem localization_pull (x : RigidH1 D G Z) :
    localization L a (e.pull x) = localization (e.pushLocalizingMap L) a x := by
  induction x using Quotient.inductionOn with
  | _ z => rfl

end PExtension.Iso

namespace PExtension.Represents

variable (hE : E.Represents ξ) (hD : D.Represents ξ) (hB : B.Represents ξ)

/-- Compare the pointed cohomology sets for two representatives of one class. -/
def compareH1 (Z : Subgroup G) : RigidH1 D G Z ≃ RigidH1 E G Z :=
  (hE.iso hD).pullEquiv Z

theorem compareH1_eq (hv : GlobalBandH1Vanishes ι) (Z : Subgroup G) (e : Iso E D) :
    hE.compareH1 hD Z = e.pullEquiv Z :=
  (hE.iso hD).pullEquiv_congr e hE hv Z

theorem compareH1_trans (hv : GlobalBandH1Vanishes ι) (Z : Subgroup G) :
    (hD.compareH1 hB Z).trans (hE.compareH1 hD Z) = hE.compareH1 hB Z := by
  rw [hE.compareH1_eq hB hv Z ((hE.iso hD).trans (hD.iso hB))]
  exact Equiv.ext fun x => ((hE.iso hD).pull_trans (hD.iso hB) x).symm

theorem compareH1_self (hv : GlobalBandH1Vanishes ι) (Z : Subgroup G) :
    hE.compareH1 hE Z = Equiv.refl _ := by
  have h := hE.compareH1_trans hE hE hv Z
  exact Equiv.ext fun x => (hE.compareH1 hE Z).injective (DFunLike.congr_fun h x)

end PExtension.Represents

end Langlands.Endoscopy.Rigid.Global
