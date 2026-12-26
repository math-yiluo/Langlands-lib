import Langlands.Endoscopy.Global.EllipticData
import Langlands.Stabilization.Geometric.CentralCharacter
import Langlands.GroupScheme.IntegralModel.ReductiveModelFibre
import Langlands.Global.FiniteCompletionIntegers

/-! # Auxiliary central extensions and L-embeddings of realized endoscopic data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

/-- A global K-group with at most one component has at most one component at every place. -/
theorem subsingleton_localIndex (G : GlobalKGroup F) [Subsingleton G.Index] (v : Place F) :
    Subsingleton (G.localGroup v).Index := by
  classical
  refine ⟨fun a b => ?_⟩
  obtain ⟨i₀⟩ := G.nonempty
  let t : ∀ w, (G.localGroup w).Index := fun w => (G.localization w).index i₀
  obtain ⟨i, hi⟩ := G.components.2 (Function.update t v a)
  obtain ⟨k, hk⟩ := G.components.2 (Function.update t v b)
  have hik : i = k := Subsingleton.elim i k
  subst hik
  have hab := congrFun (hi.symm.trans hk) v
  simpa using hab

namespace Realization

variable {S : Setting F} {D : S.Datum} (R : Realization D)

/-- Auxiliary data for a realization `R` of an endoscopic datum by `G'` (Arthur, *A stable
trace formula I*, §4, p. 58): a central extension `G̃' → G'` by an induced torus `C̃'` with
simply connected derived group, an L-embedding `ξ̃' : 𝒢' → ᴸG̃'`, and a character `λ̃'` of
`C̃'(𝔸)/C̃'(F)`.

* `base` and `H` are the full global K-families of `G'` and `G̃'`. The designated
  components `baseIndex` and `index` correspond under `extension`, whose kernel
  `extension.globalKernel` is the induced torus `C̃'` with its local models.
* `galoisL` is the Galois form of the L-group of `G̃'`, with dual models of the components.
* `embedding` is `ξ̃'`, defined on `𝒢'` with values in the Weil form of `ᴸG̃'`: a continuous
  injective homomorphism over `W`. On `Ĝ'` it is the embedding `Ĝ' → Ĝ̃'` dual to the
  projection: for some maximal tori `T̃' ⊂ G̃'`, `T' ⊂ G'` and a map `f : T̃' → T'` of tori
  compatible with the projection, `ξ̃'` sends the dual torus embedding of `T'` to that of
  `T̃'` composed with the dual of `f`.
* `kernelCharacter` is `λ̃'`. -/
structure Auxiliary where
  base : GlobalKGroup F
  baseIndex : base.Index
  baseIso : (base.component baseIndex).G ≅ R.group.G
  H : GlobalKGroup F
  extension : GlobalCentralExtension H base
  index : H.Index
  index_base : extension.index index = baseIndex
  simplyConnected : ∀ i, IsIso (H.component i).π
  galoisL : MatrixLGroup (Field.absoluteGaloisGroup F)
  dualModel : ∀ i, DualModel F (H.component i).G galoisL
  baseClosure : ∀ v, (base.localization v).closure = (S.G.localization v).closure
  closure : ∀ v, (H.localization v).closure = (S.G.localization v).closure
  localDualModel : ∀ v, DualModel (AtPlace F v)
    ((H.localGroup v).component ((H.localization v).index index)).G
    (galoisL.weilPullback (S.G.localization v).closure.res.toMonoidHom)
  embedding : D.datum.group →* ComplexGL galoisL.n × S.W
  continuous : Continuous embedding
  lies_over : ∀ x, (embedding x).2 = x.1.2
  mem : ∀ x, ((embedding x).1, S.projection (embedding x).2) ∈ galoisL.group
  injective : Function.Injective embedding
  dual : ∃ (a : Choice F (H.component index).G) (b : Choice F R.group.G)
    (f : a.torus ⟶ b.torus),
    CommGroupScheme.groupHom f ≫ b.inclusion =
      a.inclusion ≫ extension.map index ≫
        (eqToIso (congrArg (fun k => (base.component k).G) index_base) ≪≫ baseIso).hom ∧
    ∀ (z : TorusDualPoints b) (hz : (R.dualModel.embed b z, (1 : S.W)) ∈ D.datum.group),
      (embedding ⟨(R.dualModel.embed b z, 1), hz⟩).1 = (dualModel index).embed a
        (dualPullback a b ((CommGroupScheme.baseChange
          (algebraBaseMap F (AlgebraicClosure F))).map f) z)
  kernelCharacter : extension.globalKernel.Character

namespace Auxiliary

variable {R} (A : R.Auxiliary)

/-- Identification of the actual image component with the realization. -/
def imageIso : (A.base.component (A.extension.index A.index)).G ≅ R.group.G :=
  eqToIso (congrArg (fun k => (A.base.component k).G) A.index_base) ≪≫ A.baseIso

/-- The projection `G̃' → G'` of the designated connected groups. -/
def projection : (A.H.component A.index).G ⟶ R.group.G :=
  A.extension.map A.index ≫ A.imageIso.hom

/-- The designated base component is quasi-split. -/
theorem quasiSplit_base : IsQuasiSplit (A.base.component A.baseIndex).G :=
  IsQuasiSplit.of_iso A.baseIso R.quasiSplit

/-- The group `G̃'`. -/
abbrev group : Component F := A.H.component A.index

/-- The index of the local component of `G̃'` at `v`. -/
def localIndex (v : Place F) : (A.H.localGroup v).Index := (A.H.localization v).index A.index

/-- The local group `G̃'_v`, the designated component of the local K-group of `G̃'` at `v`. -/
def localTarget (v : Place F) : Component (AtPlace F v) :=
  (A.H.localGroup v).component (A.localIndex v)

/-- The localized projection preserves the designated indices. -/
theorem localIndex_base (v : Place F) :
    (A.extension.localExtension v).index (A.localIndex v) = (A.base.localization v).index A.baseIndex :=
  (A.extension.localizes v A.index).choose.trans (congrArg (A.base.localization v).index A.index_base)

/-- The identification of `G̃'_v` with the base change of `G̃'`. -/
def localIso (v : Place F) :
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).obj A.group.G ≅
      (A.localTarget v).G :=
  ((A.H.localization v).component A.index).iso

/-- The projection `G̃'_v → G'_v` of group schemes over `F_v`. -/
def localProjection (v : Place F) : (A.localTarget v).G ⟶ R.localGroup v :=
  (A.localIso v).inv ≫
    (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map A.projection

/-- The projection `G̃'(F_v) → G'(F_v)` on points. -/
def localProjectionPoints (v : Place F) :
    (A.localTarget v).points →* rationalPoints (R.localGroup v) :=
  rationalPoints.map (A.localProjection v)

/-- A point of `G̃'(F_v)` is a strongly `G`-regular image of a point `y` of the local component
`G_{v,j}(F_v)` when its projection to `G'(F_v)` is. -/
def IsImage (v : Place F) (y' : (A.localTarget v).points) (j : (S.G.localGroup v).Index)
    (y : (S.localComponent v j).points) : Prop :=
  R.IsImage v (A.localProjectionPoints v y') j y

/-- The auxiliary data are unramified at the finite place `v`:
* the local groups `G̃'_v` and `C̃'_v` are unramified;
* the chosen compact open subgroup `K̃'_v` of `G̃'(F_v)` is hyperspecial: it is the group of
  integral points of a reductive integral model of `G̃'_v`;
* the projection maps `K̃'_v` onto the chosen compact open subgroup `K'_v` of `G'(F_v)`;
* every inertia element `w` at `v` has a lift in `𝒢'` over the localization of `w` whose image
  under `ξ̃'` acts trivially on `Ĝ̃'`. -/
def IsUnramifiedAt (v : FinitePlace F) : Prop :=
  IsUnramifiedGroup v (A.localTarget (.inr v)).G ∧
  IsUnramifiedGroup v (A.extension.globalKernel.localTorus (.inr v)).Z.toGrp ∧
  (letI := FiniteCompletion.valuativeRel v
    ∃ M : IntegralModel 𝒪[FiniteCompletion F v] (FiniteCompletion F v)
        (A.localTarget (.inr v)).G,
      IsReductive M.group ∧ M.integralPoints = A.H.integral v (A.localIndex (.inr v))) ∧
  (A.H.integral v (A.localIndex (.inr v))).map
      (rationalPoints.map ((A.extension.localExtension (.inr v)).map (A.localIndex (.inr v)))) =
    A.base.integral v ((A.extension.localExtension (.inr v)).index (A.localIndex (.inr v))) ∧
  ∀ w ∈ S.weilInertia v, ∃ x : D.datum.group, x.1.2 = S.localization (.inr v) w ∧
    ∀ y ∈ A.galoisL.dual, (A.embedding x).1 * y * (A.embedding x).1⁻¹ = y

/-- The auxiliary data are unramified at every finite place outside `V`. -/
def IsUnramifiedOutside (V : Finset (Place F)) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → A.IsUnramifiedAt v

theorem IsUnramifiedOutside.mono {V V' : Finset (Place F)} (h : A.IsUnramifiedOutside V)
    (hV : V ⊆ V') : A.IsUnramifiedOutside V' :=
  fun v hv => h v (fun hvV => hv (hV hvV))

/-- The adelic points of the kernel `C̃'`. -/
abbrev KernelPoints := AdelicGroupPoints F A.extension.globalKernel.Z.toGrp

variable (Z : GlobalCentralTorus S.G)

/-- The inverse image `Z̃'` of a central induced torus `Z` of `G` in `G̃'` (Arthur, *A stable
trace formula I*, p. 58), with the canonical extension of `λ̃'` to it.

* `embed` is the central embedding of `Z` in `G'`;
* `torus` is `Z̃'` as a central induced torus of `G̃'` with its local models;
* `project : Z̃' → Z` and `inject : C̃' → Z̃'` are compatible with the embeddings, and
  `Z̃'` is the fibre product of `G̃' → G'` and `Z → G'` on the designated component. The same inverse image
  condition holds over the corresponding base components of the family.
* `extendedCharacter` is a character of `Z̃'(𝔸)/Z̃'(F)` restricting to `λ̃'` on `C̃'`. -/
structure Central where
  embed : Z.Z.toGrp ⟶ R.group.G
  central : IsCentral embed
  closed : IsClosedSubgroup embed
  torus : GlobalCentralTorus A.H
  project : torus.Z ⟶ Z.Z
  inject : A.extension.globalKernel.Z ⟶ torus.Z
  inject_embed : ∀ i,
    CommGroupScheme.groupHom inject ≫ torus.embed i = A.extension.globalKernel.embed i
  preimage : IsPullback (torus.embed A.index) (CommGroupScheme.groupHom project)
    A.projection embed
  familyPreimage : ∀ i, ∃ e : Z.Z.toGrp ⟶ (A.base.component (A.extension.index i)).G,
    IsCentral e ∧ IsClosedSubgroup e ∧ IsPullback (torus.embed i)
      (CommGroupScheme.groupHom project) (A.extension.map i) e
  extendedCharacter : torus.Character
  restricts : ∀ c : A.KernelPoints,
    extendedCharacter.character (affinePointsTarget A.extension.globalKernel.Z.toGrp
      (CommGroupScheme.groupHom inject) (CommAlgCat.of F (Adeles F)) c) =
      A.kernelCharacter.character c

variable {A Z}

namespace Central

variable (C : A.Central Z)

/-- The points of the local model of `Z̃'` at `v` are central in `G̃'(F_v)`. -/
theorem localPoints_mem_center (v : Place F) (z : C.torus.LocalPoints v) :
    rationalPoints.map ((C.torus.localTorus v).embed (A.localIndex v)) z ∈
      Subgroup.center (A.localTarget v).points :=
  ((C.torus.localTorus v).central (A.localIndex v)).map_mem_center z

/-- `ζ̃'` is the product of the extension of `λ̃'` with the pullback of `ζ` along `Z̃' → Z`. -/
def IsTargetCharacter (ζ : Z.Character) (ζ' : C.torus.Character) : Prop :=
  ∀ z, ζ'.character z = C.extendedCharacter.character z *
    ζ.character (affinePointsTarget C.torus.Z.toGrp (CommGroupScheme.groupHom C.project)
      (CommAlgCat.of F (Adeles F)) z)

/-- The target character is unique. -/
theorem IsTargetCharacter.unique {ζ : Z.Character} {ζ₁ ζ₂ : C.torus.Character}
    (h₁ : C.IsTargetCharacter ζ ζ₁) (h₂ : C.IsTargetCharacter ζ ζ₂) : ζ₁ = ζ₂ := by
  obtain ⟨χ₁, p₁⟩ := ζ₁
  obtain ⟨χ₂, p₂⟩ := ζ₂
  have : χ₁ = χ₂ := ContinuousMonoidHom.ext fun z => (h₁ z).trans (h₂ z).symm
  subst this
  rfl

/-- The local components of the target character: on `Z̃'_v`, `ζ̃'_v` is the restriction of
`ζ̃'` (`GlobalCentralTorus.Character.localCharacter`). -/
theorem IsTargetCharacter.localCharacter {ζ : Z.Character} {ζ' : C.torus.Character}
    (h : C.IsTargetCharacter ζ ζ') (v : Place F) (z : C.torus.LocalPoints v) :
    letI : IsAffine C.torus.Z.toGrp.X.left := C.torus.induced.isAffine
    ζ'.localCharacter v z = C.extendedCharacter.localCharacter v z *
      ζ.character (affinePointsTarget C.torus.Z.toGrp (CommGroupScheme.groupHom C.project)
        (CommAlgCat.of F (Adeles F)) (AdelicGroupPoints.ofPlaceContinuous F C.torus.Z.toGrp v
          (C.torus.toPlacePoints v z))) :=
  h _

end Central

end Auxiliary

end Realization

end Langlands.Endoscopy.Global
